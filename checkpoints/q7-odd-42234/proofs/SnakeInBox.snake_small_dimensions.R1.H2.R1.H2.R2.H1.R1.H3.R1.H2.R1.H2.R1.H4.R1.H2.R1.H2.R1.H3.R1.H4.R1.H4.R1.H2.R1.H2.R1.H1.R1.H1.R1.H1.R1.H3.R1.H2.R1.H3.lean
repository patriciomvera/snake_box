import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192107217) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 3178861) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 139654889193596) (lf 68723570810909) (lf 68723570810909)) (lf 120410684874907)) (node (node (lf 1302663) (lf 140754468700348) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 1916933) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248493729) (lf 141302345490653)) (node (node (lf 711652314142883974) (lf 3195149) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849705) (lf 15435874321) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 9076870068535266394310)) (node (node (lf 4228112407) (lf 3522875) (lf 4228112407) (lf 4228112407)) (node (lf 9076653868811560468630) (lf 12482953274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101206733) (lf 132507057873069))) (node (node (node (lf 1597603) (lf 1007715) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3408249) (lf 100616656707747) (lf 100616656707747)) (lf 16980091037) (lf 68725987057741)) (node (node (lf 1543675923) (lf 140204310257855) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 11275395112) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 6913024035)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 123155503644696) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315497035) (lf 66528037642281)) (node (node (lf 10625473221738958618640) (lf 3227975) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101717107974297) (lf 16107044948) (lf 101717107974297) (lf 101717107974297)) (lf 14698569875) (lf 9298240007368015970476))) (node (node (node (lf 1122439) (lf 16712130743) (lf 1122439) (lf 1122439)) (node (lf 31338833174565) (lf 3408255) (lf 31338833174565) (lf 31338833174565)) (lf 12819325103) (lf 1135030266232406172)) (node (node (lf 14161240211) (lf 17249067233) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 15301927012) (lf 15906349229) (lf 15906349229)) (lf 15369543875) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 126455112319016) (lf 33538930286629) (lf 33538930286629)) (lf 15906611405) (lf 15638241449)) (node (node (lf 6644080675) (lf 3424599) (lf 6644080675) (lf 6644080675)) (node (lf 16711622809) (lf 15705260122) (lf 16711622809) (lf 16711622809)) (lf 52232641470487) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 12214255621) (lf 97318121824393) (lf 97318121824393)) (lf 12819341497) (lf 123710025195727)) (node (node (lf 702645114753925252) (lf 3227907) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 15638077639) (lf 1062975421309026468)) (node (node (lf 10537361557) (lf 3277107) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 55528894275619) (lf 3490145) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276715) (lf 138553766936676) (lf 105015911276715) (lf 105015911276715)) (lf 1549304248956256280) (lf 9372022478413690945710)))) (node (node (node (node (lf 286739) (lf 132507192074417) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3408241) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685107373) (lf 990912328639266970)) (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 16643981317) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829459616) (lf 123709890896033)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 16107315312) (lf 16174686381) (lf 16174686381)) (lf 129206375243971) (lf 9076870068535266164902)) (node (node (lf 10805829787) (lf 3211583) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 126456320278586) (lf 66524279136309) (lf 66524279136309)) (lf 8855446076609906966672) (lf 139104127639757))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3539321) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 105180088500219139439820828)) (node (node (lf 1812127763) (lf 1153061708849987774) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 12214919222) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 15369789635)) (node (node (lf 50029859659795) (lf 3162395) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170899) (lf 131951596797976) (lf 12148170899) (lf 12148170899)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 10805829785) (lf 3342667) (lf 10805829785) (lf 10805829785)) (node (lf 16711622839) (lf 14630469718) (lf 16711622839) (lf 16711622839)) (lf 51132995625029) (lf 69826572574823))) (node (node (node (lf 9739988966106397196292) (lf 1144050661371723958) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128485) (lf 3539327) (lf 57727649128485) (lf 57727649128485)) (lf 12819292319) (lf 53332690034719)) (node (node (lf 29139004465171) (lf 141304224686305) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 1917063) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 981871590655615122) (lf 3457321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 138549740404776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 16712016041)) (node (node (lf 11208532131) (lf 3277145) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 139652607492186) (lf 34638710399003) (lf 34638710399003)) (lf 6510272597) (lf 140203773485287))) (node (node (node (lf 253969) (lf 8523833403) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 688133) (lf 128104984289445) (lf 128104984289445)) (lf 17248542905) (lf 140202833862815)) (node (node (lf 47830433718291) (lf 3326211) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 12215001142) (lf 12819226791) (lf 12819226791)) (lf 15638077577) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3473717) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947542) (lf 12214501430) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 55528894341157) (lf 3309923) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (lf 104576584825608357357961290) (lf 62129856946225)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 3359091) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 68725987057755)) (node (node (lf 270353) (lf 14093884496544365527102) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 17046683653) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 9445746397716005126304)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 17046683665) (lf 3691421747) (lf 3691421747)) (lf 129207314800843) (lf 66527500755045)) (node (node (lf 10671579287) (lf 3547567) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 138550948364346) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 2023635) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 3391869) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705583) (lf 139103053766861)) (node (node (lf 10134659219) (lf 141304359002353) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 1106004) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 15504007331)) (node (node (lf 10404368998033204142098) (lf 3490077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 98967321215016) (lf 12550824099) (lf 12550824099)) (lf 13758980293) (lf 16712016103)) (node (node (lf 123705863938201) (lf 3244369) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416622761) (lf 1917014) (lf 12416622761) (lf 12416622761)) (lf 6241820693) (lf 69826572574767))) (node (node (node (lf 368657) (lf 136905775456441) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 1089553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 17249018097) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 16644104312) (lf 7449468971) (lf 7449468971)) (lf 12027736546106338197510) (lf 128108474425509)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (node (lf 99517816152213) (lf 12080283700) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 130307900334251)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510272537) (lf 140203773485231))) (node (node (node (lf 385031) (lf 1711436586065690684) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 14630469637) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12685090993) (lf 1008928926708908190)) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 1187924) (lf 1450033) (lf 1450033)) (lf 127556637982856) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3424567) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 99517145063587) (lf 3457381) (lf 99517145063587) (lf 99517145063587)) (node (lf 855786745484361882) (lf 16644915320) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610379350227) (lf 13577312605488510992464)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 3506547) (lf 56628540203047) (lf 56628540203047)) (lf 12685058221) (lf 68725718605853)) (node (node (lf 1319057) (lf 141304358953151) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 6913040483)) (node (node (lf 828750302635278484) (lf 3490067) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959873587) (lf 102264782405656) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 66527500754985)) (node (node (lf 14966579351) (lf 3293509) (lf 14966579351) (lf 14966579351)) (node (lf 11511025036863824265240) (lf 15033172052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 5839151123) (lf 139104127590573))) (node (node (node (lf 73735) (lf 1728691) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 3506557) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732412989545260630046) (lf 1135030266232520908)) (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 14630838362) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 1876069)) (node (node (lf 102814874558611) (lf 3277089) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 11274993704) (lf 31339638579237) (lf 31339638579237)) (lf 14832771277) (lf 16175145189)) (node (node (lf 1335331) (lf 3473749) (lf 1335331) (lf 1335331)) (node (lf 136901614280873) (lf 17046683734) (lf 136901614280873) (lf 136901614280873)) (lf 6376054855) (lf 140203907735787))) (node (node (node (lf 630829) (lf 140754200477880) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 11274616837) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866527) (lf 69825364451359)) (node (node (lf 99516071190675) (lf 3162371) (lf 99516071190675) (lf 99516071190675)) (node (lf 91277957943850287122169894) (lf 17046757502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 125356405981236) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448519) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 3211615) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 8120868889) (lf 9372026984762366017710))) (node (node (node (lf 647215) (lf 141304224653533) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 15301640197) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526513) (lf 1843297)) (node (node (lf 100615582834835) (lf 3178761) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795126800) (lf 15033171985) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50033081294923) (lf 131407143526567)) (node (node (lf 6375612447) (lf 3277113) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709085573325) (lf 13429788193594314162220)) (node (node (lf 125906229436579) (lf 3408231) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 121510733373595) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 155655) (lf 132507192107185) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 3309933) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658617006051033448476) (lf 999920078253867210)) (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 1342104577746755618) (lf 1917061) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 17248428193) (lf 141302345490641)) (node (node (lf 819738705199775878) (lf 3244301) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174686383) (lf 1916945) (lf 16174686383) (lf 16174686383)) (lf 120410416455883) (lf 9076870068535266394278)) (node (node (lf 6375596055) (lf 3178813) (lf 6375596055) (lf 6375596055)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 16174948557) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 1007699) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3424633) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 68725987057693)) (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 12080021511) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 13060754226330580041762)) (node (node (lf 32437539397651) (lf 3277077) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282405043) (lf 125354526933016) (lf 12282405043) (lf 12282405043)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 10625756950164884652048) (lf 3342663) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136901614297269) (lf 16643981396) (lf 136901614297269) (lf 136901614297269)) (lf 119860928987282) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 17114783975) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 3441023) (lf 57727112241189) (lf 57727112241189)) (lf 12819325087) (lf 1826911)) (node (node (lf 7748434236364146507923) (lf 141304224751857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 15435874311) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 13134568226422340206660)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 15704850472) (lf 33538930286613) (lf 33538930286613)) (lf 8707854109071898132676) (lf 16712081641)) (node (node (lf 2886000675) (lf 3473751) (lf 2886000675) (lf 2886000675)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 47834326425623) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 8389615707) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 12214902838) (lf 128104984289447) (lf 128104984289447)) (lf 12819341473) (lf 140202833862875)) (node (node (lf 810731505810817156) (lf 3260675) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 14027382921) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3375413) (lf 12684861595) (lf 12684861595)) (node (lf 34638441930791) (lf 138550545711156) (lf 34638441930791) (lf 34638441930791)) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 139653278580836) (lf 105015911276699) (lf 105015911276699)) (lf 1794139) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 132507191877809) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 3441009) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685107357) (lf 999919527894007962)) (node (node (lf 1695919) (lf 1720444884832075870) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 16644087928) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970829394080) (lf 1153045214564942032)) (node (node (lf 1677893641) (lf 3162383) (lf 1677893641) (lf 1677893641)) (node (lf 16174686377) (lf 16643981329) (lf 16174686377) (lf 16174686377)) (lf 129207314784459) (lf 9076870067985174806694)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 15704997946) (lf 31339772715033) (lf 31339772715033)) (lf 1728595) (lf 139104127639725))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3187075) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148527) (lf 123709890977997)) (node (node (lf 3422773267) (lf 1153061708313116862) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12482723847) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 15369789603)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 136349643374616) (lf 12550856883) (lf 12550856883)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 123705863954585) (lf 3457359) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107875993) (lf 15033172054) (lf 101717107875993) (lf 101717107875993)) (lf 51132995624981) (lf 62129856897103))) (node (node (node (lf 11342651529) (lf 2039929) (lf 11342651529) (lf 11342651529)) (node (lf 57728185999397) (lf 57349) (lf 57728185999397) (lf 57728185999397)) (lf 17114325175) (lf 69825498701911)) (node (node (lf 46731190509587) (lf 17249050865) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 16107044871) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3522857) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 139649252048936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 9150666052579048063144)) (node (node (lf 11476967587) (lf 3293529) (lf 11476967587) (lf 11476967587)) (node (lf 33539064487963) (lf 125359358771296) (lf 33539064487963) (lf 33539064487963)) (lf 8120885333) (lf 131407411994831))) (node (node (node (lf 385041) (lf 8255135803) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 1089620) (lf 128105521160357) (lf 128105521160357)) (lf 12819243169) (lf 140202699612367)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 12482723857) (lf 16040452263) (lf 16040452263)) (lf 127557309087940) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3522869) (lf 14832378013) (lf 14832378013)) (node (lf 11437233557518980268054) (lf 12214517814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221082) (lf 138553901154406) (lf 855787295844221082) (lf 855787295844221082)) (lf 104576584825608357357961242) (lf 62129856913489)))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3391859) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 53332555816989)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 17046741118) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 1153045214564843680)) (node (node (lf 101715094462601) (lf 3293455) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959857203) (lf 92369177608216) (lf 3959857203) (lf 3959857203)) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3178821) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119913) (lf 139650460008506) (lf 66524279119913) (lf 66524279119913)) (lf 5704933395) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 2023603) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3416479) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705567) (lf 139103053766813)) (node (node (lf 10403094675) (lf 141304359002337) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 704519) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 15772442819)) (node (node (lf 10404369013426501156891) (lf 3408159) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12550824083) (lf 100066832859176) (lf 12550824083) (lf 12550824083)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 15100813469) (lf 3342673) (lf 15100813469) (lf 15100813469)) (node (lf 12416622745) (lf 16107044950) (lf 12416622745) (lf 12416622745)) (lf 5704818709) (lf 69826438291535))) (node (node (node (lf 630801) (lf 141303956185273) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309471) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 17249018081) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3260715) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 12080300084) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 12013854883) (lf 3490139) (lf 12013854883) (lf 12013854883)) (node (lf 94905178115550791936065562) (lf 136354475212896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8120885273) (lf 140203773452495))) (node (node (node (lf 647175) (lf 1711436586065559612) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12685090977) (lf 1144037465621479582)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 704529) (lf 62125695688745) (lf 62125695688745)) (lf 127557309087880) (lf 135805726957799)) (node (node (lf 8117414157133615939732) (lf 3522871) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802505322647) (lf 126456051843126) (lf 135802505322647) (lf 135802505322647)) (lf 12396644407632502292496) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 3506533) (lf 125905424130211) (lf 125905424130211)) (node (lf 1548349) (lf 16913350780) (lf 1548349) (lf 1548349)) (lf 122610379350219) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 3539315) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12685058205) (lf 53332555767885)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 10200743943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 6778806339)) (node (node (lf 828746454143238280) (lf 3522835) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405331) (lf 10201235480) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 66528037642341)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (node (lf 11511308765289750265880) (lf 15301640276) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107586627) (lf 9298240007368016167116))) (node (node (node (lf 188423) (lf 135255098540210) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 3539325) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11732696719070832541726) (lf 1008927827197264028)) (node (node (lf 12013723795) (lf 17249067257) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 15033171975) (lf 15906250925) (lf 15906250925)) (lf 11953868503918561476612) (lf 57731139264549)) (node (node (lf 120407060603027) (lf 3227941) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579221) (lf 119858042454056) (lf 31339638579221) (lf 31339638579221)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 2617548835) (lf 3490133) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280857) (lf 123159932829786) (lf 136901614280857) (lf 136901614280857)) (lf 6376054807) (lf 132507192090831))) (node (node (node (lf 9887797121271134814212) (lf 136905708339384) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 11275378728) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 1035941177349128326) (lf 1062977070778040516)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 126455917625396) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966989007) (lf 129207851638955)) (node (node (lf 1351717) (lf 3277151) (lf 1351717) (lf 1351717)) (node (lf 103916399648939) (lf 15705342052) (lf 103916399648939) (lf 103916399648939)) (lf 8120967193) (lf 8855513644349823500462))) (node (node (node (lf 9961593105864873607174) (lf 139104127525053) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 17248526497) (lf 53332690051153)) (node (node (lf 100615985504407) (lf 3211529) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702701) (lf 15033573472) (lf 11879702701) (lf 11879702701)) (lf 50032947060803) (lf 135805726941383)) (node (node (lf 2080595991) (lf 3359035) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925142) (lf 138550679928886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101206735) (lf 132507057873125)) (node (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860077) (lf 139654083887216) (lf 68723570860077) (lf 68723570860077)) (lf 122610245066955) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 286727) (lf 141303419363561) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 3285391) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11658900734477227884572) (lf 999920078253867162)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 16107044869) (lf 102816082665643) (lf 102816082665643)) (lf 855787295642878112) (lf 123710025113761)) (node (node (lf 819742003801809030) (lf 3260685) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879686313) (lf 1917073) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 8781695141208057757862)) (node (node (lf 6375858207) (lf 3277117) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813353) (lf 123157785346106) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353741) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 1007667) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3449251) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971869) (lf 68725718556749)) (node (node (lf 3422724115) (lf 1153061708850118878) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 12080701492) (lf 4094042157) (lf 4094042157)) (lf 14161584323) (lf 15504023779)) (node (node (lf 50031738724379) (lf 3211543) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 126454038577176) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 10805829789) (lf 3162443) (lf 10805829789) (lf 10805829789)) (node (lf 12416639145) (lf 16912449620) (lf 12416639145) (lf 12416639145)) (lf 5704933445) (lf 9298240007367613317292))) (node (node (node (lf 1368199) (lf 17114783927) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 3473791) (lf 31339370061863) (lf 31339370061863)) (lf 17114325179) (lf 53332690034775)) (node (node (lf 1220629) (lf 141304224751841) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 15436144742) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 13134568226422340206628)) (node (node (lf 120409073868947) (lf 3408169) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 131952670539816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 136905372803241)) (node (node (lf 6644097059) (lf 3490135) (lf 6644097059) (lf 6644097059)) (node (lf 9150418326558640242840) (lf 136354072559706) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 52232641372183) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 8389615675) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 12482723845) (lf 128105521160359) (lf 128105521160359)) (lf 17248542909) (lf 123710025195679)) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 15638077637) (lf 1892455)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930775) (lf 139650057355316) (lf 34638441930775) (lf 34638441930775)) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 55528357437477) (lf 3162467) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911211163) (lf 15705358438) (lf 105015911211163) (lf 105015911211163)) (lf 52233044189211) (lf 62129856946281)))) (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (lf 16980091067) (lf 1810525)) (node (node (lf 927837191354318982) (lf 1720444884832075838) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 16912449541) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970560958624) (lf 1013431976714698912)) (node (node (lf 3825410069) (lf 3211535) (lf 3825410069) (lf 3825410069)) (node (lf 8855234388183685070992) (lf 16644186232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 1908841)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 131953878499386) (lf 66524279136297) (lf 66524279136297)) (lf 5839167571) (lf 139104396091621))) (node (node (node (lf 565253) (lf 1666398938913718322) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148511) (lf 139103322218715)) (node (node (lf 5570256915) (lf 1148553160883421374) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 12483354682) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 15772475619)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 138548666662936) (lf 12282388643) (lf 12282388643)) (lf 7315628109) (lf 16175145191)) (node (node (lf 15100813471) (lf 3178833) (lf 15100813471) (lf 15100813471)) (node (lf 136901614297257) (lf 15301640278) (lf 136901614297257) (lf 136901614297257)) (lf 46734814781461) (lf 62129856897071))) (node (node (node (lf 6198790635083801870468) (lf 206716307046456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 1089543) (lf 57728186064937) (lf 57728186064937)) (lf 17114325167) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 17249050849) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 16107233392) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 130307766132963)) (node (node (lf 2214830107) (lf 3162411) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 100067638165556) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 131407546245323)) (node (node (lf 12013838499) (lf 3359067) (lf 12013838499) (lf 12013838499)) (node (lf 34638576115739) (lf 126458870415456) (lf 34638576115739) (lf 34638576115739)) (lf 5839167513) (lf 131407411994799))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 704517) (lf 128104447385737) (lf 128104447385737)) (lf 17248542897) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 12483436602) (lf 16040583343) (lf 16040583343)) (lf 114362498449544) (lf 13208337187768711561254)) (node (node (lf 12684861589) (lf 3359031) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579116744491030) (lf 119858981978166) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712209) (lf 62129722662957)) (node (node (lf 88255274414894044026257412) (lf 3391845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 104576584816600607743361050) (lf 62129722695761)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3424627) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 68725718605909)) (node (node (lf 663569) (lf 14093884496544365527102) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 139271) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 1153045214430625952)) (node (node (lf 101715631349909) (lf 3326223) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 98966247473176) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 14966579355) (lf 3195205) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 704596) (lf 66524279119897) (lf 66524279119897)) (lf 6107619411) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3441021) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672815) (lf 139103322218701)) (node (node (lf 12013707411) (lf 17249067261) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 1106006) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 15772442787)) (node (node (lf 102815008792731) (lf 3178785) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 102265856147496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906480331) (lf 15638257833)) (node (node (lf 15100813465) (lf 3391829) (lf 15100813465) (lf 15100813465)) (node (lf 16711622837) (lf 16643981398) (lf 16711622837) (lf 16711622837)) (lf 12544200348022960848916) (lf 69826438291503))) (node (node (node (lf 368669) (lf 140754200477928) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 10200743941) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866551) (lf 52232909938719)) (node (node (lf 83418980732527781374738436) (lf 17248952545) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 15235080355) (lf 3277149) (lf 15235080355) (lf 15235080355)) (node (lf 94905178124557991190806554) (lf 138553498501216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8120967253) (lf 140203773452463))) (node (node (node (lf 385055) (lf 14020088513050138345532) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248526521) (lf 1144037465621381278)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 1187926) (lf 62125695672361) (lf 62125695672361)) (lf 127557309071496) (lf 131407277777063)) (node (node (lf 1302559) (lf 3178809) (lf 1302559) (lf 1302559)) (node (lf 135801968320663) (lf 15704965174) (lf 135801968320663) (lf 135801968320663)) (lf 12396716465226540220432) (lf 68726792429613)) (node (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504365) (lf 17047568510) (lf 33539064504365) (lf 33539064504365)) (lf 122610379350171) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3252619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16980091061) (lf 68725987057749)) (node (node (lf 1712273) (lf 141304358756543) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 10201653272) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644359235) (lf 6778806307)) (node (node (lf 828750302635278472) (lf 3178773) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 10201251864) (lf 3959840803) (lf 3959840803)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639157) (lf 15435874388) (lf 12416639157) (lf 12416639157)) (lf 6107586579) (lf 9298240007368016167084))) (node (node (node (lf 319495) (lf 17114800375) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 11732696719070832476190) (lf 1135030266232520860)) (node (node (lf 14161207443) (lf 141304358904033) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15033491552) (lf 12684992677) (lf 12684992677)) (lf 11953940561512599404548) (lf 59930162520101)) (node (node (lf 120409073885339) (lf 3309861) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 123156577386536) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 16712016101)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (node (lf 12416524441) (lf 125358956118106) (lf 12416524441) (lf 12416524441)) (lf 5839052823) (lf 132507192090799))) (node (node (node (lf 1286289) (lf 1153058410315186360) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 12080021509) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3195139) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 14027382981) (lf 1062977070778040484)) (node (node (lf 85837127663781805736280084) (lf 3244337) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846776247694688404) (lf 15704948788) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (lf 1549304248285167640) (lf 9372026984762365821102))) (node (node (node (lf 1302673) (lf 140754468831452) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 15435874309) (lf 32438747504683) (lf 32438747504683)) (lf 12416589985) (lf 6510338129)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 15301640209) (lf 132503030849709) (lf 132503030849709)) (lf 50033081278531) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3391803) (lf 4228112411) (lf 4228112411)) (node (lf 9076626847213796245654) (lf 139650191573046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16174948559) (lf 139104396091627)) (node (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 122610245066907) (lf 132507192107241))))) (node (node (node (node (node (lf 548871) (lf 132507192074449) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 3375473) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685107381) (lf 999920078253801626)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 16107217008) (lf 129204361732267) (lf 129204361732267)) (lf 1153025970829459632) (lf 141302345490593)) (node (node (lf 819742003734659206) (lf 3293453) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030833321) (lf 16107044881) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 9076843046387410583718)) (node (node (lf 86441664369572614550798358) (lf 3162431) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772813337) (lf 125356808634426) (lf 31339772813337) (lf 31339772813337)) (lf 16175079633) (lf 130307900350637))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3473785) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 68725718556701)) (node (node (lf 5570207763) (lf 1153061708850118846) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 12214255623) (lf 7315267629) (lf 7315267629)) (lf 15235326147) (lf 15772459235)) (node (node (lf 32437673615379) (lf 3277079) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170915) (lf 15704719384) (lf 12148170915) (lf 12148170915)) (lf 7315529805) (lf 15638257893)) (node (node (lf 123705863954589) (lf 3195211) (lf 123705863954589) (lf 123705863954589)) (node (lf 12416639129) (lf 17046683732) (lf 12416639129) (lf 12416639129)) (lf 5704933397) (lf 1957999))) (node (node (node (lf 1630343) (lf 16577781943) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 3506559) (lf 31339370061861) (lf 31339370061861)) (lf 12819292335) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 17249050873) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 1916935) (lf 3288719399) (lf 3288719399)) (lf 1026932878448541828) (lf 13134550210374361710628)) (node (node (lf 837756402579759250) (lf 3424553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 136350717116456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 16175145129)) (node (node (lf 6644129827) (lf 3178841) (lf 6644129827) (lf 6644129827)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 12617996332616565440534) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 8523833435) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 12483338298) (lf 97318121808009) (lf 97318121808009)) (lf 12819308705) (lf 140202833862863)) (node (node (lf 1237015) (lf 3293443) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 12214255633) (lf 16040452267) (lf 16040452267)) (lf 15637979273) (lf 56631493189671)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 1941613)) (node (node (lf 55528894308389) (lf 3195235) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 131956831289446) (lf 102816351084699) (lf 102816351084699)) (lf 51133398278171) (lf 62129856946257)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3482023) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 53332555817045)) (node (node (lf 139273) (lf 1720444884831944766) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 16912523388) (lf 102816082649251) (lf 102816082649251)) (lf 1153024871049330848) (lf 1153045214564941984)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 16912449553) (lf 1466419) (lf 1466419)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 136351925076026) (lf 66524279136281) (lf 66524279136281)) (lf 6107603027) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 2023651) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3375485) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705591) (lf 123709890977949)) (node (node (lf 82814444134824463330082835) (lf 141304359002361) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 688135) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 15504007363)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388627) (lf 139648178307096) (lf 12282388627) (lf 12282388627)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 10805813401) (lf 3211601) (lf 10805813401) (lf 10805813401)) (node (lf 136901614297241) (lf 15435874390) (lf 136901614297241) (lf 136901614297241)) (lf 6241820741) (lf 69826572574799))) (node (node (node (lf 237585) (lf 141303956300009) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 1187845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325151) (lf 69825498701855)) (node (node (lf 29139004497941) (lf 141303956250849) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 16643981319) (lf 4228243499) (lf 4228243499)) (lf 12027664488512300269574) (lf 128108474425541)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 15235063971) (lf 3391835) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124558541550665770) (lf 15705309280) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8120967255) (lf 140203773485263))) (node (node (node (lf 253959) (lf 1711436586065690716) (lf 253959) (lf 253959)) (node (lf 128105521225897) (lf 1089622) (lf 128105521225897) (lf 128105521225897)) (lf 17248542881) (lf 1144037465621479630)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 688145) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 13208364209916567142438)) (node (node (lf 14832345237) (lf 3408183) (lf 14832345237) (lf 14832345237)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 95119098552483) (lf 3424613) (lf 95119098552483) (lf 95119098552483)) (node (lf 846779546229620890) (lf 16108044400) (lf 846779546229620890) (lf 846779546229620890)) (lf 104576584825607806998102042) (lf 62129722499121)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 3473779) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 68725718605901)) (node (node (lf 1187977) (lf 141304358953199) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 1859683)) (node (node (lf 720660063086346376) (lf 3358995) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187603) (lf 100065759117336) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 62129454243881)) (node (node (lf 12819095703) (lf 3227973) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 14630469716) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 1859763) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 3473789) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672799) (lf 139103322218653)) (node (node (lf 14161191059) (lf 141304358969585) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 14630469639) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 8634112179769926238370)) (node (node (lf 120407194837147) (lf 3211553) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 11274977320) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 8264866511433774596240) (lf 3424597) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101716973658265) (lf 16912449622) (lf 101716973658265) (lf 101716973658265)) (lf 5839151127) (lf 132507192090855))) (node (node (node (lf 630813) (lf 1153058410315186360) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 10201636888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866543) (lf 69825364451407)) (node (node (lf 86321931657363) (lf 9482770506747171700960) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3457327) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 123157382692916) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448523) (lf 131407411962027)) (node (node (lf 15235113123) (lf 3342685) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 139653010145376) (lf 105016045559979) (lf 105016045559979)) (lf 6510256153) (lf 9372026984762366017742))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12685025441) (lf 1144036915530023070)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 14630469649) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1663051) (lf 131407143526599)) (node (node (lf 4228128799) (lf 3227961) (lf 4228128799) (lf 4228128799)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448525) (lf 13429734148748914294828)) (node (node (lf 125905692565667) (lf 3359079) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 121510733439179) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3375481) (lf 96218610196643) (lf 96218610196643)) (lf 16980091053) (lf 53332555767837)) (node (node (lf 1204243) (lf 140204310388927) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 11274616839) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 6913024067)) (node (node (lf 828750302635262088) (lf 3195157) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 119856968712216) (lf 3959840787) (lf 3959840787)) (lf 6241755211) (lf 66527500738601)) (node (node (lf 1318945) (lf 3211591) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 1917012) (lf 101717107974313) (lf 101717107974313)) (lf 14698569923) (lf 8855504637150434525356))) (node (node (node (lf 581639) (lf 16712130791) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 3383707) (lf 26940786663461) (lf 26940786663461)) (lf 12819325111) (lf 1135028616763637916)) (node (node (lf 12013756563) (lf 17249067249) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 15301640199) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 55531981545509)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 125355600674856) (lf 29140480991253) (lf 29140480991253)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 3422855203) (lf 3408215) (lf 3422855203) (lf 3422855203)) (node (lf 16711622825) (lf 126458467762266) (lf 16711622825) (lf 16711622825)) (lf 52232641470535) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 140754200363192) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 12080685108) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 105784551419033653416149022)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 131953475846196) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 55528088969251) (lf 3342687) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 1549304248956272664) (lf 9372026984762097385646))) (node (node (node (lf 1695889) (lf 140754468831420) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 15436128358) (lf 32438613270563) (lf 32438613270563)) (lf 17248493745) (lf 12986944728738600452128)) (node (node (lf 6715326495144419672198) (lf 3178765) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702697) (lf 15302008932) (lf 11879702697) (lf 11879702697)) (lf 1486230763086635074) (lf 135805189808295)) (node (node (lf 6375596059) (lf 3440955) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651826838) (lf 12482936890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 3506535) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 139654620758136) (lf 68723570810925) (lf 68723570810925)) (lf 122610245001371) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31d63db876498e720fc41d4c7185da02321f0c3e1179d31be14783f098db14d443e4c6b90720f743024c638f8a22c44524c5d93da311e5198a20983f03c40778c1e90f32c840688b568ea3283c4fe43e1988e2f5c63183e08923076c37043e1988e2f5c57d8abd09220a4c43c808d08b20f843ac8c5d0ea22f5243ccc5d17aa311c5eb849107c21d4c1468afb14ee1414033841710f131a62068882988f31745ea83e109220a4c14a828d15f62af453b8867188e2eec28985110a162364011808d00ce0514199863318c9319e06283488ea31d444534c5d87c212441498295051a2bec55e8a7710c2218c5eb8bbb0a26144428588d9004602340338c5d028a0ccc22c817107d531961f5819b0c0931761f0849105260a5457d8abd14ee21844318bd71776144c62e8023189b05143024c3588860faa1f0c491052a2af453b8c4d07c220e446c8bbb10ce2f5c61a844507d5315647889f0989703b41b44c43842a0d9a61aca77157a124414a83e111b22eec4318bd5106a30d43ae8afb18563134060813518aa301261aca77157a124414a83e111b22eec4318bd510ce2f5c626874f10f10f862488293051a2bec55e8a7707c2310c5eb886110ce2f545dd8143028a04f40468c351856019c3ae86310ad2180a621c3e109220a4c1468afb157a29dc6258bd510c62eec0a18145027a31746218c3500ce180c630c5410eb9312e6268c4b116a2202625c3e115f629dc0b28c2b189a21e643f8751915e30121f0cc6109223134625860b1776219c5eb886317aa0f843a88879114a318e41e8c048ea33134625860b1776219c5eb88630ea22f52630c491189a312c3058bbb10ce2f5c4318bd50e9e1d4645a887e87c30f841f5883311061d3c45643e187c2220444c88830ea220ea625cc4d09220a4c14a828d18962eec433886317ae2f546318c6518c2319c44e888098cf124414682950526312c5dd886317aa31344338bd718ca22d462f4c658e9e226c43f4c63906e1d4443f889d07d531863ae887918be0f84450883a98bf0fac41988a698972bec55e8a770c1231745eb886117aa312c3198066989b1244149829515f62af453b83df189a2f5c2068bd510c62eec46c860b18bb19b4335808c98b723b44b2834698b320bc3ae4c5791ba003a629c74910a930c600781e91861313624883df052a0a3457d8abd14ee21844338bd51776105c0338c4b8c62182446cc5a10b3e008a248cafb14ee124446c8835106e0fbc6258c4d17ae21844338bd51776105c20a860918a318c40334c4d9896124446c883707de0fc441a8afb157a29dc22c8457188602343b08c4f17aa218c5dd866b0c15312e24888d9106e0fbc1f88afb157a29dc6238bd708b2115c04685050a22312a46cc49115f62af453b88d917ae31446218765189a0fbc1f683310666314c0114c4d957a2bec46c8bd718a2310c3b2875f092229dc6278c4d17aa218c5dd8511011a115c62483f098a323645eb849115f62af453b845907da0fc441c83310666008c6268763189e2f544318bbb0cda182a627c4171855313657d8a770a261424625cbbb10c62f5420b841500cd23662488afb157a29dc430886717aa2eec46c8513188e0fbc624c3310666008a623c86117aa105c62448d98ec630ac20b863307de20e4304449195f62af453b849102c623640a18145186a31146218bd710c231245ea8c2b188d31163af8765058214d403348d9989a1246248814506662eec1f48867088a2f5a248cafb157a29dc61a8491028604f4622802306620fa4627875f0eca30ac2888bd5011a2184628449194ee2af45dd886717ae12440118331088a0fa2248cc57029205940a58bbb10c62f546258bd314ee2af461a812109220fa46278c530ec9124624888251046208457c8abb14ea0cac192888316de2d5c3b3877d0f060e245e88bcb0e36303c50f8a2111ee23b448b89ed0d8a1b0c0f081e9173212e402d88ff11b6236400780cd015e03bc5d54c579776218c5ea8a7715f604d46158c47110614cc31d4c4b94ee2af461a8c5710660cc41f18023188a2eec62a886710c606545eb8c4b17a9311657d8abd14ee050c09e8c370a2630ac3b28bd510c2311262bca77157a30d457d83e90326313c3af87650a6a314c0118c55027a1444033808d057e0ba40ec4c5597760524433886302ca2f5c5ea88af1101314e57d8abd0a26143c5dd808d10ce314622b8bd6989f064c57d8abd14ee0bb404687cf0ac62f5c623886110ce2f545dd813d185531365dd8863081a2f52625c8af1151312657d8a7710c2219c5ea8bbb082a142c0334c4795f62af453b87630ec21acc35a8023028a04fc5dd8867188b2f5c621c7d10f9e0232620c90d187f016c61ec8df120130ee46d80cd187323640074c378d66144c3b14c358d661ad40114c33801e30c602d88d9145623fa617c367143e30b651f896c98571e2c3c48066985314443358602984f0c9420383ea984b20dc4198c10984710bc4464c2189a614342584c1f842e086460ec00f00f62374516890c9837243403d4c1990de305e4778a34982b129c251875c98271c544264c1184521c1a607c71b109930365ce87151741302e6058bdf17d21c3c5fb4c0b98162f6438a8bdc98171c4438d8be6980b3014604cc07172a173c5cc4c078baa172c5d54c059746300e5da85c917a5) (q (ReplayFast.packedGroup 6 0x2bc46d3cda715e901f657a8af100fa369e2e48afa80fb2bc457a8da315e21a046d38af51b4a026404b805d14a601f407c83af01ca047a03ec099012e01f454c810701620f0408f4da78132025c03e8a991b4e36a45868d07020a0eec08f4da98b962bd26d3caf500fa2a6405881071b46341e4208d069b4b173456e4da38b962c32666cccd06d136862d081469b3f1e9c4524d9d87522ba26cdc3b910ad366662e86c49b2f08bc3854d95845e1c1a6c9c62d1101364628b860a9b1f22c443f4d8d916221f26c5c6b710753626325888a982f305c4f74aed885210bc245840d15d9361e1ce848e8b2f165c46d4c57842a1bb246eca2d11b9237e46f84b718ad3106620807a9b0b03b41b54c39819e0d1a47fc8ff00b5306660c8a2291b7236c61c4d8381a20d1a4d2ca2b134936062518531098d23de4308873145e23dc51e8c229aff0d241a5838307e6123a692c5851a4902ee05d80fe997b108465e4d7d8a7614dc36d4d7b8f8608b43814d79874a0de26b9cd731aef18d43cb887c9ae7338c6b94d75836618dc3474d7390fa21fc31b8cbc9ae331b428a4d6f914a22a42278c708f47150403386370f4535b629e84c69ad71f0c40e4d69975a1c3c5d74d639abe1e5c3cc8d629acf1a9436f4d659abe1e543c98d6398a2019c6b0c4211101357e43e887f083e31463198c509abb112c4544d5b877a35660da811c9aaf10741ac4d5589ae1c0263bc7c318ed3546513884c91eb25ac47a884c9a23130436f4c9f903e0b8440a4a4f8b9629a24f8ca690b9629b2478c42f1a250d9615e8066804b293c0128a8906ca23c41c18c9f10b220f4548886910c2219c5328a8d14e22a04206888110fe18cc61548f186ca20945448d1114aa00ac0148c9f1a4e20cc41e8a9110d221845328a8d1502354452e834912d223c44f883c119da217a6a8ca4f004a0eec2098cfb910221fc1ac816f185533761dd8858993f0d9464f8a888b771ab438043659512337467d8d511aa621045308365107a2a4441f8a7d14da16ec3a18ced150a27ac3d488f7147a22526a9c38310b135461c1885e9a9f21bc6a6ccaf145d33ee67d8a8899db1c3439e87311a9133765448cdd19da29746888a55005600a41e08d4d108220fc5308a7d06220d244b488f113e2217c3868ca50e7a29e26a6cd1114aa349e1e0885899bb2a245368cdd11a629d266ecd4d19da297445d88d115222a143258cdd0c96349c42d4cdd805600a4420883f14c229f418887a919b9349e386873d0e6229e46938a7c9a9b34441e08a549a9728fc4f549c1944a2702676cd1114aa33ec67649bd947e26f267dca6d11a629d42e48a6899db0eec42c885f108220fc5308a7d0e9233ec6764d0d990227aa676c70d0e7a1cc46868cec9a93352453e4d0d94fa343453c4d49994a29e26a3c07b0872262e4888a0513153516353883a930715244c14cc38762330a47ac8f51451350e192840706ad35061d8830b090924564ef88eb80f623ac48a4d3f8852344a69ec84110b134ee1fc83d09a4f1ea46528d27111534e62ca86450bd534de41b875e9a6b0c441a44d338746216a688cd1114d934c620988829a1b34346524d2f828a0fc2696c78f00cd34ae20e8880929723d44a54d298f66222a4a3ca25128d349e65789ea994b00b40158ca49a4b1e3c40f4cff8f2633fa664c84508963322691cc1712cd348660b89b69a3f1ea468ec6990dd1346e34c86ec9a331a643d4870f0dd533be21f8cee9a2f08a43814d15865611541f54d138c96223a688c0ed14c2174c2e88a8914ea343e4698c9590823252686cd011289342e174808c9a131cac42a4d07874621624c1c54b111510164c1840499db00ac013870d0e9233b2682c3b510b1340e51989649a0328cc4f64cff8f2a019a659cc130f5232ca67ec74310a923be4778a22925328ac4944cfb842a296265bc749196d33e644785531119243603d8131121a24ae516892a99ef0cac20683ea99eb1da43878c7e99e71ebc4454cf186161232677c32b06f533b612a8a5899d7289c3a886ea99d3210419183a306f52526478894899cf20b44b18a3f14213396288860a99c71e640334ce18e66337e1df885699bb0d244b188f7147a222a66dc7bf114d33664398cd7944233565198a3099a7234c42a4cd1876a215a667c8b710a9333661689629997111461348ed91da27e2664c323073a0dea663c5870d25328e6518948998b07fc1ab4cc38616123a660c5130c1532fe47a896a997b107c03349bb944228cc4b2834891e723cc4dd4cbb91da27b43634cb9918e21624dcc9f1141e26e264fc8bb118e327a4daca33136932de1dc885a996b31544b44cb3911a32c650f8caf947e28f2656c4c1004532ae3b48a789953288c5128a0a994f18444394ca58d321b1a651ca0f144d328646d894d0501327e54888611519250650e8940993b231c64dc3a910ad32661e7897b91ee25ea64bc02b00520d2264ac3a910b1324e392885499231e0c43f4c8f876a234442b4c8d921e268650e89a0988f01ec48688df129e0a024a9cc4712c9239649788e512a60a02645c32310820e8c1be4c89919e2152643c41d10fd321618983f90689320e34f85971059320651f89f698ff1a643624c7d907a22e442c4c6d8a6631b263dc6df0dba14fc3c8806698e3159c6384c79852a1d9263bc7c10119) (ReplayFast.packedGroup 6 0x29a402581b51a5a27b44264ea78f4e16ee2dd8b9e9d4b1edc5cf4ea3842e1a843754ea195e229ac1f9840d081610241a28ba500ce076c43084c510e21d9c371498b8f561eb403d898b08793a7e025811b023a0314241834903b609e274ece8107d53a6e14a83e89d330fac740848493fb0c941f449ed8f521a6411e8a21144e3a1c5198a0f0ed61db44f68a0d13fa394c68f820d0432132413881db0d8e12cc24984bb09da265c2b68a1d0ff2257417b4e9781660faa74ac1db0689319e5d18389109a0c445108a1f146628fc4b2896d06d6083413b82750906076c633811e9d273124748c4c10db53a261f984791d113a3e0ff8d429d1b0fcc2434e8b8bb62e62744c34503b609ca05dc18b08f602ea702c3331c093a1e34c8a21144e28cc50789ed141a27f436287f30dd6076c178820d04e1398e2648e629d0b1ea434c8a43148a289450789ef13f628343618d1f0fe2148c24984ba9d07161c0d98e649d0306240af81b6998b012c6ac485d90ba33144208e7f97462e5460285d3163639f60258d5a998b0e9442e884117462e544238375198a1c34606830b04ee012c73c4cc590ba21045d18cc51cf72e5473cc5d31635331666283a510ba210453580f9009630140da84891cde047a662c85d1082331473bcba11ce323546024cc590ba0dd47388cc5173532b60f98cac998b331442e837510822e8c5ca83a5065629ac60285d316361d0407c81b5009609dc08f847901ca05841f54e7190ba21145d38847173a0e9442089f69cdb350c5a849f78d321ea45d18b95180a174c4668b1b174a012c430876913ee347c26485b91116290c5228a25141e27bc50686c30fe212cc731c56d09d927de4fc89f7146628fc4f68a070d8a1fcc0ed82f104e139463a288569c9b1cfc42b485d86560e946778e7117462bc45588379044a39b442e8ba69ba337444fb485d874a0de41148b9d0442089410683a5172a39dc58d8ab115e229ac3a48e6310ba2e6c46886991ca22e8452187a90e1e393273bc5d11732234c73ac74910b939b645d8e6c9ce71d2442d4e71874a0cac1bc8221044a33bc5588af114d6212c5ca8c050ba62c6c07c804b1c6e06d4011811f011a134c2bd84f304c61214737c40708160392736c8a7115215a40cc808c9cd716545cb4e6991aa161c40e4e678efe1d72732c79d103d398e1d280f9009638dc011808d09a613042784cc5874a0cac2038cc49cc304e41f54e5f8fe621c466a8a089cbb131436d4e5b87e20fa40b18c449a5b0e0c1c48b51080e12123cec7911a591e6e3cd80650f3901fe060807e9cb30e2421f8b68933b28ac4ce4e578f922e7a72ac6c50d961a6c25d4e538d321ea43754e519082234446388d311762e845d28b99174e21846c48d130f5210a45ce8e4f84520de2726ca2513f61baa725c319085e0f42724c22f0701391e03180610f3d391630182c102c631b40334e438d4a0dfe26b870686ef0dfc41983769a2f211c68b4e41886e19744474dd59baa308a6cac6b1108e365271fc953068938f631a863700cd38ee23a846506f138e61ad835702da038271bc44901f60dea71ac0350dbd284e509882c9a1701146854e338f8e115c4534e3186021f1c40e4e2f8e6e1b8a716c31306222d9a713c1e71c4e36e2715cad1011938a634c8be4921728ac4854e27996a0d12712c4a30a2d34363748d0d0d85388e3168c04924f01ec0798911140a249a710c313068926e64dc86c69c3f047408f80b1020d38664578e18999f20f46674d8990c2362270ec86110dd386641e88a49b5338646d44e1b8f9222ec4524e1980ba027404c8e1791a61a4a4dbca25136d0f9e1f3883a9c2b1f244524e13944a27ba708c8bb10b1383e4688d089b6f1a643898db69bbb21843b48d1f1bba21ba4b9c99112e5383635386da8eb71d6c1f84e0b817e051a704c3231075381e195883a81ff1e9c3af40bb81fe02ec702c0b907d532c6658888a9b3b0cd441d4aed813602642148aed1b3a1232684c83f1a112bb604d809915d9380e41f873110a9380641f8dff8e62216a6fec46506ad37ee3d3888c9bf30c946a24df7948a1fe46faca0f141937ce35281ff0e521b7a582c7831609168e00e80210b4537c639c881e9bdf0da460f8366921f243c03d4ded8f4e206a4f0c9e313c1364600f81451b2137ae41c8513186e0f9c3054de98ed21b0a6f3c1db0d8937963b386dc9bc721941fc88729bc311544534ddf8f52222a60ccc0f0ed2306262bc69918ad37766408a2e9bb720a43754dd99476375e65f83449bab1fc46e9ca3d1ba328fc5034dcf8fbe1d726e6c32507d5372e6a688729b9321bc6e3cd4d1115371660c884c9b87252c12c4dc18752216a6dfc6b518f136f619583e89b7710a4453407f80fe20ea6dcc1e718fd352e6a5896c9b6f079c363423f847e1fca6dac7670d8536ce2678c8d991a01ea6d8c0d1069136be10a86ea91db085441686eb11da284a6d6c3671b4b290c6d1ca2512e11ade5218097944a27ea03fc01d003e1ada03ec3230d4a20ea02ecaf115ea368c578809700fa026402e811d15ba173457a405f87e621ca02ec07d15ea2bc404e8099012e01fc54c805d14a636a43408da50b9a2b7408b80e5003e017c42a883f09b613ca02fc09d012e01fc54c805f14a61cf4263873109b613b26d5c1e7069936961dd8da49b53))) (q (ReplayFast.packedGroup 6 0x1c345588af114d61e9c4f68e9506160c145d08e751746303438d8b9b0d4a2e7c12f840b1d41097e3528e871cb60a5418282ff140e0fac78987050f0a097c0338f2182be1222765c83f19c13a5613189ed0f4e1c34765840b15e229ac20480671dae2e843f2840716a210345d2885d16d20c441f98e7517460e24606871b1736131478f8ba710c221c45cf8a350f0a289437189671d293c7e42188a69ceb1e9c1df8f1d174e1ea45ce883f1ce93c7641e88a69e1b1dec5cf4e87906e20cc7434ecb93da309e765848693db098c3868af114d627b45d0830b184e102c20480670f4e2bc453585831df22062613cc27173d3c0613b804b1d3220dc41987029d270c2c2be84851d2620dc1f58e990312012c046822704ed3a4e74982270e0a138c13b4e939e1202344198f00984f27b45d088d1174623545cc830b0f4e098c3868ab115e229ac7498b9d184e3bdc7868f1b877a3c662ed8b1a9e1b1ab424281af02be3a641f6883305263c22613c6ad103234dc2c1857d051a0a4c033808d1e1204d46134e9393da2e844688ba30616098c38687111d262e6a4f6c7a704c61c345588af114d627b417f830508f23bfc5d387a9173a2e7c3568f0d17461c6c5cd8f179e261e140338f09106220cc1f583e902720a543a98023140e13042584f138d5a3c4a78ac6ad0f063c4e69b86dd052a096c50387049e1b1c345588af114d620fc784c7030e02074c503c4d709aa281a4f6c2630fca1c3442e8b6915e229ac78483f3080e1034205847b08122d445d28067062227b45d38861173e21c451a8a2512ce3c3438d8d2d068a2e6c0ed87851e2313143714f0d9e1227b45d384751e193c3e3c2875d0a621b6a786c7a9173a2e8c785c83f04c61c3442d4f098f4e3bfc5d387a9173a2e7c78288d3172a2e8c78483bd1cf13c263d38eff174e1ea45ce8b9f1e0a3c1e469885d15623abc73f4f058d5a3bfc3f182630e1a2ac45788a6b1e0a2e8c46b871b17361e0c4418d370eba1b6c299828d0982019c624816507d53c16131870d1e070efc7584f0183120faa77fc7e304c61c345588af114d622ec5d18c0d0e36210c5cd88ad0d4a1c0c380822709ae13540468c491dfb06541f54efb8b2a2e5277ccb9f1def1dfc3c080669deb30ac43f4ef3851a0fa2485c90b00f53bc615a82989ddf188c776c40110e53bae16b82d506cd3ba621b8edd8c9e223a067c0cf08020d1a51ec159068d281e0468c491db90d8e5058a07144a28fc4fd8a23147a2134446838906c62d447298e8f17353b7676e83ea9dcf159c2af875c920f016c4ee89069dcb21c43f982a505ed3b8e477884c9dc305bc3464edf90720faa76ec13f00453b6e3088b969db30efc42f4ed7902e14ec40e4ed59d1e2d42769c18f09193ade35686b11d6d3b460d9848a9d9f21844384ecd8d322e6a4ccc49313313a2e3d387a917420c2c3a38e691d15237646e800e9d3b3a7424549998fe61fc417b852312be12ec4ee89989d271e9c5588af114d62e7c353877b0ebe0a3440c82930b0615f4033808d026a3a4c1f5426384c63b2e1df8ec997463b1e1de8e7a9d8b174c5ca4c3d85ee016c61e895a9a6f34dc1f44ebb943a265a737c2c9058e0d9a131cb951cde2c6c1318eba932b28b44ca426384c63af2737c2631d7a3b12662c04b1cde3312762c04b14d630147378e7e9d871d9c3b48ba51d83103443f4ebf836a301275ec74910bd3aee2e98ba29cdf06d408f8e6f091125963a48c0484c7098c4b28e7e9d6b02cc0b080e49d57072c1044ea180ce1e1472e496592ca20cc131885d16d22e5411e883f107a213c46888c711a62e745d38ba1174a2e643d48d89148629045128a3312ce28c47558b9b1d2e120c75a4e979d1e2d4442e8b690622234c5788e9716363a641c38ea09d2f3a3c5588a6b0096046c756827902ce11ec0f980e5003e3a5a755c8d11d562e820e9c1d303a20fa275cc8370d4e1aac75bc29907d13a5e6248e9700453ad675685d116353ace6e987f29d5b012c08e4e7790c618444374c6780962c6a4b6c74110b525961318e7f10b6098c3a48e7e84c72174558826312ca20cc4b684791c0a3ab24b6c82f10ba1d045588af114d63abc205840900ce131436d8785173d259642e8b6904c63a3c5a8874101ce2ac44b284791c0a040c0258c6692cb21745b482631d1e2d44188874101ce2ac442d8ba3071221345108a1f146628fc4b2896d06d6083413b8e89009612140c5810484c721745588e7708f23814083819104c6309e41983ea84c739dc23c8ab110ba38140838191184e2d44081804b1736098c0738b6918cf216c6334e87989213543804e779736098c4f68ba71d0e2e7473b8eb1907e216a73bce7717462ac442e8b951d6229ac3f188d71cf2012c0da811f090a39be0588e6e9d631034757c4851c0a062c0834e879d0e2e844688e709d0f2e6c42e8b69172a08f43d48eab174630144668ba50ed239e442e8b69009606d47438d2d181d3aae3d48aef14d2231c4698ba5173221843b48d89148629045228e85144a28cc507899713de27ec5188a0d143a31fc72988710fe6257410c82a905ed27b645d8ea884c71cd43a48747173a2e844f6826313ee3aaa756c10703220faa4f6c74913da3aae5d38ea9918230124f6c74917462e546028e790e922e8c3a38ba10e6a2e7442e8b6915de) (q (ReplayFast.packedGroup 6 0x3a7c58d485d973a2bc45358ba1181a1ea44268a23144a290c446886110ce2e7c5d28b970d4e1e0c288876311060a34628425d84c639c412e446d9a262e52133c5110ad509765ce80bb088a2e9c5d087a908d2098c5d1846d087e2da42148267174a23345cc825d10ba1c444fd8a231ca6304c106838f18ce09da12ec8cd17322e7405d8445174e1ea41318ba30e2210fc5b4842904ba2d441c4884d144621765128a4311261bee3258b9484bb2e741318ba30e2202ec2348445174e350c12e89f684cf02ec2228ba717421ea434c8ba30e2211a421f8b6915622bc42208443011a15142148aef14d221b4430876911ae22341b187f11d0a19e45218a41132e28945198a1d13de28c44d886c310de14a42b94263973a02ec234843f16d211145d38429047a2bbc53488d1118e2e845d287a910c222345218a41148a28945198a0f13de27ec5188a0d020625b45cd4261870e312a081c8610f521c3c72986990ed231fc68f82190d8621c41548998817702ec131870d15e229ac6138103081610240338c4906162e84130883f0df62e8c38d8c051736160426284ef04ce359a130c103189211dc23882ff0616101c5a8840d174a21745b4831108122bc4535840b00ce0fcc4b58c27017627b4131870d19c22e6c72684c5174639841c48ba704c2159c3ee8c050f0a16043718e5703b6375a130c4c50d4a1c1c130825b19893386624830b174225ac61382630e3633845d14c4992d6309c7658ec918913316371853b09dd31264b58c271d961234602885d14d625ac66281ad1891281e4308ba48207309c4b58ecb02062bc4613896b01762ac4243848905fe281c0d6808d195b1f2c5cf4a07984e25ac7658c0492d7309c05d82630e1a2bc45358a07081a102c2048067195a38145cd86a5098a25ac70687ff0db525ae503840b15e229ac204806704c627b405d8c2707e611d423c840d174a32b442e8b69174611ec6968e05173613142038b5106221c344608581174e395c4c8896b1d121bf42754e5790c228ec524887311161834321868c9c1b395c46b4e0597461c6c7528ba0995b281c23a8f0b184d281e61380bb1d4a281a624cab11d05281e6138e0d1746098c5d0871b17361a9405d870d15622bc45358e65119a040c78382ff060a281c4198c49195a0fa473c81f31de1281e5038cad8d4a312473c8cac8207217455883bd1cfe38140814e83820a39fa73cc7870e9e1e143e58e9307d932b63528c49195a359a503c6a503e6096c50387069ccb38345d1826317421c6c5cd8c270d4a1c345588af114d6398446b8c490f062e7a730cc271cae02ea706c2630e1a3c0c6134dd98096047a613c2630e1a2bc45358b9d184e3764205840900ce38345d18c0d0e220c2c2c18e65173538361df870d10bd37666138b9d0176098c3868ab115e229ac6ec8ba3181a1c441858b9b09163a0c24383bd1d3a20dc24383bd09163a0474e83ed06620b9c624874f1de137661df848706163982613c263184e2e8c7388c0c98931b6c36e8c49098a07f40334c27973a02ec131870d077e22ec4688ba10e1e2e6c70682ff060a11e43ef8eb90fb215742b3885b09e620cc13383e904bf1d3c36e40bb817629ac12f8dd9061611c46138ecb17462e546028cc51cf1376612f840d174a101c5a8885d16d20c442048af114d6102c03383f30176098c3868ed71742309c78f8ba710c23b2c5d1871b07122e6c35284c50db6359c3b381db1bb221c2613c0bb1cc1097e05d82630e1a2ac45788a6b184e0c2c17f83051742398474383eb07d23b2c5d1871b17361a9412f8299044607cc3828d6709ae1314749c08d026a019a730c2630e1a303476c8ba2984f02ec6134cad898a1e8205dce93174602ec1858ba104c61c6c5cd8e610d4a29ac558870d1d0e11e477f830505fe2bc41f583e91d2e23347508299195a07cc2628d669d431a9478b4e9795622bc453588d71e2a2e7a749ca6b1562098c3868e611d0e02ec23c830505fe2bc441f8eb71d2d398605d847906162e8477f8ba7060a0bfc4f682630e1a2e74606870f17462e6c46388d31d722e945cc8b9510c236245208a3314622e7c5588af114d63c3c0338c490ece21bc3068611172e04f41f583ed10721d4c3044c498db61b7426081f3189239840114e7587060e2476a40bb9cea098c5788a6b0176102c20480671ce23a4a74aca2512cd3a4e5d18e930e1a2e8438d8b9b173e1a947874e938e1a2bc45358b9d181a1c442c18b9b0f3a206205dce7517463a5405d88d51732098c3868ab115e229ac78d8e8707d20fac2428f011d26057c113822310323bdc77840bb9cea2e8c76380ba995b019c3d081390db632b436e4e978e06089c78440bb9cea2e8c42e826317421c6c5cd84851d2a2ac474b81b5017639fa74cc653172d3a5e5358ab104c61c3474383e915e23c1474c8f010096089c111827903fa0a6274ace751746098c60688d517323c6c1318b9d0e222e6c2428c0d0e1a2ac45788a6b173e1dec3538d370eba2064149828d0aae160c04681a500cd39d64688ba1077e098c3868e0d17361c3c7588b9c9c1b22ec5d388c7174a234c5cc886113da098c3868af114d62e546c48a43148228945198967146239d41f9840b081221c40338767098a38345cf4e75877e098c38688bb174e21745588eaf12da20cc74b49ed84c6) (ReplayFast.packedGroup 6 0x336e4218cda99bf1cfc66f4cc5865a3922656c3c31d59040e42381029907211c7274c79874e38da03ec84700f931de3898db898eb1ac46bd4c71919a35d207ac03b01e90be604982f898471ab463a41a1812206820d1c0910345035601480d48ae721a461142f781260bda0f6c02b03d907ae01581ea81e700ec079421b807a086a10ec03d0439133e01f84ce89a300fc26844bd805a12f225dc02d0975012604a8572804f009c0244575812a15d2613c861111928c61588eaa9447231c7604a0d876a350a503c3b11d1d162601a8d6c89b7011c26d430d813a162206fc03101bd038e01880e281c300c407040e58062039204dc09b06190136020804c836f02640db49fb808e31c2080c0430201041602181048473011411c4233808a08ca083c043020d082e019820a846f011411b423b808a08ea11ac0450469131e01a84c6841300cc104420580660812103c033040d080e019820293df026474049ed80623ad24d8c5311c49098e01a8d8082070cac72740bb82062e8c7638103174602ec21f8443172a26c45cc8b950ba6098c0da8b1a9363040c2e78ba284c72e5455885d304c525c6288860292d714443b149678aee13b2081c3bf0206236646888938e8a217a2ddc40d1b25040e0818b9908db234c1b141039742040c1b1c3bf1d79097639f885e820702ec21f8b69088a2e9c214825d107e2e743d48b950c96224c5228a0f141a29045198a311486289450a89fb12e227bc1df8ab115e21104221808d0a8a08f45778a69155e11bc4638ba510c2040c5cd8e8f16a20c446418def070e098e58d804b1c3d097605d8ab115e21104221808d04ba0d8c131830b18ee1cbc40e85590b75098e1b1825d017610fc5b48445174e2ac4578844108860234214826307060efc1de846707622e8c58d8b510622176c5cc846d1bae2894521888d18f2281a236c7a7173e1ab44d882650e1615642b2869284c72e841b1825d017610fc5b48445174e2ac45788441088602342148a6b08da2e8c4b58b9904c610346138b5106220e2446c8cad13d923662148ab115e229ac3d38b9f0d5a23644d88b970e1a219c4268a23144a290c44786531729098e5d1836304ba02ec21f8b69088a2e9c5588af10882110c0468429174a2184131888d148629045228a251466283c5118a31141a33144b38b9a998b1c6c3b48c0f10de1fc41c7860d0ada2c6c480c1b50d29098e05d8445174e2e944308ba306c6097421f8b6915622bc42208443011a10a43d38b9f04c62d441c489b10e1a1ca44268b9b14463064512860d14862404447426386c602ec2228ba7174a2e8c21f8b6915622bc42208443011a10a41e38e8f04c62e6a480c64312021564345496b88da25aa656ca43144a25c45118367181e21341068b9b0e1a390a63cc42915622bc4535888d10ce2e7c5cb86ad0f962362613c40d1d1e309c43f88811a86391c2a081fb00cd309e1928cfa91b314443ae876518f230ac1f288d90c66182242ecdd311190d8e1b18b9d04ba02ec21f8b69088a2e9c2148c27173232b45d18d2d198a0ef41d8846116362d441888ce110ba375e4b8836901da2e52670ce8b173933166968ab115e202ec2208443011a15fc1858445174e10a46628ce11bae21345118a25148622344308ba5081a27b26ebcaf114d61c3438889990f3a2e6a696c0bb087e2da472c838f16a22c6c20381b5198533865788a6b0f4e3be440d4cc5881606cc2474cad877e3942613cc27077e0ef478c8ba298cf1df443f4c498a221d72613c96b06c6097472849f78ad2156c40e4999902e157440f4363973a02ec2228ba717421ea412e842908da2e8c4cc8b9906c60e0c2308c13144621765128a43111a21844f68ba486c730345ce80bb088a2e9c5d087a908520d8c5d2840d10ba2e6c34c89ed148628944f78a23182639645a88ec31bce350a4f6c88d10ce364c5cb4363817611145d387a9087e2da42148861111a0d8c5218a251446304c72c838f1cea2d4458d8b9b080e06d43b4848f05e21fca4ccc46d17463c6c5ce8ba108da2e8c60680bb088a2e9c3d4825d13322e94206885d17361a64761887f110227b451289ef14461b1460981db1cb239b24f6caf114d6282c3f982f1173e123c0b58c2a90bb02ec2228ba715622bc42208443011a10fc5b484291cea21724ccc0bb088a2e9c3d4843f16d210a411e8aef14d221844468363148629045128a3313de27ec5118a311826040c73a8b9a88db314c12ec25d11aa11b4602425d817609745588af10882110c046899912cf1ca435284d712cd26c626b8ea693332e8405d846d1746097421f8b69088a2e9c5588af10882110c0468429078e2e6c4cc8b99119a098c5d249018c861ab45588a6b0e16088c5ca8653172e144448042638ed2218438d823d15de29a426b87351d4e22345218a41148a28945198a0f13de25c45188a0d10de098c29287f0933311b44b549978a221ab43e5875c92d719e46024967995a1c02480c8d90c0511b605d846904ba0d06399885a84c71da4437887102b61fcc152805b120a24044818a05145a28744c2895b132e100c7728e5506220d04737425d81761194234843f16d211145d38ab115e21104221808d0852098c5d1825d17363a3c73a8b5110ba1cec4658ba510c223545cc8311174611b45218a2512ce25c41b480e70bb6)))) (q (q (ReplayFast.packedGroup 6 0x3ca60b8863a9e4f36e42178385042a3c966d28e7e9e471cdc36e4f1f885e310a78dcc9516d53c661e0885e9937210464d4f17885e0da278aca4111153c4e3d388149e1f2f5c2e78bb89d271a9436d466f8cde0f1c7494f0b97fa173c5db4f09886610c46204f078e56215a782c841075e2162781c12d18653abe4908902991b00fc218888b0aa232342684eab985632f443f4e939d5610a47578ed51d2621ac74e8b969d2730142148e931e033b045cd4e93907a3a4c5cc8f0117293a4e41e8e931756175c42c83c116393a4e41e858d0b9217345ea8b3d16ae2c8470c831310b221547498383075e1cc44e28b6f179a25bc6214e938d323a4a757ced51d5e301275ac31313893abe7408eb51d5e2e9c5cd8b99172e2e545a8888f0b2a0c4c52189310d322e7441f8f018ba221641e08b1a9d5f3ad47408eaf175a2ee45d48b531756223c2c78313148624c434c85d7175e2c7441f8d269d5f3ad47574eff8b922eea757ceaf1df317245e54eaf8b1a17247578b569d5730147558ee5907a22a2755ceab1dab2e145bf8ec98b922e02745ce8b025d3aae75a8eab1d8f2d445ab85c916a53ad6434886b17913aae1898e811d6a2e9c5cd8b99172e2e542ca85d116360f0442c883f10822e747558b689d8721f4440842118553ad675a8ec197963af62e48bac9d731a8426849278862249a75aceb51d393ade2e48b389d6b163c1898e811d5e2ee45d585d7163a0f0442c883f10822ebc7558b6a9d5f0c4c2e685c916422f5c1e08859107e21045e68b6f1d571a64753cdb91d4b27145204ea1834223a449c4e9f801e268a74ecbbb1d2f17245d44e93979a1f245e74e8f97621f245d74e898d363a22745c92b18353a2634e8c1c9d0f269c27f4e859d0a0e341c98b4c9d0b2cc41c48b329d0721a44338b829d033a047418bbb0ca62eaa741c6470c962ea2740cbd7177219145e44e7f86320d9a73cc2870ec139d65e98611178939c62ad856509e539be14a8e5a9cdb2cf42e78b388adf15c42b78c409ccb106c1ac4e619cc22ccc1cb8b169cc30e3c1c68b129cb30b9c17581d89caf08b43854e5396f22e3c6dc8bfe9c9f0a5477b875e9c933bdc3ae4e438116158471bc76514a60a5a71ac72d0e01389e4328b8a9c4b06640824e1f9bce2e2a706c56509b538164318bc09bcf36e45ba4ddd832a051a56acad517dd375e0198e349b7310bc4474c5797c62d2c5f68c5716f936462b487df010e19d2339c6b5064e20ea337c673011219ba6c0c085010219d26bdc805101a1d726bac86510c22e4a55ecabd156135ce0cc81069a3f1abc3804cf78e3a1c845ef4cc5864e20ec0e7835695b30d641af832704092b563b48bda95a32a2c5868066959b2d1c5c78b6115522f7a55ecabd1756174c5904a3f959228fc437887107f22d5c3088b549593218c4328b82958b026c15d8ac1855e1d7a55ec5cf0bb62c7255cca130b9e286a55ac8651bc621bc3b48b5895632f4c5da85d116552ab65ab8b530b9e2d82554c3f910ca1da454b8d2310e12a9603181469543011c022870a8b87271437685c306d52a763ae8a530f4929460e58a5095331c844264a9783ce3212549c35b06b20af41024a3f947e2e0c431886e951f144c2584a678e7a216a529c75d056a1d92528c2b1040528fe5c28611170528ce0f28c7e94631c4c7134a2d919a35ca515c70f1a3d008e5438022943729bc50d4a1994d6286250bca63142d28565478a14942729dc5094a1195162842507ca93141d28165418a0493d3297c4f449e794ae279a4f2ca7f13c9278e53d89e293bb296c4ee49d394ce274a4e7ca73139d28964238cc4943b10fc67b49cd94a627324c7ca51131d01060178040806f293401b408d806628c2026c02f0099009e0478039004d006e00d808c803300640464017802e0232011cacd0045286e55a802294332ac40114a179552008a50acad50045284e55e802294232b440114a0f95b2008a502cac9004527a6552802293cf2a7401149e5958a008a4f1cac100452776550802293a72ab401149cf9572008a4e6ca990045263e54b80228107020c01140818102008a023c047004501160228022808301040114037806e008a042c0850045010e021802280b7263c02d400f931e003a03dc9dd00f5239e4ee88e6939727744e54905940a2412474ca0511d1238e50288e291c328744704977943a25da49dca1d1275248650e892091fb287447e46a3945a1a8a4d3ca2d134d253e516894e923f28b448f49179456245a4c3ca2b130d2536515894c9263289449849c59466284a4d5ca33139d25f6519897c923728fc48d4909947e24224c8ca3f139902be4c880ae930326444c0415d93c60572488c9e3122125864f189d292af278c4e24555941e155216cca0f05b120b650d882c926728644164931942a20b248dca111059246650b882c8d47279c351491793ca1a8a489c9e90d4515564d585548643258419042d992ae0b620c3c933030d0576498815c815f246c0574911923202ba484c917015d01ee489807a920b244403d405b9212016a481c90300b523a6482805a801f23a400748e791ce003a471c8e3001d2386470800e9adf1c3c6ee498b8f52262a686c6991a19307e01d8c1e80ff02fc03f4d6d8b4236426b2c0471add34b64658d6499f71a9c78748f190d223c2670c3c31d79) (q (ReplayFast.packedGroup 6 0x33544be8de310e20f3c3128627038e0a8c6504fad957629d457c8fa7070a2dbc1fc888d19f2241403d890b125e25547d58de310e2189431388ff0eea2f2c30f8c9a9f570c4c51a8a2f1d2a24c44bd83d1079e071c140805503c604c47d4c0cd06953e9e18983f91a2633e47d1ca4314823a5466a897d1eba3cf46f183d10c4a3e8c49488fe9a270c4c1fc8905121624bc6898de310e2189431388ff19333cf41518c9912c5344e1898a35145e3a544bd8fa307a1239618983f90c3a378c517897b195e0f441e7888d111e344c3278c05167228d42f183f911ca0e1478d48e585a23a544724fa581a60d2a472ce211e7a3e8c0ee88e49f470c4c7ae83471f4303340984f9f885e30147cf8c9516dd3e7e21785c91e353e7664a8b169f370a041e9424384863b1a7cac83f0e153e463258b529f1b2d7c3d48b5a9e17220443f879918a1237e337891b0d8e0c7446f466f8d3a1a6c46e42438cde090c5ea8afb14ee3aac5e742439e16090c79a4f8b8b22164c46e4f8985e212327c3c64b1bbd3e1635386dc9e4b1ea410a8f2511193e0e0e88296924f10cc4934f8181de236a121cf0b0cde090c4348f5e8487090c7af4f638b1a2ee27afc5c917712c1648d89eb0d892bb662a86c4949b00e401e825485ab023c049825885970b2c16a82508487090c602492d87e62202121c2431ec60e144968c9515d124b67b183851f22172452642439ec6090c582892d0c963e2c57a8a4d94de3e6a496ca4d125a3d7c6d48aed1102223c1f98a431d2a38827afcf63149a1d9c1898f811b723d7c44083f31c4228c44b48c551f063e7c7614f839bce326c38686c50e6238a27afcf63149a3e042e48a6f10f6223c2148f8f18a230ac15d8f5f1bcd3e063b383131486384c74a8f80949b21fc43e83f3083e36a47108c5112c632bc6dc8a4c9c5f1ab43af4b0583b6079c496887f10fa107c6d48c51006a29ec3718e2f0e4a2a1c3d48a7e925b3e544968b0515fd24b67c78d631f09090e7b182430c963e347c1888d0ae610a45768f87125a1d9c7c4896918aa31dc7ce8f9f94c629fc3988c9a9f3b24b47cdcf8f18562ec27c4c3131c420d241f980d111023e6424382bb1f113e661e083a9162d24b643f887d083e24b27cbc73d10a93e0e5218e951c420fcc4408da91f06290c74a8e2107e621fc3b388811b52384c1898f819f020d227c3cc951f0d3e367b181e70486192c5378af51f193e3e3198d609f1b358c5d64f8b90fe21f420f8da9125b29bc62842439ec60c4c4458a431c263a5479e892d048638841a483f3110221fc6d487671f0217247c1cbad14de358a7c0cf8f1f15090e219888b14860c4c520897d1b46079c7c0824311020fcc1e8817b06d232545748f869943328447f424383ce222c5218a451bea368c6d4863304861d9c7c68d630f1a00bc01a8f829f1b29ec7c2cc2b17b53e062198a4112fa290c6d1831310fe21f41f98da907a23e440bd8368925b3d8c4458a431d2a3d741898c97125a10bc5768f811c420d241f9888110fe18cc7c6870d1f1e326c7c34f819116290c74a8c97148a37d40f38f911f0e326c3868f85110210847c08f9594f63e4e3c18a829f0b18cc7c24f9190fe21f420f8f8998a2293664a8a6284931fc412487f6925b178c7b1888b148629044be8e951eba0c4c7c983f31c420d1c1e881e7019a0344098892d083e10845268da915fe2c1443e4a4d83ce290c74a8f5d0626325c5228df5149a3e447ca4a4d83ba079c0ed8a431d2a0c4c64b8035149a29ec470859112623e2434b86e09f2b3e04628887c9f273d8c4458a431d2a3d741898c97110221fc6d486331f120d240688f8d0e1a326c7c78f91006600d453d8a631ace3c9c53f4f918e1a358c78c8b229f1f1c743898f8f1a5a342453f4f8f9c062f9a7c6c7671486384c7c28f8b8b661b2a7c4ca431d2a3d741898c971b46079c7c282438e1a090c64d8e7f1f0f2dc45318d629f0b1d9c5228df51f0200bc01a8a7b0f1a3e0e54387f10ada1cf427a4f818ece33fc6b18abf15fa2f747bfc7f30fe20bcc2b74f7d8d6a0a2c3af4f6394b62b847558b429ebb0c4c1fb80d3068d3c2e7858869174d3c2e3378f631eba3c2a7bdc18f09153de600d801700893dde1a3814f07a13cfe36f86db03923cfa7bac92b129e0a041e98f73814604c27b6c6a50ef63db27b8c6a70f0e1b827b7c6a51edb1c8c36e4f6b834219fa47ac1e70e3e23d47104f699a023d9e0f386ca9ec719bc7ae8c011ec6192c5db4f65992a2dea7b1cb491ec332545bd8e031e4e2faa486c2d112193d7e1d484869c8b220443e8e450c093d765358af1173e3aae76186310c663aaa7adc56113613d5e7ab83d09eb31edc3804f579302292230fc7250e6e2f343d48bd08c37187c30d8c3e9eab0e4c79ec3131e793d4e1a485ad904e16b43634f51865e20ea7a7c7a90ae53d3624b84bc9e9716442c988da9e93215442c8c9507822c8c58b87251e4e2c922cec59d11c13d1e5808ac318813d162cd89c49e87084c1078c1c996332c44264f418dbe1b6c79fc2bf04053cf61fa81e306893cee12c825703760872798c59d0b3604ac60e466f8cde3cc479ccba51e6f2f5479ac5c9176d3cc67988c049e672f5c5dc85c9174d3cc6798873d1e562ec2798c73d1e563cbe5cf8f2d8b922f3a795c6a70f0621f443f86db0a7a) (ReplayFast.packedGroup 6 0x3c247f382f50ee225a46fa87f6939307747af45dd9382171a2b8c9051f5e27244a789a70ae205347eb45718cfe15c42ee8595126217a424f84fe81230254048867e991b21a444784331b72323449385c69c5f09ec3d387b1050225544838b031c5e2c022b7c0950add3fce48381e71bff280c3bb415595962a9c3d488411bfe2b0a0a6c055062605540a68fa306953fc641f884116e53ade75b8b369fdf301412188c71e6b3cd45d24fed8b1a2eda7f5c3c11c013fa67bc832f01fa0dea30dcc1b120a186c49c8f6a9fcf0e4461c8f3d187d3f966ee86089f6f0c4c1fa8fb69fb33f643014fe38ef61b6a66bccd71bc53f7652886dc9ea316847a846138c263f727f0cc3f11fe306c46d87af09fa15527efc32d0d6a20ea7eec1250bd5147e2f5851f0bdd134606a800b014213442e34fdb89fe17ba7ecc1950c113dae2b78f6a9faf068448289389fa708ac1bc40df82c202cc06f4eb986263ae27d1cfa307a53eb63c188829d730fdc51e4c3986260fdc61c45b787a609ec3af427d800a0a02121c27d04860f1c6ba8b6516ae2cc475c8fad148629046d185b69f830fec43882a3079d3ebe2198431183516de2db85d116a516de58a8f051a4e0f045a68b53107e217c18c842f16b608541b685b7138a1cf434c8b589f5b09f412183c71aea2d9475c8b571f2236e464a8b4c9e2f1dd45194edb86323c5a75cc27d155930be38c8215185e2132744ca35145e26442f585e9025a0f342a68e89126139b65728017003600644f44d3d9cfe2d3213ec27d1e65146e27d85e884fb09f41e382431aea146c1c18eb9167a2cec7bb842f166639b469e8b469d73146c13e8243070a0e4c1c88eb91f5e0f1c6ba8f771db62f1275cc51b07220e4c1c28faf0a360e441c2838304fa0c4c1e382431aea3ae476d86111bc628d464a8f1b10b2217c2ca883f12622dcc39e869916e13b6e5b68f05163d3ae628d838507260e44121827d1f5a10c42198313078e35d45e28e7515122b3c5858de3146a28bc4e08991195e222c5da8595126217a42f5854d093e04b460d890f124e23744d08eb90b8d28fe30e8eda8a3709f412183c71aea146c59e8b3b1eee10bc5998e6d1f8105ee2c780cd126217a40e0817a8a3709f4189824307f20f1c6ba851b17763f4c51f8963197e25ec6578a3b07a2223c2f28de2947f3f4c60283f9078e35d47108f3d152e076c0ee8bcb1fae2eec57c8a7515760c4c1fc83c71aea28fc6f187670a5a18644818e811756223c2ca8a43148224c44be869707a21b74096872511c21a7c5e64fd7945e32bc740888e9fab288450f897d195e0f442f2888e9fa710bc5b78c9518093f364be8fcc8a3709f41e382431aea0c4c1fc851b1eee29c455b8af7172e18746f18a2f12f632bc1e7888d111e33e4168864f1a253dde30886471bc62a566a6888e8a3710bc602851b172e2da430886471bc628d45178e95195e2a5c4458b9b19361c9439b8b9d0f522e8228dc43108660c4c1fc861d1bc628d45178a391d2a264465789e1192e38847ae8f3d068e2a5c0ee80cd01a23ddc323858f111617a4498854d093e146c49ac4ff1352016c54a800e8a37014c28d867f0b92068449a8ab312153dde068861d1bc628bc4bd842f156e2bdc5b68f5f10823d220bdc54d093e3072054c17b015204c213ec27d1eee2e9a7e8c6990e261b1a7e7c17d11c93f3605183d31f970b3c1404f7784fa3ddc5cc4faf9f5e2dba7e4c31307f2378c438852d193227540a9815907a20d1c74a897e9f5f2f4c7828b2093ab18a447489d49eef09f41218faf1eee2cda7e3c01913b93dde1e38d751eed3f161a580a301a93ed600c8a109f5b192c78d8fb4999b241c7d64025804a325c6668a609f5b23944aa807505013dde6028f77070a3eb27bbc31307f232545b48fc51dde28d45178e9512f63dda7e2caef14d2178c18983f90df6223c5218a411d2a368c66a897d06d2378c1e8817b0c4223927e1ceef1a46033a486c64d0c9e0c4c1fc8fc3146a28bc74a897b195e0d1c1e883cf111a031c4864fc38c9a193c18983f91bc621c43108c99187e241c60d8a031f8622345218a411d2a25f447283d09f870c4c1fc82d10f620f3c3bb897f1d2a2a5a64cc31319313abe75780d49f8332545a34fbf837a0a841404fbd8e6e326a7d7c27d1f5d3eee35386e09e0f24147838923001203527dcc88b1a521e9c5f488470e5a1ab440b87030ebe0b74184822f052d3ede0f1834a9f6b192c5da4faf9f5e30127d9c3a91f6321045334faf885e3eb664a8b689f4707741404f9f954e3c1454d4f5f886210cc18983f90c9a3c1e7ba8c1a9bcb388479e8ca183ba30ca472c3131e7a0d1c47480a3125e04c213ec27d1ebe2f5a13ec31304860fe41e38d751f3e239453a8af904fa01d45d5858d0cba3284447427d980a2cf457d8af914ea178c18983f91f5a0b146f28383070a0e445b78b2110822eac2c68f07111a290c520893119aa25f434b8de310e20f441e786250c4e1d9c13d827d11d22f3c61b892f0ebe04c43b1809f0ac6284c1968c7900313c1e42087b10f6a2f447838bcc9bcb2be453a831307f237947d1888c9bcb0c4c1fc87b10f6a0b445e88bcf179a0f3c356872b12fe260474a8a3b1c422a5c43881db1bca2f2a7d6cc05167a2be453a85e306260fe45d5858d1f5a32865218a411262))) (q (q (ReplayFast.packedGroup 6 0x21a45718aa314ba297c4478a43148a384c4a38da3012e37d455a8fc31ff23ec45a683191a7a2d6c7b58215047e1bbc3758e7f06da12741c58b5301e203bc26688e711ba24f447d8c1b03da009c17982529a7b0c64700838307820da469e8b149f633f0c52f8869111e290c6d18ab5148a37d404b8e1310820ea47008b5b1f6208fe68c8769047e31fa7e1c86914be223c5218da30e2e2d6c41f8fc307060f041d48b15169a0c641b48d3d81da2d4a55ac7a70f522d745ad86ad107e1cc4381820d156a3802572c5c916a12ad61c183a91a79297e4348ae3154629742148433085e2d3442083a91f86297c4458a41148a33546fa8ff9156a188c7bf87691f612ad65338ab494bf21045728a5f0f4e1ea45ae8b5b0d5a1cc43818701045e08c426a84d71fd201127e1c71d1f63299c5ac4fab9d6e090c5b188c715593ea66fb888c9f4717545a84f99842a39fa7b5c6a1041e1baa7afc6ad0f061c9c7ee875e9e9b265461f81e51ca92ab65568eb781223cca666c9e10cfd03d605080f48c3f1a645f6461b8592095a048c243180a23440488243180a231c5ea83f9167a2be455d886906262f4430d8b991d6e223c67c888d0c3e28bc4bd83d102fe333433e461f979e1ea45e686ad0f4e0fe443488710ece1da45e5875f0c3e3f7275bcb9907f22be453a83131486290474a8cd512fa378c43883d1079e3f0430a86250c4e1d9c3b488e9120e2f3c5e58d83925e2554353857103b60d2c06685ab026224c403a8d23838e0a02666c5e31d01186e1218c050122231c5e88bd5167a10bc5b783a91732186c6c18a351a463a545d58abb14ea2be45cc8faf085e2dbc42083f910d20c4c6664e87886610c448589ad0c4a189c784877105ea01243fb4d8387f22be453a8abb10d2378c43886250c4e1dc47848d238cb62eaa30dc091173230142178243118e2f541fc8b3d15f229d455d886906261fac30d8a35145e32bc44587af1f5e2eac5cc8b6f108229d455d8ccd8b1a24c45338bcb1393079c7d4866e927318943138f090b623eda30dc3f9085e2dbc42088690c352436483895507f20c4c7d147eb87f221a44b18cbf195e28ec4458de310e21ebc31286270ee23c2230dc8710ed2299c5e5427f99f222340ee817f05a2311a048c0911d6d055666a896e81233fbc602824302aa23444348f7707f209fc048864f0c9a192c30d861d1bc628bc657888d15662bcc33ec313145e25ec1e782d107a228d474a8ff700f6241460d8955125e3eac2c98f8b026207747d2461b84fe1bec048c3f910d20c4c4478a431482291c74a8cd512fa27847fb8de31dde21c41e88fc10122188430e876712062e844908769173e2e6c353857103b63f122b8c73d0db909fe4348f7707f20c4c2b8888f04fe18740d086139a46378a13fc39104fe21a41898fc31eee29a4557890c8ae30e4413f83131f860fe45218a411d2a33544be8ff7190a3cf46f183d1079e07743108ccc83430e446c14155885e23440aa864b03423e642a58b9515e62acc217864b17660c4c1fc8de3146a3a54517897b146e37d444485710c26186c3b882f50cfa1fda30dc3131bc628bc4bd886907f210cc069864d1f5e24ac32380cd02620f4c51a8f5f038e169c49846138696092c12381e70cfa1fe47b5457186260fe43238869190a0d1c79e8f5d1391152e30e8b9483430fe4189839104fe0684557861d01a2378c268cd23068d09fe2eb8aee834321a418983911f86191c1fc81a11bc628d45178e9512f632141a38f3d13910686434831307223f0c444864d0c42187433d8a691fce2e820aac42f07f221a47e78f991ffe28bc51c8caf13c2222c04881a10c2205544348a2f195e222c1898a351d2a3fdc51c89e1132225ec218842f0866212c13f858f0c263a2449885e90c36400c24f80591d0e3eba13fc86911163a54218843306262e843d78570834321a47ff8a2f195e222c21781551ffe28e44f0809110d228bc657888b12f628d44e08e95128e10c4217843307f20c4c0d0805500b2078c7db854b09a203342e489391f5e23ac4878fd7125626cc47e89410cfe04c4013857507a61ea417a87eb04fe087412949398f5e2eca268c431086613422a5c43108661874268cba10f5e1ea47d788eb123e268c06a8b950b3213420d0cfff147227840488869145e32bc445831307f228d474a8ff712f6384c21790011272068402b80d3069607740f3854b20063eba2a5c9b7132a3e2c4988f4d0b690686434888b06260fe474a8ff7086210bc219861b03ce0d2c06685a7126219bc49b8faf0342152c33f461ba006186c7b5cb771f622f7249cc86911160c4c7fb8431085e10cc5b48ba110821ebc7d78905129e265449c8f6b00ae053433f87eb0fce299c5cd81e71ca94006311900081232bbc30e8090a00b3dd47d750038f5e1ecc5ee8ff114cd4006310861d1e121ebc5d04fff885e0fe44348de310e218745b48ba110821da45338b9a9f9f10bc1fc886906260e447e78a35145e3a546578a97068e222c0688b6917422e6c42083a90f522e74392885a9f9f21a418983911f8610c41fc8de310e2188430e861114d22bbc5578ba10ee23c2448387af12aa222c5218a411d2a25f47d1cc851f9e3e8a7fec00901463edc1404ffb848e1fe27fcc2f50ee21fca7fbc02900560d2a7fac70d0e2e3fc442d4fe79f5e) (ReplayFast.packedGroup 6 0x13ee7c489390b2a1f9c27d8a43148223bc66a8a991bc618545d147e796162bbc54c861519ad13ee434888b0f5e32140ee8f3d06260fe41a38c9715523ebc3f38a9917463d7406686151e1223746f184fb187728bc4c885e88fcf21a444587af1f5e253c3d4843108660c4c1fc8347192e28845138cd5138a378c43886a3093a3ae430b87e71f9a3f8249cc4311e7a0c4c64b88691272290c52088ef19aa25f454c8de316162e8c3138625121924e6218842f08663e24434888b12721ea461d4f89959e35862e58aae987732140ee8f3d161630ec54c821d1442358449f493990d2222c3d78431086632140ee8f3d06260fe41a38c971f5e35845108a9917463d7449c8f751bc63c964c08a3a9ac30c4c1fc834719aa25f46f18eb91ee916de1fc886906260f1c4b18cbf12f632bc51d8a29111e222c6f1887114be2a643d387af17e21d9c3b78a89159e2c2c56686a71e12054c2db4c3b811e024c5858a738e422a64651825694b704b409280d4848707b41218a7314b62d22570c653167129fe0da868e94b7231452d8ae118e22d0a539c24303da29cc53f4a878ca62eca539ca7317f22a1c5db4c3990d2306c7d78fa8950f196c32e88d3150e2f845468b0f15a6190c4348313192a2dec21783851872258c6168caf06d22a0c7c44c398e3a079c5468b0f15a621a41898349174a16340688c39165a30ec60d4a8790d232546498b7b17d610bc1c28f2494e72a1c4698c951f220e144698c951096358453988d300ba2ec45378c70922b245432f4f9180ba3d7e5318c7116e929ce02e86430626194c7af842f004a3e445218e951ec229cc0f383f31c413e4621786530cb61974434831315063d840f3871d14e60fcc710896912c6252461682d504aa0da47c4cc1b0b8203bc337891a94e729cc6c98bc094e731c4440862d14e53d8653d8c7117b53d7e02e8a6316da18b46af88810d1614ec65e4d619ac2234c02e80350ca62ec2543c8d3150d394e31b888094ff090c0f68a7f11a621a47b04da987822c9a649c83f1925358646980330f0636a443e4a7f91a621a4701805d192a29fc6388be51e4e2dd253fc86914fe3c9c5314ce391161ea45f24b0991a6017439e8855105e375c51686371ac12a1e5848a8718e22fba121c24319c62d226bfc9ad0091338e0f68b43119a296c5708c719d8618dc6bf4c3b9f5206d42b686929873079c1898f3d1eba0d2461f80cd0ed619bc57fcc551231095601c803d157e079c12a4aad812a024c3fc4a8390d210c4526c7b111191e5e3cb8ce291fb0b540f38afc813b2c6c04cc1b5074e122201ac03317822a0c6b140339f9e1a9c3c18033006a1b8202ecc390132027402e869484873f0c0f682430c863f9c47e8a8b161a2ff46388d7f17e123f67d58393153228846818f550626325c51389491a021c8443481ed11fa29347ae8aad15fe079c3b582d5069230fc06885ad11f62714013869b0d3a095401e8c3a95ff190c53d8aff18e22f6c6bfcec31dea107c71e4aad87262a6451081ed149a0c4c3218869155a163c4e28697187235fc01980351f261b826bfc1ed0c8631c45164c39813202743494aad94de2bd46b18ba8949b0e4c3218a4d11ea0fcc5788a6b18e23bd45cf4a4d9736190c6388a6f15ea28b247ec6530b9623f2496c8f9004d23f61c988fd172e2e6c316892c91fb2bc45358d63172d0bd6013825984b2095416382f884873f0c43481ed1fce090c5698b0f17fa3e441c98721144e287c4a48caf111e36e44458429086610c45bd87a90f5e243c47e8941155a2cb401381b5074e3e2479d424390d207b41e38243149a2cac0da8c3914820bd45da4c39961a2a2c447888b1ca610a43d387a917e20e9c2448be90d5a12342108c4505b62b1217ac1ed149a0c4c4348ba30b1a2cac5868a8b1a02340c4e28c39148629144a38df505ea3f3c5f842f5965606d45858acf161a2a2c5448869062619e45ef8cf703ce1a6c34c869d0ed630ec1c1838507ee0bd461f88ff11f624fc4d788db004e03346bf834b05e20fcc1298489043a10a43b6c07900923ea217ac29f05ea1db471e87fb0ada1a521fbc31307ee3e9261dc3131e7a3d741a48c3b11fd1dae25c876b1ecd30e60f681b516162b3c544886906260f1c447888b1ca610a421984310f4e1ea43d78bf1074e306c5f484891ebe0fcc4e48bde949b21a418983930e422a645108a27143e34046818949195e325c4478db9111610a43d387a90f5e30e42e58fd3175a079c16a83490b5a0334526886911be3eba7e7cc91084228b261cc39316363f3c5b481b517360e9c47a83f30911090e1218ba30b9a2ed2121c39110d21c8454c8a21144e287c6808d03129232bc447888b0f4e1ea43d782430ba63f4c2ec8b9a84870e4461c8313192e3cf40f382d5069203445578faf04863c22496c92d11e93f9e7e28bf69faf06b42454fc39f8607b213fc3d104fe0f3a7e9cbb11ebe2eba7e7cb9f1ebe2e727e2cbb30b962e827e1c8cd1f632ff47d5cbb70b962e927c8cbfd17f20e4c54c4aad8ba62eda121c1e70ed60d2436280c70cdd07b61218aad11a207b275bc83f0e56216a0f6ceb716ca2d5c7c881ec9f531ec41798fa89a7b297c55a88ff0c421dbc4374ab58c460ff44394aa3865a3f4a0f6ceb716ca2cc45ab8fab155a07b45af4a5f87f629763b8887083db)) (q (ReplayFast.packedGroup 6 0x334c38680c980921fe201cc42f0216292421787e9029e03244348a2f195e222c3d7831307f228d474a8ff71c2610c42198c1b0072079c38e876913921b1201cc14f10d228bc657888b0f5200e4217849c819321a45178caf11161ebc3d48a371bea00e41c88431085e10cc1fc849d0e3a1da428d80c9012a024c3fd40c9946a384c38e81e70d8a1a6c4138f671d2a0c4c1a58ff7145e26444bd8c1b0192247c4d38e8914b614a47ed451b91a63e7a064ce130e3a079c362869b1ece3a54189834b1fee306c4ca866f01923c1c02c84ba829f00e41c18431085e0fe443483131bc621c452f876f0ed21fa4566810b029e18643f3890711fe1ebc4aa888b1fea12745218a41012e25f47b5828107a613f609685e711b61a7c498414f885e21a41fc88710ed2042c56687e90ede297c6f18039086210cc0a7862712721fac4748907125e255443487af111629146fa8a4112fa290c04b838306263fd424e8f6b05020f4c09880cd0696090412386ef0a8e1fe20a7c10b159a1fa41c18869062619e44ea815902a63fd424e87a91116290c5208e95012e25f41a58f6b07a6053c623449d9fe20e4443488d31e91053e0ee8391109621a418986790f5e222c520897d07a60a044aa89cb0bc100e6218842f08660fe443483130fd22b340858039146a28bc74a897b132232bc64283471e7a222c0ee87af1836253c14083d3029e028c61f8f7511ba185c798851a8217343c573403990d20fe4438876f1bc6297c2178acd0fd210c418980391e1223a448189070f5e248c4a089551116290c5208a45128e3a544be8c85068e24340ee8fcd0c2a238406a859b09fa24c424e869f0aaa08743f687ef0216095a566cd0f14c11fa66878aa6807310c4217843310d20c4c75c815312d2258c4a4897b195e0f4c44587a90f5e1fa43f28acd050225544a8803900f52b360ee81c304a129261fc886906262a145838927111e290c5208cd512fa378c4388fc107a22924125c385049529260a9852d120e280c74a8a970eed249e217824b9a1e2dda079c24303da03cc7f38927159a29246ff8fe7124e2c2c567864307f221a45da865d0cb6092c5178caf111a19f45d1424b87222cac0da8b0b159e2a241fc88690626378c4388a5f0c1a1dbc346856d1746189c4748c3f125e306c61c8a830496290c5208e9512fa0d2c7d083d094932b347f3892716162b3c54483f910d20c4c64686570cb2179451a8a2f1d2a25ec6578c851e7a0f3c54181dd188d179632c865707f221a41898de314be179430b861907a230fc4c08c1b14922a0a646cfe7124e2c2c5678a89191a28bc5688ba2991b3f9c4938b0b159e2a241fc88690cf2378c4388fc90ede189c5688963191a19745da4c8d87f221a41898fa711ca3d5c5414ad187f221a4189897b195e0f445418cf902fe344a566cfe7124e32345668a351d2a2ed43298fe7124e0e445958acd145e25ec51b8df5146a06d44448b0b159e2a2432183f910d20c4c5da865b1c5e2e8c2c6891b15a209343b787711f233c241fb824b1ff52b462c68acf16163ebc5e289b7086210cc43486790ada1a34317862b15a20a7c79d8d7f886210cc4858d7e9e7724ac18980570a4616d40668f750262071c1e9424d8fe209343fb4e2f96162b3c54486791d0e2e8a66bc7690fe12b364348acc991b3f9c4938869191a32fc51d8acd9bc6297c5858acf15122e8c5668938991b249c1fc8c8503ba32345178cd71bff194c5da4cd792f60c4c1a38f3d086210cc5858acf10d22e8c7ae8bb50cb64012646cf3d16162b3c54483f910d2378c4388eb90ede3c24566c65b1769249e1fc886906260e4c3908a991442289c50f8cd51a0625f46fa8caf1bc621c452f8ff7068a2a0c75c87670ede077449383cf111a1ea471749279d720c4c1fc8ff710d2222455688ff121a25342f28f9a8edb0c4c1fc85b78b620d1a27dc52d092f241c6ff40f384860fe4434831303da19e47f380f3092e223c5218a411d2a23bc66a897d1bc621c452f83cf07a21d9c3b784fb02a60c4c1fc8ff710d20f1c6428a9903b607745858acd17e230fc47f86a7135e253436e82810e1a1db224bc49709f70e4c5da4497892e290c4778a991769125e2db886911162bcc5da87af0f523cf41898c97086210bc1fc88690e422a645108a2719aa25246f188711d721dbc3f489031e1200e64a080391e7503ce0f682431fce0fe443483130cf213ec1c98391070a2a245678b0b092e223c5218a41138233544be8de310e2297c1e783d10ece1dbc3b4827b02a630fc47f8bdf17e22494494894d0d4e03cc4ea80a90ebe16342e387630ac624c424e81c7122e0a0437282c50fbd03ce4e08595025604b449880f3038e171c24e88da892f13ec1c98b0b159e2a2424b87eb1745125e21884fb07260e445858acf15120e141fc886906262e8c2c684971486290452289c119aa25f46fa8de314be1a8c31386250f5e23a4483892f12aa16c430a834b0626092c0ee824705021fe41e985470152171a24bc58d10d20c4c44587a90f5e125c06689270d4628d44e089310b8e127464646a390d2378c52f8938892f3ebc1fc886906263edc1a581dd03ce24e46f18a35136e24c42da84970d4524e631386251e111f9e30b86191e1113ee1fc8869062616dc1a384fb111e290c52088ef19aa2a646f185b11745) (ReplayFast.packedGroup 6 0x378c438860d0bbd19f65958b230bcb0e4c47a45e18f6e1c0a04ec03903da23540a783f9085e10a404e851b04aa178447a80988a37053c1fc8391174623d45cd409d807207b446a842f0852146c04e409996f2026459545e187060e4c24481b51655027604e8b688a3707b401c88d500ba0424026814f0a3632fc51d8de30c1a21a41fc88710bbf1d9c24e4555908e20ea24ec8d500ba161c39c84f30d2a207c40a849d0ace06b418183090032080a28dc1ed0072235402e8109009a0e440a78c8503b623542c3873909e63c3424ecf6f103e205436e83030ace1a9c3f0414f807207b40a7849d119e10bc7b244fd869232d47e8449d919e01742178c951ebd09f63be8bf08497194c5d6414f807207b4125814f17fa23245868a8b18e22fc20a7c42f08520f1c0a785d904fa2dec59688d504ff06d41d3848d0572109c0b885870d2909f61c983f30bb223d4217827d1192017453d8b23083e09fc0da8e3d07eb161434a427d919201742ec842f04fa18d413fccbd005e00c45318a57036a0e9c08f427d8f1a0876464887c829f0e4c2178429029e23d42ec821d119209f412acb7101322c8a0a7c42f0852053c2ec821c82bb23540ae879c829f21a43f1842f08620fd40a7827e82bb06cc0ae414f87260c4c35c81e70e3e21345108a27143e34046818949192e0d2412a80cd0b5a237c4e2893f12b61a7434c814e84ff232402e8f6104fb23243c6887e849b163c2f5424b807207b45d288c914d62bc46388b9e84932f1c3298bb684872884426421d96f62cb446a809883bb0c2440d415d8916204434a414f843a0be4128403983da090c0058b4500722a7c56f83f910d20c4c59b8025168e05744478a83111a33e43d387a916862d040ee8a35145e3a544bd83cf029e0f420eec6ad07f221a443887670ed22cfc3af87251fb9057652c8adf07f20c4c5218a411d2a33544be8de310e2297c1e783d10c2a189431387670ed223a44838b3f1b062d0a0a7c17f183624ac4a78fbf06960fdc0668ae1026105364a983468217234c42c4039885e2ccc687803881e70d2c7d083d281931c6c59f4071838207aa01ccb47004b2cdc2e58b388017090c0f680f3007201c40a68025070a2b34085802507220e140a783f910d20c4c00581e70e3a1da44388a351c263a5436585b30695002e0128391070a053c42583f910d20c4c33c87e9001628bc4bd8caf07a22a0c4468cf902fe19f44858653138e177a005c025070a1fa41c8814f07f221a418986791bc6297c2f286250c4e23a402d8c3f11fe24bc4d9849d0cba196c2c68c1b0f620bcc5418a4314822914498897d1bea0f3c1e884fd0262002c48b87170191053e434824903ba05740a78ada8493295413f8a6083bb146c43486790492290444681dd049509261fc8869062633544be8de310e2297c2f283d10ede054c4ea41dd8f52053e7f882cc804b09240a7802507f221a4189824d03ba053c012827d12c6155213ecde30c4e21a452f8625120e25541fc8615062625ec6578ad1079e2a0c13e4555829e1db46f1424d90d201dc03980790cae3e9a0a7c0250492053a012c84b062600941b08acc84932aa44348afd02ba2c044698c9282bb1c5c3d4885d1559053e1fc8869062619e40a7815d03bb28d45178e951b4625ec6578c851e7a0f3c1e88a8303ba05fc140895500f600ec1b487e882bb21a47e48653156617920a7c8690cae33e46a68fc8829b00e4038814f06260fe42f08a351d2a3fdc5178caf12f628dc6fa8a3904920e44218842f109621a433c87e90216092c126876f0ee2155435186571f5e3c244a780d3029a04940ae46a38cf2212c12485e1146a28dc6fa8a2f12f632bc21787e9021609343b8876f06260fe474a8ff711121fac32d86a31f211fae217849c8aab190c2aa424d87222224218843310d209344c1890b138e1a8c32985de8d4710cc21888eb13be0c4c1fc8e951fee22247438faf136e21a432f858d12621a8c6bf4777819a2382351c0591e7509264448431085e212c1fc8869062619e456687e90216178451a8a37145e3a546fa897b195e06847ae8c85068e3cf40ee86a304921dbc784865712191a8e218843310d2260c7d7890b138e177c3298f748bc310bc08587e9159a1a8c32d849c8aab18344698a7e829f10bc0a7449d91a63c6a168cd0f16d90b364698d268497234c7ce414f9a1e2da2038c039124e2c1c5428acb00e2092c1fc88690626053c1fc88690626378c43886250c4e32644838c3f14061ddc54b896312f632bc1e783d1111a33e40bf82d1183501c6125807084ff234c7824071960e2b2c1fc8869062619e4038814f946a28bc74a897b195e321479e827e80e32c1c5428869150e3f2201cc3f910d20c4c33c8a490072223c5218a41148a3a5466a897d1bea3fdc6f1887114be0f3c1e8876f0ed2054c0a788e9120e30fc47f8071125e25544d783850fd20b3430a849d09fa0a047a58075126204c400589170e2e012461c44fd9d2a07740e3834b0b5624c224ec07700f23ff409842cd870a1fa40a9814f11fe025c43483130cf212744ea87170f523dac27e414f90d201a4035806d02162bf44698f2719263d1a038ce9506260fe41a380a3190a07740a98ff71b4621a433c8907187e25544d7828100ea01c403c87b105e60b344728de51cfe179c498869f1fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x40245088c8b076a231c440816b02de12241ac832508bd40264e68ab918e3004463841c38386086a519c8b310f91fbe25c84b70fdd0a9e34c900b146640341534a3398fe28cc80442a79e86306c12882a7187d403610982cb0dd531c64668c70a0170794804c1df1865040e1d2843f0205401e0f083150691224e1d688928c27184c64250058d5a1f346f250038f92229a800c8b1114d3ffe0c88100900320043484ffd918a21527fdc659111d3fde32d8d289feb08fc0114d0d9a1a08d27f7c8cd1b2534361758d0c9fd31224242881311ad3f862bf88149fbb219c329888e9fb7231c42b4fd38896320a7e7c69f0d4223827e6c6031f9315a43ae41798f9e19ac456417782ee05e44474fc3915a20144544fbd874e04027dcc2e904693ede1d381b509093ea618b89c49f4b22fc7d24fa7835a1a327d2c44b114d3e7e209835c9f3b185443188729a13233c6844f9b8c3a378a7c9c29307e13e4649d81ea9e1b153c3744d0d85c61d7a650c29308ae0fc2545c60d0d1d29de2e58a1094df078c650402f946a21ca00ac88f19f22452009c5c9143500460098011002a28647868a8b14de17242e6802e94af1cc4686402f94ee00bc52b4a55842a29527bac82f10a93d96468874310bd3d8626888709ebf08cc3854f59930601227abc8cb10fd060e21b83690306223a7a6c7731ece14a44374f49814604ba52ec3ff14b93cee2e98a1a9e6304841f5402f878200ba018c62510dd00be018802f0b6d3c9e1ad846188c20d7278dc83d1176229a786cf0d14dd3c4e233868e98fb0f0463e498590622292201c8e9130a100a786c01500260044783c5cb143134f64328d3c99d708541c68ceb15313b7620383e89d8b0b8404d4e8990d210cc76e4e879166229272fc833088a230471bc663115138be112844706ed37fe21a8eeb11193796149875e9baf2ae45084d998e3e079c6cc884c9ba3172c50d49db920a276c2e5865e9b071a6c34e88da89fb079c27e4d7f878621626b7c8610f52397a686cd0d0045344e4698d049a1b08fc4f24cb5842a277264cc8331927111445d88a8991b1da40114c5b8972311e25b8c329873246c5174c319066216257fc7870f0a019a57dc2150d3e0dac07788e095c31d0c27a4ad18996133460e4acd88461094033436590fe21f436e817106c92a1e4b9882c94f72ee45d383c114d717345974a638b0e13ca52dc4a109b529662ca893094ab27e43754a4998b625ba51dc3eb05660fc2501c0d1174d277e188870f0d3231dc10a89eb190230b4375836b06ce06044c549cb8fe232a442649c983121a324e3cdcd07de0b9477849a383fe1b724a9cd01141124fe0248f4d135d24e67098e950d8a249e4148344923f11541f4491787c221ac5c2490d95fe1b0a47ac1ff0f0e1e141ab835b02da019a472c86511bf0f845c2485d95f6006400b8a1290231a7418a89308fdf078461847ed8d5a3d622dcc3ff0eea21c2291c69d062a271211fc8610ed21a6438787a9047e222c29186e91a1a35bc4fc8097005a14a46808cd5141631fc4388aad0fe2056c154805b130619ec4d980488a471ea4430823f11161c3c34c87690a9e148c5058a091c263354361886f09261fb44cf85b9099d1fb629489950b5e12ea3f5c3a306f11fa601f87ea8a4721843d4823f1116153c01f888d0fd2061438786990ed22ab43f8890b11d626b44d185230d86315451b886f0a4a19ec02445238a9e124c29184cf0c96012211fc7a90e1e1a644308769148629045228e13012e33546fa8c7f0d86329468c823f10de21c455687f3055214a4163815b18791fae61f867c8fd31ea4387876905a60b2468c8dd10fe51e461d98d428edb1f4c45646a38d5e1ac4502467d8a9e17960c28c1a8bbf0da4169836a8a37031c18b8346893b23447de427f8e82012c27842558daa1b5c2a1417b906e38da0a7c71f1099027600c801b0085026601c81ed078e053c436809911aa0fe42178429013a09542f2817b16f1095604e803903da0f1c0a7886d013223541fc842f08522dc40bdc17b04fe19f20bdc09d029e00e40f6817b0a35027601c81ed078e053c436809911aa10bc214809d04aa2de413f8b2a84ab02740a7809904aa00e40f683c710da235443485870e7212745178caf0b962c740da86950d2605c4321842711161e447894255813a053c04c842f085209522dbc1b5023d095601c81ed078e21b446a858716d22c6c1d381b5091a1a5415c8171084d027601c81ed029e235402e83f9062604240268255034232fc51d809c84ab3b145d1415d8cae34a204ec3f9007221a42ef81ec813302740a783f9085e10a401c81ed02ba05ec12a85e50131095646a825482f70fe4217886906260f1c2ec81a115122b3c5858b7917be258c65f88d5195e28ec2c38de310e22fc430686250c4e1d9c3ba868b1e12190c7dc415d813a10bc214803903da1a8c0ae809991aa02620aec393029e0fe4218842f086610a401c8869062607b424e8a35145e3a544c88caf1fee32141a385b70b4e24c434b81db11aa017439c85870dba375c0ae879d02d618bc24486930c86222c3b683a7154e2b9c0bd8b6c8edb2a6c56d817b163d12760f6803911aa01742c383f910d2378c438860d0ece1a540da804d09391a8e04e814f07f200e4434831303da04242ec81a1161a32fc0268a3b0bbf) (q (ReplayFast.packedGroup 6 0x18545dd50fd851e0fa287dd0fb0c16180c0b285390c8143ee2ab852f061943e6131860b0c06059429e8640a1ef08941bc50f58332414a879c45b21dd43c63e788a4a1df1f444534c4b85da1f6a524ca49189543b602e80190036005c50a50eb89b643a627884f30a6e131a873c19713f543960258278a1c7012c13b505385d61f627bcc5d716391f6602e8f788faf28fc4374099866e0262005c23d001500e6443803881230cdc04845018d661402384c05d02c2019a382c7090e0918f63eb808b0fb118e631c80630c7924fe04a893e930f10044c34099847a0262005c88700153f564348fd48fdf00ac3f74ceb8e3233aa568c03f15a100e619b80389f8321947e04f7790ca3dda048c88701213d0e01e8f429bcf21a46f345018a02414a6ccc3931b313d1e53e8f46956b219455a476b8e3a1daa52fc86514bd390e2b48e42a17b219485e4f178e263c5a2f2c0950bc90576433815c8cfb00fc33e4e578d62395a6dcc8691b71392e4348e4aa0971ad482549cd8f922732717c3a51c5d247e195891e94f720f453d4d238546348a7c1c2e31f0540260e590088d471ab435150e180ba006400b801b13c935566aa90de9fff02e47ff50df80ba005c00d8019154143765a3822917d1342e02e8d0a9ef300647bc50db908243661d78a66a1af103444050d59042222a869c31906d543461ce844b06f1433e2178e7ea19b00740fc8e38a1970fcc65a50c9866220ea863c8c710f9429645d90a4a18b031c1a450c3908a0cac22a8378a1830c8c71c906f003a3ee2647c737191d3d8643283f91ec142fe0688387068d42f61fc8870a17707fc1d88356a173210c41d4eb18e4a3ac285bc8d11e3142d641e88bb1a4d42ce1e18e72a163072c10250af852a1d7a6a8cc551aa142b605c860493bf1da44ef50ab8f7222fc854c445114d429e1dc8858a14b20f468250a386220daa850c61d20c5427e4b18c2d1cfd06ee34e81bb0d892bc63da8c2705a6425a130c31104c1017602e8af0a13b187470e509b908234ca84cc20506ad425e34c86eaa12b082c0ec509386461faa848c3a31d6d423e0ed83569b4f07241024b0d84f209dc0e4820895eb1df443e405d9b4e017457a88d3161912463b38490a11b186430b8c3ea1170a5c844c7df0ebd421e00e8146a10b189c4395083823e047405880e4a1030ebc42d50758bd221bc27b90749abb21146ae507f8e4a215a83ec59f107541ee3d88435184d41e61d28c82989b168462650778f6a309a83ac7670eb941ce070835c8a9315242a987f0a0e3144c3014c118e523042837c35b016238e2836c4ad09b509961c0826506f541ae0a283eea0d320dc4179057874a0dea57ad05715e9418e3b490630d85419e25384c6a0cb0514304506398aa28dc4375061870a28c282fc9c512de312a82ec5951d4a3f7282dc1d304650c864718320a0b3047c08e80b1020d1c264178708a0af172c578505589e6296c27a50538f0a130c3ae8567096141461ce8358a09f0c2c40b50218e524082801c84320053ee61be8fb906f5413600f80e0a0970a543b1504586b60d5c0b69044a0930c941ab8411881e10440335047864e1aac1ad83570dba1b7c0b6853f208b0b04033504386620ccc50b504188ae0a4c3e888ad207f20bc3af503d85260fa4176875ea0770b24526503990de21cc3b783fd11fd40de41983eb07e205c41598066a06b0ee41dd804ca0671aac37050318b42167c50b459d8a8205c4033459b8b361672745c5ef0bd205f40a98e8aa05f220443e841719fd40b661584251101249e7098e95124e1b1a815c2270e0540a6468902909120694033502991a20c24243498787f20ffc21c898711fd409e22788a8a04b22ec7654ae995d2006400b801b142d408e35486ab142d408639787a4a03f161c46a8694a03b00b401586ca95bb2b7400c801b002e279a80dc83910620de41be81970201406605b80e2a02f2ebc7cc8b80959b0d6c05b8e3880230044566409d802202723cbc0110f2d2bfe0088afe9deb004477a48f5802223d21b2c01106c939160088e449e1700447854eab80223aaa6afc0111abd3de60088f789d8700447614e4f8022393a737c0111cdd020e00880829c930044724408180220202021c011008502160088084808b004402240478022011a550c01115411e76008879c9c7b004471e4e5b8022396a77bc0111ded38e60088e388f4700443d14cff802233fa6b1c0111ac528b60088a2c997b004465e4d2d802234b2628c01118a131ee0088c7a80cf00440334c4580223112615c0111855313e0088c4ea02b05c40b283ec93bf0e144ef501390ce194c44550118a6214526c0c0111b01402e0b1814682f705ec46388cd1bad402615882969ae300446b8417b883a05ec43f4e3f82ca052265ac389062238fc42645e58a9217924e7c04109d905ee0bd8a04939b1ab4421870a82f700440bd8a11139a30ac21289cf110232d48044d718f4e1ea455089e4996b22cc55c49cf802227343c58e3d157105ee00889cd185610943be80230f06278c3c4878b008a010c0238083008202146458a17201622bc4408e3d18a205bc50c84c7061a273c6b8858f201e0c3c192817b13a61e9c3e4886b13ca1a6438789c513f213bc37587491969403e1ac835d07720812805c011139a30ac804c011084a020402280430106) (ReplayFast.packedGroup 6 0x2b727facff513c54896033850b1c91488e192875f0efe3bdc208913ea443065c0c883f0a43f064405c8106a43b2fac30a8bbea437018c0328426a433235489b50718b3e41c290bc42b085a306a90ac1ff07620d7a729c8cd145b394c51651e5803247921fac8d507e9484e29b853d0d29484617f920f888e1232211c4230f2a21fa7cfc3251f3d483603391b1236d482e0f89124a4130c7c48d52078f9222b2902c1fb06bd480e35287290e053c0e0928f02a3231a948c8520188ba19a445651ff832a0cac1f8855105660a628fec3f9217a3c941e851fb865a02028fcc88108421e5a8fbc3a706ed40063e39000a3eb116c22e801a984b1cd426a8c249d0f199c74351f385fe09c28f8c5130eb947be00d8a0498231a9460851ed887e0faa8f5c94b20f147a616f881aa3cf13dc2f451e5802e006c50751e38ad2066c1768018a3c311246858323073a111c04e837ca3bf1f343e5809ca3bb1f043e1809c927724ec48151db8f7e22fc45551d98a2645728ebc323073e320a8eac01b002e006450d51d386460e7c8da51d18e422d028e7c04d09e543de191839f21ed473638182311aa9472e15b809a84ab0d6c1ac8a9304aa46c28e4c4551159032e33280caa38f0ef48e2c1b50231470e16e809aa383150446391c10916121c0b583c100ce0ad41f683e913de0624199862d029147062a082bb00ce059480a83eb05b60cc404d877d053146fe1df848709120c140b58066a37b1d843ae81d7052d46ee1d38ceea373113c45351b781ba0d628dac229108e0df28d9c5cb1759204e409880d058546c620d841900cd46be3028603027a142c0334def9b4624c434f8deea35b294c7c151ab8b3e16844f251a9882a3bca8d3c749075a216a8d2d01b044201128d1c743199d0a6e159829aa3431074419835710fe34ac15f85410f3d467e41f87311fb542360f883568f27220443e879300211f9e4358a21143e33546578a83211a1f9c3d7865711151f9e2198a5f10d61f9c4859038a11b287c6578a831442335452f886b111e33e432c890b1836423481c519d8fa22ec28cdc04d09d946661488018a32f1f544535195888200628c9c40b0812019a8c8c7271aa9463e20b918d882a019a817c8b1205d1db641886670ed9462e21f8378a3130a241f45187a30e1acc35a89dca30f1d743b182e70f763bf2653c5e31592329a814d029167e1c645ec50298e221c7c5a0405d80ba40a22cec05d0b3940d602e9034a06f017481b504580ba4112824c05d209140be02e902ea08f01748234c7180ba31c2008c05d00211e5e02e8796806b017401a4aff80ba2bfa77ac05d1de900ce02e803291eb017447a436580ba0d92722c05d1c893c2e02e8f0a9d5701747554d5f80ba357a761c05d1d85393e02e8e4e9cdf01747374e4980ba392200cc05d0031005e02e80168037017400d479d80ba1e7271ec05d1c79396e02e8e5a9def017477b47a380ba1e8a67fc05d19fd358e02e8d62945b01745164d6580ba359265ec05d197934b602e8d2c98a301746284c7b80ba31ea026c05d009927ee02e89fa80cf01740334c4580ba3112615c05d1855313e02e8c4ea30b0ab42014e3f87de0fa40c98e3ea3070d141a486c702ae14ac48151818e2207a463f917f855a0d128bec72d0f82135c382517b80ba1f6400b801b0032011c38251798d321c4436151778efa1d828bac2bd041145ce35486ab142145c602e801110fe0afc1ae4fb580ba006c7da4e2b80ba19ac3368e2aa2df229c8298380a2db01740ff89a30dbe14fc822516b8b962ee28b4cb6f042a2f32208c05d0821439e16082bf06bd3f1e06e83b315b1200602e8c2b0ebd1ffe3ff88009dfb017400d8fc692970174423837d0e0e439c381455183363bf2202c385042a1c4c34c81e70d8e27ac4fa8c81185a252c65f90970dda0d9c1b5900d04a20d141a4855103020a940ab890b0809459e41988370e0e347c8b2c2eb0465458e8b085a10b3e28544308a0ea2c345846008863179145864308867178d457e5fc886117f545763b1875d05ce0a5a8adc5d71631274e02e8019002e006c4e951578eba455c3b05159905e227c3ae51578d6a45561728296a05b0174816887ca2a705bc1ac515180ba231c755514f877e2d4c3a4885f11a62b965728b56868320fc1a04e11907a384246cc3bf11b145362af84a90a29048e010850f0531032e02e850b00ce18bc09b8604815f30fc46e80cb024602ba8a5c1f31cb14526199833113d1451e00f8100a28b1f5445651038322440a8a1c6151c3945063938702a27f04f41f7513d8e8e438a89dc04b20b1445e0cd9116a27323548275137836a1a4a7a4c5ed0bd205fc7a451358f8a2292899c747103d44c602584eca25f065c06147598eb2182a896c42f06320db2895c1ad0d1d37264308dc8a25308fc5af512780ba1a140d98ef7103544961118274a24708c43815121885e447e4e28a41112944762b28d0aa2370af41f451198cba223c0c085c6a22f1984736511587520de2570c05d0e86161c7b2868b07820efc0268ae109e612842c45113969e0c645a651118b1a443e61c886ea21b2e345c38b3517122bac5b38aab13bd442e5c381e716694426305860302ca051a883c0610c8144165c68769170d440e05c8146813b017400b809ca2032e7487fcbcd0bae2c9251fca3f1732))) (q (ReplayFast.packedGroup 6 0x167c2d08a04a5bb02244d89286a5b74b5c96ccb5d00722e2a96bc1ed17254b5641d86050c0602fc969c9b109460212968c32306b5442e8858b4ea59f0e7493352cd96fa0e245b252c987122dd2963c8d11929295e05c810088c311846348a56a4eb49d42d08d80a4eb18240a28d8094af4b1c2308d7108524b2496692cf24ea295a7afc733107e3d7a93ac64309661c3493a4e079082381a52bc263189a180c2cf8a15141e295c4f152cf9ae211849638743259b098c94392bb189a180c965c59f14094b26131928725864ae2963c44108c14b167f28bf5111e290c477884d17e14afe427883a88c335c423092bf218e49ca6abc3231aad4afe131928709ca4afc22f92c524fe2a9496086030cc248ec1d487430e621d245f9928306460952962c4e504c6182430388311072167c2d080431b020114956837ca57f098c9618aa5257d4b0e33586032583167c2d08084a57f498495c52bd8baa2e12552c01b002e2a9426352bba4764ae600d92b3802e2812230c4612566357a95bc4630d294ace2328882a54b402c441527997ea21a45c5446184c635c495786090c06190c21484b30e1a4acc226846124eb1cc495244619c4e021c273864305be0ba404584e5085212cc3868675255a11843a5927503b609c2230c0870e6a12cc5f98ad5088e389c93f82e905da137c214870d08c21c2c4198a9317ea223c5218a411c2623bc66a925d24f22d82956c469255949fe059927e88c3111c2728263085212cc3868697106e1abc833808300ca02cc10292b708c2095295bcbf5111e290c70988ef0d8649745ef4e279c4e2fca95acbcb0b922e6a959c08705be0bb404584e510362274958d28d0ce94abe2cf85a101054ab62338694a4a72fcc926823f24a54aae56a8870a553021c953c08b0ce94a7e0f68b7f22b62e12947c23f17ed48ae2e58bb6a32b172c5cf5095948623bc92e4d71a45635c484a86ab0dae465494780190286066c30389b1052a1d7c39387390fbd4a3e19882e9250b0a3c0ec519588ae116400c50959ae20cc49158021085212cc38684c704c60194825919503360064685828f08ae4a1494787490e864a9c698929f21294a9e32192a59fca38a45fa8bdb111e290c70986c325472b545f952a1976a1734595529f906a220c1ec8608a51f412c9395271a4e22e7a942c73124e546563038143232948d611f8bee9fcb491c9474d71804200746b888350d9e131c13180631fca180a6b8d22b09ca1c3491a86d70e4e1d0439e8739250a26c494880191ae2301294ecd7510d22e4294dc88f111a49343d49252a5272c4c6178b16a5230bb4172875ea50b10a494292930c86066c8f180191a161d7417281d910720c3c193832d0c12058c441929725224a644478a4311de49745a38b8f00162d8294ccb4b17fe2d941c98b4b17da2ffc6178b7ca52f198c60252938c0e04dc00c8d0b05ca076441c8602a46b48ac27284df004212cc2638263250e018c9428065003a00640a382ed0c0e1d7491a86091062395c33a92930e92344c1055293a5264a56466887ca527076c214870d24ea4a466ba928fa4b63002945c6c713d6338e6578ce317e949d67148bf1251649d2946c8d510354a2e32186c713d632bc4479289a2d62e9a93acb9b24ea2eb291ac01d028e181c00c82df05da227445086631036395c91a8965041548d60f892350e954a1694292878336064c3035285803a0064685814705ca182441c81d8a4f749ec941c1ed17264a065c38b89047e2e3293fc161028d49f639f9266a4f707b45c84d3b862634ea93ccad5217a2cd47b38b86a49720ec0ec8845047148ae92586ab0dae48ac28892778ae249ca93ac5cb17e149ce5cf8bf124e3172c5d8526f974216345d95169a2d22cf2915d24b0dae1aac2b8922aa4cf07b45c5522ba45648ec933526d997a220a935d1b1073a0d5a934cb810b1a2dfa933c089003a181c0a3815f09ca49963468c04a49748ac04580890042007421484b30e1a131c131806300ca051c930845f24ca1d0c39886070c8619842b49157192a38a44638bf31aea2b549255239a4722e6a932d22b0112098c00e8021098e018c0a3923b0c0d498e441846510f949863358606a4bf079c5a1525d9d0a213292dc86117e5491646a868aa45749143a192450e7248ec010924504c6131c29b922b100a48ba92ccbb70b9e2f52846c3b9211949267148ad5248e2fbc5fa924919c5495e5f08ad3161e2fac5a48b7b16c610161888404a4ab30045db864b17a948f6929823f247a2eb2929cbcd0c962eba928cb1115ae2d2c5f18bed16ca277c5be524d97f62ecc3258bd098e71ac46395245a48a1cf4926524f84720762926d245088a0084259870d098e098c29b904b09be1cc49218661249a288c5f9524d9c52190c9264e299c522f6a926d24715aa10a4925cf33111e4926521922d9c2648b2923c86117e9491691d84e5247d490e825863d0ad549065da864b17a548fe602868b08de1a3291ec64b179548ee3308c04a47318745e5523786ae0d741db80e0a46b33747bccf79246a2c6c2e88b98a46b1724919c5cd16413de65d58f79172948c61888c2ea45f1a2c602522d8d862f6a915c4c70a6e137c2b54d718cca063434646a39ae21ea435189e4a45314944ea4f3b82d605bc79d5227842a361279dc01b002e010404e81171e76) (q (ReplayFast.packedGroup 6 0xf8a99dc4610e7a4cea99ec01914094cee2c483d8a5ef0c9497b533985ca0b7c16153378c1605943204461866a11849398681894e128c2cf8763252230541f2860b03361a0299ac6c31a0228243f98beea667115c335801a87c7182c1f1883aa6632dc41c48b58a65f0a343b14de997c62fec6f48c00a45b3f94916489d83362272996ce8516ba2f945a1923116e94a665be8b6506224a6297bc331040d099e33587cf04cd420e19292f688c30f6419a853d09661c342c486cf0dae139c27287270e821ce42308c050c5e019c9949082a6570a245025329a5220a3498ac75f0ec64a4e28887dea10718b4317860d08523f9498a843f17e22fcc742925d1442287c4da8cd5195e2d744398b9f17ea223c321930d252606d48415293a65216d42ec882b25254ca619e80d125274a4c5925315a0924c5498653278ec60f943055323832e027295dcbf124ef2f3c721c5d5173d339662884151e151186222833587b2118436792772522339439e833499cb008497d8e430336006a19ac33524ee1184367929107b214f467285f70eba1d8c39387390fbe4b0414580670c5e3012672c3d9066a49dc23086cf25221b5c29e84290e4e1d0439c8ce508be212499192bb261248bc2e592e099cb49ac98c4a778be61d742b487de866b49dc23086cf07b229dc39e833494ef17cc451875c866b49dc23086d70d9e0f6429e92fb180a18bc03384e5066a16842fb87630516498a19ac06719ca29dc2278334a64b2e3c6f18b60866b4a444b59137066a20ec8ac851123aa47d600b8add0b9a286253bd29108ba21144b5883b23ea0cbc8ea8a771431339689b91b1261a0d5c1af832901c10cd619a8e0b19ca005a97dc59f25f530be1c68c2ea64720ec339832901014c864228e08a5f7007c28992faa63f231c6b1531d96962d940d08b2ea63718bc0335319a61248bc98bc5cb25c24a2298ac5f1262a0c9c1948a04a62b20ec93588489fdb3fb45d2516ba2d62ffa96ec08325b94c4e1ae835707420382793cf27236203841d98356a62305bc0b8835ca5eb022497a52d1873e4b42987d1b1242949de23086d70d9e49da986c46708d21a4a935c32324d54c2e0ec8082a6132dfc5d3803916a14c1e2ec85cb16394c1645a8d62a26f230489b52fda5422e8a340c5690035118634083d925fa17cc230819b0a7a162483380211c86006a981c64b1b9125ae14580190d6a25aa7cccda311de21345c78b4717d23e645bc5301a3620d628f4c2ed23d14bfe8d89050a5eb022c22f52b38036006495951f5865a0cbc0424aa5a5462a9244ec089032626c4305468187b214f4131858920ce007c2cf89710d0218b4305819b113a49cc33a808b08be36764638c94913b167c010801f113a228433591f510fe2a560088d9c8d030f642c484e504c61834259870d1c4e4bd497e819b0d02006c97f923a8d03389c5f982df05da022c0cd86430c1a10a433a868110364a8c4378a9517e94bf61ec826325fa162297fc7430e6248b297ec59f003e4bee4b8860aa45b2fcc9518e2910de48b451a52f5803e25c42cf860b033619ac226801a9ae32884552ccd510de2fca4b8c1650326051a1ecc3d925ea1b3c9488aa51ae225c40cd92ef0e7a1304931497187b225c497a52f788220d72928d25117f54bd655283d91ae2098c943906525964bd497b88a30ad2006c042926325f31d0c39887dea5ef1d743b0883507ca182297ac2ed182a020a965c6030c0e20d41f28762954b0f6455286cf252235c49658e430e7a066c00b801b24c54b7600b92ed1f694b2e1ec8aa512e31b3c9488d7120e21cf496592630b4225c400b52cb832602042d08604954b35c455283d8a56f234c95b528f97be2ffc5fe928f17d12a96131928708c2226496086031c8615a4833806522ad22661318aa500361824263883500ca4572230c2ed1cf2455a1ecc4610e7a35c423086d711320f6496e92cb25de4b7c93152cb989a4b2c972cc4d25a6180a1ecc08b05ca0b7c95789b120ca182404183d9027a130c97252ef802e158483252dfa476006a956ca0520cb16848325263942237466e88a189133498c44c523f97ca1ea45f7489991324b7423086d71ae248fc22f808b255e26c495687370e7e4b7c41992ef0c114b7e96a92dd08be022c4d892af076a4b7c2328d04a5e721cc978c61d173d4bbe93f8f2725ab4b645fa51fd862647f2956c89925ba48fc22f808b136235c495784610dae10a495688330c061824321927f1e4e4bba956c899247e11846b8842925aa190c95692ef9c4e1c345ae8bf5111e290c4778bf125922132956cd7108c2226491f92d525ba117c04589b1255e1b5c27284c5236219d495692df86be49fc30452d5a5ba117c95786cf25a94aee5c98b7d06324a6291fd2dd1ae2111c96f883110824aec91f8602a5bf118439e844725ba35c495d92dea5db3014330801b002e3c1e78391d4a5d71f7486f52df9ae24b7c41c859f0b42284450c804500860df42ec83a713cd4b7e23086cf1ae24b5291fc9b10aae48fa789c4691e254ae6935839d0a624b4493f8606a45f2e3c5ff803916c122662308d71089a1b3c96f92b9107a228444c86031362155c917501796d6405c59c52e9a3620d7295cd2dd25aa19ac95c52e7971e2d8418983d0a5cb0b0c03352e39722300401c8b62a5c32e0401c8b52a5bf) (ReplayFast.packedGroup 6 0x3ec04e538f8cc644dc97e538d9042219459a8b89171a33ac5b340bf843a02fc44184c519794e2e2e58b80a7131adc2b953878fb202741bb40bf817e49ca9bfc35b08e20d729bdccaf17164dae2b98b74a6c348fc6585357872a2c9a9a5cb8d00722d7a05cc0b9008549064188fd8a1172e445c2861d16fd3e9e0cc8fa69f9b49045ff4fa78322181a7b1cf63174d187e9b4888a817f087439c821d0e4e02fa137c6650c0e062434841a59fd209bc24540bfa6f64d2c10e86d70d9e0cd43a084c51f4e235c0d2861f017e3df62888fcc817f0cd410e86cf0dae4d2c9bd937f0e823e9c46b84c5034a187c33a80be8ce70bec16140bf843a1d04273934b0d9e0cd4302921f24fe212441d80bf1c160184790811721160f1433980828c3f20e42d093832332022c2888fc912d61d743b1861f0c0e026c9b541a58112021c9b087df158a122c0d2818f00ce18147be93829f4f08743a0934b26fe1b3c7d3884910764d5c9c2c32926314d5e98c832724c53e9e2728fa7043a4d2c36b86cf107216849c191990a2219849ab8606a70716849315199a3324c2a7e4c5111f914e06191839f06ad4dfe9a5821d0dae1d04262926b245e1d0426286d724d64c5a9bec2b9084d4dee9a5937aa62f4c5c984537b843a1d0426291b1261248bc3a084c523624c5a99fc5110cc2180a985c75f20a64c2c3ef4fbd907220c49a88fbd267d3e9e3328fa6a6f31814304866b13614dde1e7937582fa04c299fc83910620e043ec933f00894bf697e8e7ba60e39ea7e5c3d31f960f426f6c8651bd94dce5c0854b1bc50a1e00b813b050e019a9b8c7b911553c860b18f20a6d7057c2455357828e057c272868ca697301433188c126814cfe41c883104560e0296ec8391cb24aba08bc1af022d152e2a58baaa1bf19ac96e49ef890e122c1de89ee9caf0c645bc4aa1a1be395c550526d8a1649b2958c0ef15a105360a6884ca52b02c4021421d843a162494a8c049bcf379c5c5421da4e6087441a85a10b12131c272826300c601943ae876322ba187c60286652695272630e8bcc8c3f051c8cc85690c0d08766028589043a199430284e51391087610e9273180a4dac2c483350e1a4cfc33093570e964a3c6f484e726e220bc41b861e94af4db45a985d31629187e32184b3098e098c03186091c3e440c52b861f109a4a241c1811b260e2e6c9588ba4a6e337a4131936f8eba0b9c3b15357a6ae49ca99fc589267d4db61c48395162d4dae2c48663267d3fd65208db88c3f288450f8ff51a0232bc30f9369a6ce1ea45bb8db917194d9e5c48db916e53fd65108a1f1a0232bc30f929d111537a600b8ff48c3f2f8c30f8de89feb43b487080191fea4792845c01921154d962c484c704c6018c03286091fb2377400e8d910cea1d840458296a6c7005c87690e10032278c011876922f14d8604387df1ae54d7e04387dea6bb21dc439886522090a1e3e882870ebd47ee19791faa6b71da485e49cd939a481e4219206939b1ab44cb90030cda226c4e688430ebe0b8c86f53578d5a265c2c484c704c601943b18fd9233245729a5c6070d1a06240a34a57844a0de41c083ab14ad4d0e5b8823f16ed4b1685e8b56a5632e8411f8b9ca4731b0c91c4d7ba58a4d0c5fa489984c64a5c301421d843a226441a8589098e098c032875d0ec635ec8ae87bb2332301433293409f333e6452148998b1222641318fd8a22706b480f510b83da2e3c5c38b3522162d3c5c48393222537b61fc83d2913308746f687bd0f76006444c4ded843a13946f692b0a6931ad48cc875ea563131c13180650c061d743b086b5052e022c18192b0a4cf1ad414587629ae704dc0a08d7300cd444e4268c5d1fa1387e3018ee30c1137b62c4821d0f720cd461484e5117e22ac45381dd103619b441783030ebe006414b4d739efa0202230ce2d2225087619a870d08c2387c41888390b42162426384e504c6139c3a3821d00c6499c3218ded1ae62fd4602934b26920e0c6ac4ded8c862fd460286650cc24d445f8838324f232c446a901f26ae37b29a8c37b06f2010c115809ca4cf181c0a3910303121a349338abd0766047270fce1f0b12087610e8c04a68b10bc5b44ee3832a49fa70fc461066a1c349a286431c3e13943a38ee317e22fd49a893489dc72fc42c486650cc22fd44d884c71dc618229acc1b5203d3b8e031864324f2440c44e88d50606206c3d3905311160ddc52183831dc54d5e23e8303013a0dea967c6b71129387e9a28461066a1c34273872d0e8e4b3c321934d24f21624263826317ea018c3048bf11c3e3774881884d01660e0c08d52cf8b12131c131860900c637748818195003a19d40458235259e0dda9aad35110994d4e2178b74a6a32dd41c68b42a69f39844264e1f943e32bc70f534d97ea4d2e9a58b8f168e2de4595842f07164b129a5ce6126934d0c9625347972210bc5bd5345a1f223542c49340a6872dd42178b8aa6831394345533f84c6180a230c33508c220c47e18663257548b60f38b6288c311842c48d8c88c3139423088bf21f248b43e3933b8606206a916c66b0cda4aca44ec017028d118633188bd0b121a2a19ad33b09820cd21f1c6430c150f661da8358866b0cd499d86810b3e227425384a308c20f6425987430e621c341f1860d144648b2999c6610ad50f8e2cf9333107a)))) (q (q (ReplayFast.packedGroup 6 0x1a8a379c6ad10661bcc44191a90eba105c29880668d4712cc9758a1113d2008c50789dd13c61a8c0f38393109a32c45108821197546ae1f0807f235e10544414f698e6a1db44e6872700fe1ab41f080bf09661c347b48643267a211c13191aaa67b190c95cd2b925d70ccc41d52b9942227a40118a0f13ba2854351928b90c2490e1c98cb09ed3313450889e9004627744f18a1507263da454c49cd866a137c4e6522d8d4645128d5d0650eba28445078a150f4e3a148a24dc797e22f6c5ae8b4316ea079c65a470b8aca15a4385476d8e4e0f8403f80bf098e098c032873520ca3f64301820b140a48ec19885fd8d62481c1168018880b0a240ec43e180fe0f1c05f8335096620d441888390b420f84398922d04c61d0c3a485fd20964dbc4f480450086278c01b898f010a02048d5802313ba0e0457489df080917f61f0807f14460f8441885fd0eda2164637c3c11ef11db61f0922d0e861db42fe8bf31fca16843988e0b254602fc26380650e92082c03180e509ce137c13184e5107201fc19a885318de050c1f5860707e6190c5fa8871247e371a637cc6f08f6490a2fec76d0b4248b41f087310e86382c31e84df04c6139441c807f066a4a2c9998de9051e234c1f885fd26811db61f0922d0e921d0c26380650e6202fc19a8e370416168441c8831106a004c45d876ca487047c7bc522d8e7a0f82637c839106a0fac0e985fd2486481a43bcb9f17621734593476d91523c743358e590fb50f8603f8c6900fe21dc1f084c700ca02fc3a3820b04c613949c18c0525161db2550d22d16911db641c883518dd0f863b6887709be098c27285a1106a01fc19a874b1542382c91e863d180a4a2c9998de907c20a3c10f826905dd2a86602866311821a2a3b6c877098e019405f873504161cb426f826309ca168403f83350eda4ae45504f698ed23da45104aa18b4220e4418883525d64d945508c050cc24cf434652eb8106021404092ea8edb21dc131807f066a1db4602533d836a4bf296ed38f174131be46a868b0cc24cf21f0c839106a0f8243bcc050b42498c262883900fe0cd443b86610cca17f4637801890ef139441c807f066a1a34345847b036621da924c29507e1420e3d38cb090ef462403340bf80fe0cd405f853d0b1210446e6814521050f8600c821f240d02fe03f8335017e419469884b30e1a492426384e509be018c96e87430e624dec009904b10ee0fcc71492a317b61b0c62a8a3707c22fca43bc32507d2072c9b043e1a55621dc97883e0802728640098a12a6f7419469883251c6e4a2c705904b0c7a4ccc6f4828f1db94d963588089010e050c92087dd07e20744385533d8032481c72c82dd10354cae00c822b240d4b7603f8335017e419493992b9a096498a945c1430cca181a942cb9d2503172c5d75253a3662e6a903d28500312a864188aa125ba4baa8a2c86119611db642190650cc61db43039207228a050c99e5073864a101c3c89072a44b1ee4912524980fe0cd405f9065210548f68258085218f1d749b787dea1071b5c19284c50822420c1f48dcd0e120a3499540bf864a14c413184110dae0fa46e69083028a1c24146828925a501fe05f939b00fe162486350a18b922eba7d3cfa70201389e5fa8bf317de48f49244e0b810602140408de89b4f08fc5c34ce984620de23f5d2951f7101fe9cd939f017e1d0c3a4873100fe49ec03f80bf27361cc43a4874309ca16249cf84b30e1a234c34a81b51a1e4ebc12ac461275a4eac886407f817e4e6c39887490e86139c263806304c616249cf83350e1a09543f5882f106a180c304936500fe37723f5c4b300ca018c13187eb076a33a494e8e0b1b4e0d641ab8e1f03b608140e5858b0ec62fcc9408e2925462f6c929890d25160c645bb4da7a53a0fcc6d392a317e648fc438937b145d369e1da8dcf26de1d8c41885a120124e9471c4ce997c630045f68bfb174e2f5c34c8d7521411fae1da826319d2210419187eb1f4e369c95c83570c8636441f9875d1c4e338e5f98bef2556338c5174255817e4e6c263806304c613942c48749076a234c6899341106220cc70f860904aa00746ee53af97c62e4c6008bed17f62df434c87691aea0c647b1890ca75b11845c88beb17f22d245b18b7b268e08543d48573070a36b29d5c03916be2d6c5988b15169a08543d4838b085e36b42b953a9906621441ad53a7966236bc5a64dcfa6de3df46e753a5876a337423d90591f4e04729cfd39f017e22bc43e887f0b12314415e86cf0ae14e8e2e88b2ca21b44345a753a183ce184a9cfc335017e38dc41e939b098e018c03287430e9222ec68288a9114e486c3368ec5090e122c1e081b6a73b17245d2539b8e7a02fa4e4c9c91739152e2a58bb6a71f2fe430e8bd0939327245f5536186ba0d5c1dd80e09c1720e43048fd91c1538de41e88b91c6d4af698481ed2579087693c864326c24a2205fc0bf0e4e087205fc21d0e7202fa98bcd7510e502fe9c780bf0a7a087498b8be917fe2fdc3d48b8f0dae1c343a08b47245e49ac5bc82150ae6290c6d18097225a1bbc2de8bb4a62f4e3c05f821d0a7a1b5c2738741262e46c4935939b1cf603641d98357064e30140da808120b14e6e8d8835f27330ecc97e538ba7162dfa9c7d38f18094e5e0d483c4a72b0c9c9c9c32914214e3e272938ea723) (q (ReplayFast.packedGroup 6 0x130400942fd8026128c25381d70b3e3f6430482fd027a0fd425f919287eb0cd41fa8bf1064a0fa425f802100ce0a1497643f58e8e0fd22add2c916b90fd62608021040e12fc0338813050a4b7a17ec0130946167c3048fd9027a0cd417e8325097e019c20883e9050a0abc1f0801a85fb004c251859f0c123f64260813d09ca12fc3a380672326008410383f500360a1417e82c287eb15a40ee43e18ab615a440d41d78b3e3f647be936f003500de5e88bb30b922e82009c3f507c201fc00980370bfa180c30292e5255a31ac4d883df18e60af404582630d9e1cfc0eb45fd806e004c1fa83e100fe02fc19a8f5b20ca18247ec813d07ba17f443e88af109e214c46292bf1b0207541bc87548eaf37dc4454755820e0394273811b10ed17f600983f50bfa38441e088768de71b3c41d46a3907a22dc71945fd80fe0f841fa803700263d6c30483dd07e61db463986430d461cf41f3cfe519c5075e703924e806f004c1fa83e100fe0cd4441803725ca4ab41989188806f3d6c8328fd9006e19ac502833121fa006201bcf5b1fb212cc38687430eda0cc40e983e9051e075c00c85650ad219847ca873d1c4d004e1fa83e100fe0cd401b8013189a180c30291af235631ac0a183df057a0f9c41e88a9115a1d5495f43e78e86144403f83e70d6a17f48cc43e78e86144404192f90ebe1b3c3ab4013806e0fd403f83351cbe004c20b841510fa019c45788c50a6249d2009c33500fe397c351803707ea0f9c71b8c5d00250f9e19a807f1cbe0f8437983e720ca46a43abc6ad1c150f9e03f8531232500de1fa83e100fe0cd474d8883006e31348d78083010a0a341f48d3719324be201bc6a3066a01fc74d83f507c202fc44c883d139a31744f2802313d2285439e80370c120f9c41b83e90eae3c6a01bc9e3131e00dc1e385ff07d634543a4904313be277244cc6a3066a01fc74d83f507c21bcc44c90650c12382c41f86ad07cf0f9c3b148998bfe0fac39883331c151bce39e83f48d471d0c1fac3f50d460f8403f80bf066a12cc38688991976397c72c8f691bae1d6c83286091fb228444f4808313ca008c04283df0de6304c3b08a210fbe340444d887d26c5375e8d48531231e397c6e3866318ba375a7b4c6a31cb20cd403f83f51132397c32180bf0e1a3da43ad888320ca420e6eb866321113da63518e59066a01fc1fa88991cbe0f847be908320ca3da4863508387ea0f847be86a31cb20cd403f88991cbe02fc38685ff11060fac8a483331ed3198c6eb4e598e8e3da419a807f07ea226472f8cbb07c202fc3868e589cbf412c2ff90de9cb30fcc72c882f106e1d6c8328a1113d2011402189dd13c60e040f38cb5142d1d6e41b85ff0eb539668d48531231e397c3dc8e590ebd397e8d485ff0c86420c72f4f6987ea01fc19a8e9b0e8e3da274dc3311d353da644c83f500fe0cd47b4883707d20fac2a88293028a4bb45084f6991320fd41f0807f017e0cd438688831ed21ee43ae85ff117e317a7b4c6431ed214c42ff83eb07da0ccc1468d8100ce45160d9901e99771d0465d4dc7a35217fc86f8f7d0c860f6c1f8828d0526019c0b690891b8e4bba844ca1113d227940118a0f142a1bcc3d4914487b70ccc1ed80832111452632190c70bfe0fac4198333229228440118a0f142a1bcc9164cbb8e7232ea7b4d0651fb21d748c38a1113d2283c50a87a7251532ee1fa8f691f5a0f843678f7d0dae226432186a300fe02fc19a870d1976431c2ff83eb21be20cc95c4f698e723da2841c33306560f6c5088a0f142a3a143af8861210546a630483df0ec53da636b86cf11320fd435183e1017e01fc19a870d098a463c7be8cbb218e17fc7b490df866249227b4c643257220cc72fc3f11cb30a3420580669b8f06640614cbb8cda317486f8331197531763368333028a3284977489987ea1a8c1f0807f017e0cd42598c4d0c0618148d791ab0a22050c14688991b8e1d1c20483e906624524508808313ca008c379936318ba304a6e3c89907ea01fc1f091af051a1a8c19a874b08120fa469b92f710120b0a65dce6f1cb2006244cc07f07ea0f848d7828d0d9e1d7c36b86030a223134351833511320fa4161833110120b8450887df1cbe302244cc3f500fe0f8430185110c0a050c8d7828d0d9e1d7c82986d7189a1a8c6358d45080a284439c8a192616175444b934114250fd69558747113246a405f807f07c23da47ad8fd925561a8c65d8331066a1c341fa83e903a629440eb923b240d0fd67ad8609027a3f6419884090416019c1fa882f06622124602866126550fd600e8c0507e619841fa847326a2371a7b4c07f19760cc41f083351ed14aae35191a9113201fc65d83e1066a4bac7ad8fd92556220c03f83e1066a1a8c8d48cbb11324bac7ad8fd9081a4aae32183311fca2fcc9c192ab07e60fa4147923b00314e0e5178caf26f72fd49b2d23f11154cf63e388bf267522661f091a911314bae1988f699ed24ab28d4c07f07c232ec19a91a8a55b180c3028531027a019a8d4c331098a4ab47ad91a90c114ab61988605235304f40338f69851210241f44cbb87c201fc972876d9eb64ab2379c043008a0e0c1c48377142d1a8e03f83350eda265c802872d0d460cc414a801902860fc2351c76d139a1c9c35683e100fe02fc19a870d1ed246ac32186f30e6a) (ReplayFast.packedGroup 6 0x15dc28185431c2f35ec6024e078852223421f9094866b294419a82029bef0ecc9064de58c86006487680171cda218492189dc9b6f065c6db4ddd866628426ebc0171f6936de0b780c29b0b35ec8d74d818f7a37926bdc62b263535b688d82029abf14443dd875c92b310fc8fb48138882204a17cc90b12b20be265dc50d00352a960a283ea900f019488347598d521aac50246f38c1614cc20886d79b9a0fbc17282988d9f077403344e793d2285c4f28a1113ba0e349184335857a0fb205fc6a90d56010a009c2670e620cd413380bf0026210c75488a880ff167c00d81430c15004e0098e2304ce02fc009853d066a139c03f801f0b3e128c3058165028e019c0c49273186e1cb415982af0e6a4c649cc848489cf139c009853d0d9d139e393826689bf2dac2e58b6884cf137c4c7826689bf004c7118266850b2fa45a38bdf1b6e2d82133c0130a7a099c263859f017e0cd427382851c6e43e2142c285002614f413384e7098e167c00f84e504c602fc87c860b0c5e051c0c48e16850b004c29e826709ce1d0c263859f09ca419c13184df017e183419a84b30e1a43e4305862f0286019c997863d0ad6006c142863d25463f947148bf5154a48fc5f289f914121bac10682ef05e24cd43f98bdc89cf004c29e8267098e167c05f90f90c5e098c305801f09ce139436b9103028e062434988d50e96356c97e46d7802614f413386cfa0ce098c263859f017e43e43178cba84cf099c260939a85fb201c34942678e7a1b5c98286d70d9e02fc009853d066a137c27284c124e6099c17e8641027a05c480a903707d622b441c875885fb41043178067265e17e417e8a3b06661bca671c2af090d32ee033932f24e51b5e39e86d6993348fc5fa46d7817e004c29e83350dae019c09e8171202a0fac41c83310666182c96985130a220a4c379c08119311b5e39c86cf017e004c19a84df09ca13041ed863d0dae15ac2fb85f90de51b5e19a80130d9e1ce426083db00c21b5c05f853d1ada213c64c814305fa020264ccfb5152b006478349b1966e08545b447dda65e17e41f343dba65e0a342fc851105fa28ec1ed83ec8de7182c17e8a3b06664b4a2f8d23317550f9e8c983ec817f02fc00985f10a7a0cd4379883d1c6e0f9c62888af10fe10549cf801f0042129c54a8f051ef10f9e3798335017e38dc1f380130a7a1904030816b02e226c2379c3e7017e004c3ee8c510c5a1bcc95484a70e6229dc639cbcf18d72e7c62ec5c91761263e4638d5e8fbb0f9c05f80130c8614f419a87dd18ba4aa426390670c8200843a4873100c2364453b8299202a263a379c0130bea0cd43794c5d8fba0f9c05f80130be6190c3068589094e214c9b7873117ea3f949b28aa514811f7639e80be8de701fc17e8a3b066636021f3c743017d0f761919312817f49cc05f84a7002617cc9b78853180902fe00985f50be214f419a807f017e40dc1ee858918a21bcc17e833324c50f7629e85f5206e17c4321870d098e1bcc39c872706660cc484142fd86620a241f8411781024bb2009c013003e167c25184a7022e0f7417e860287bb220c43e86091fb24afc1ee900a85fb0bf400984a3094e075c08b859f003e0cd41f387dd26f219b46ee900b00c2057c4d8c749107a22ec2458ec5114d1f761f382fd0026128c25381d7022e0cd43ee808b010e19d4251859f003e139430488d31bba057c34a47dd8c86214c3ee8749131f26c45f98021131e2104398823521264a0a4d8c0210e7e1c9411a898f24fa210484947dd8ad21f72429c6610cca006a1f3c0130946167c304813d1fb2045c19a83e70cd622ec00d83f50e92214c0108207097e213a1f3c3e70026128c2cf8fd905fa129c0eb8117066a4a9c4d849cda5e22f3a4d8c64309661c3400d856913621cfc3998e26936300844c7832b10820ea41bc87310469263e25384a100423d7c5fa8fe509661c349b28a431482384c66a8bf309824a8c71492391c39226e5d08bb30b9a2ca21fac325080e0ed444c43e78026167c2518fd90cc2006c25381d7066a045c71b8609027a0bf432188d310a60fd439983bf05fe3a341f3489987d20b6c24343f590a6008400f83f5064a101c83983e9056208121fac8530c860084103873110a60f9c25f83f307e9214e36b84c3109f464c1fac3f500cd204e181848a8edb3c846ee42fd8e86045e00984a30b3e180c00984a30b3e007c17e81170c123f6495247559086465a0d2cb691b0a2c6a08bd2970026128c2cf860905fa129c0eb8e1f1fb20cd4260876d003e37740af80612016190c010870d034a08142738bf517e24b6408b839d06bd0696386875511ae06923aac6430cc2006c17f87548edb0cd400982fd0946129c0eb84c10b3e182400f8ddd02be3f6480584b30c861c343b68fe90e5a1d1c885839d07664d323b6c8d50cc2122c181801a8eab12141c183a51af5045e6f3921f1486045c477934e8bfb2d440f38b3685fb004c25f80130946167c304813d05fa463444142fda52e004c25184a703ae167c304813d1fb20bf425f87552476006c19a8067050a1cd42fe832508220fa22fec021040e17f23aac6d70986019c2fecbf10bfa19ce20483f48bfb008497643f5850a19ca17ec2fd0026128c25381d70c8612cc38683f5173e4a3c71492a31fca17f4521937a8bfb384c36191b287eb))) (q (q (ReplayFast.packedGroup 6 0x35c60408083073a4e1a27dc15909f503fe4bf8a43079e223413d80fe9a6307446864ce587f20c4c1e74afb8d422bea634c393072e2c5230dc2130c3530864468573166602645a64ab9966a0e345b346d38da6099a50ac3f911ed1b465c583f916b90bbe02f86d505de1e1457f813d142a1b44552d1930fbd285609e832508224c44502c3ef0ea62812368c05f05de2bfc09e814b0f0e1e1439c87670e1a1d043688a89159e2c2c5f48bf717fe2ff45a387a909ce18346bd8e1d1b922f4c51b864f1bea3fe47bf46d1827a1d9c38686d109cf464c50287530a260f9c1f785ff08520cc427346d18c1a05c46bd88d7142a4a6421486d1202a0b6c04d4a15a4ba288466a8e1d24b1281683286091072167c1f7829524c527a68d7860710721d4c1f742ef85de1ce402f86d513d21e8403185350a82419483949e9880e0c940328061056a273c2ff8f2693bb48fc44642ef97e2017c369870d0d9a1ce43a082ef065610fc4e787a10a8214d429d8fe513ba190c72c8bf493bb419421f832b0c0e180c0a188310b3e3ef496089dd03a6389c60249dd87020de41d38fa6939f102415a83e885df18f47f2876717ea381c91f82ef0f4214645f98bf1247e3a1492e8a21144e287c6b88cd50ea230b44388bb102b6293c5ae83ff16062b1c5f28b4316ea2fbc4818ea319d60c4457d42ef80ca102415d82b50bfe0fa41f388390662050c61082371d1a0bbc6eb47df865647b2368c487091606bc1e245fb8f8e0c0c17743db80320a6219ac66b226902fe3e2881a80bf004c02f80bf0d4e1b842fd83350da21bcc1ed8c511f5a105c033850b20ca48f21edc6a7057a4ca41ed8fac8da31a9c39d880514a21d7a19acce510f902fe5fa8bf10e820cd436886ab0d5220dc39c805f18d2314420a8f0b017e05ec6a1814508d228ea05fd23f017e10a421f932c817f20dc55280be8eb3114c2288018866b1d0402f80130dc21ce419a81f718a231a219ac6e10bf6294431e8203057a17fc5028a5104060af42ff859f18420cd42218441003517fe199906a8bf734c41008c50866b080c15e82b714a20fa419a832b02863c1a02fc0130e1a1ce402f86a70fbe17fc3ac86f3141e0ccc2d08145139e3f24863850b0bf64a440cd91e48de7167c37945ff93ba3f24863850b0bfe144c508833313ca17ee2fd841107d52796948819b1bad1f7e353833120960a5408b850b0a221d7c0fb80670fbe04f494890de93bb27742cf85a11421277637989cf14211d6602f86a70e72004c3ac83250dc208040fc8dd10de627747e490c70a1617cc208903d0aa24bbc93149dd8d4e1bcc4e791af247a021404080831af6142c79d86408eb3017c35387390e1a1d647e490c70be6144c2fd929103364384977801900461ea43a08de48bf73f2486385130bfe17ec2f9850b21be371c8a4475980be1a9c39c80130e1a277451387590ea220848af886117d61ea4375820d13ca167c2d09163247a0a5428886011b6d279635386f3139e48f450a850b0a220cc414a8ab903b1277602f86a70e721c3442689e50b3e168491e85110c02388c4ee49e58e721c34426805f0d4e004c37989cf1f7627740fb8e17235d27764f483930e8227723acc05f0d4e1ce40098a1f195e3eec3ac859f0b4248f4288860113ca388e14a8db7a1be1d7c94887de93cb167c2d0923d0c02144441c883103b61c344f480830086279401187df0f521d7c4468a51085209941f590cb20611d66009873900be3eec50f8caf0d4e1bcc4e7923d0eb2142c2888295157307dc3af91af00ce1f7c9489014939f0ccc0a28f1b189a182c99492910a1614440338db7002d1d6600986f3010a020c91e89e500461f7c28587a90ebe22341468a51085246bc0338d7b04d605c40b58fe88de7144c258875d0ace431a08bd04b052a0764288875f05d61f7a02fcbf51fca1ce4711805f022e2fc47f286430da248fc3868cb10706350a08bc11717e117d66a7888c822f1b443558835064a045c1c1904900ca1bcc3ac4117906a48fc386884d143e32bc3ac888d08523c6a02fce230e723f947af864326ca290466a8bf100261b840fc805f0b3e1684957811680bf004c37081f904020c9441d8fe500be17d40a286d706aa030c42480f925f917d619280130bea1b5c30489cf082117d6009813d0bfe019c2a184e10b0212c455c405f864a18342fa8d7b0dae017c92c4f5f9c46004c3708bf103f208047af8dd18b3e16846e84f5f9ebe1bce19281450de631327afce170c0a180c09e8067139f141c2978047139d388e3a08739247e3f943868e071c4620bc41a88370d5602fc0a28f1b07e228ec321829926ca0b8c52188ef17e232c492e838306f102fe05f91729e3705146268a3b07d6182c6bd81710a66190205fc6ab0d5220dc4178697017e008c4f2804513ba0e0467590229c471c3439c8e230c863f945f88e59a47e32c45ae83931685388e38687391c0e004c71181430dc2294419a833107e1381e91f8fe51c0e2fc2711ce590e1a004c39c8f1b04060cc452883e907e2058c03382030392294431e8e2300320bbc23c8477180a3d6e6bd868e9c47004c7114f1b94a248fc7f2863d056e0af40fb8e8d17e13c1e11b82ef00353a3670383e910720ccc195823705de47bc610cc210109396600986e0880b10240e984049c4f1a2c23d868c9c47) (ReplayFast.packedGroup 6 0x306c61f814b1dee23540ee8d7b0a2d14a657788610d32289c3a88779144234046528889030a36bc7b586e90a9e245403d8ad10b7e26344e2831f087109ae66a8d010ee645e42948e1c80ab1c3434c8a270ea21de45108d01194a252468187e30cfa09ac5b18ba515420e4c14e8d99201a1b1c3d9852b096e015432e8bb684d71c3434c8a270ea21de43bb826a8ef300fc01e86ec8eef218450f8caf0bc619e425d8cf90b962d4c006c699144234042498f17194a289c3a88cd503ce126c3638c3f11fe240c25b899f001a3d2c7d488e089771a6450f8caf144e1d445788889030a425c374803d097519f6571839311f909ae50f8caf0e1a289c3a88af110c2288468089491a0633542c386990c862d442fe8aef0726366454b8f4d0d8e1d9c5bf826b0f4e235494681dd05e235ec7ad8251235e31340da847d041a406c4d8463380be494a318c62d11922bd228bc0670a16150a25dc54f13b5126e200908484cf1c342598db504cd083e15890b0801b003410784cf0dd9124e25c87730d8511fe2a785bf0936133a177c8d5054f06d4663429d83ce0e4c4268a211a021b1c25b8a270ea225248068d031b323dac14e882523020bba02ac393121628043bc805523020c5c15342efa3061ddc1a4429d8726213451387511ed61ba43758a1f195e2884658888d0a9e061433e8f431f163ea2136c99b097509ae4268a1f195e289c3a88cb10dd2309c33e8493132a12ea10ed1e106f5017e10e82ef0da6358c466826d0d4e1e0c02f86e104d64b5c0fe81f318a249b48ae426d843a2fd2135c29d0a2d087617786d30c66087435387830dc209ac3a08b8f18e218c40f6426b8da60bbc10e87830d4e1b84319847f03e607f4136826b22ba31442858fad00ce05b40b4811f25f911fe36982ef043a1e0c35386e10e7218cc23f8631883a145e1008c511f5911fe63892bc853b0af43c186a703f20044285915c843b0874177829d06460e7420e83570daa08046288882853b1d0439c863325b108765f8874113ba1ce431982ef0da61c3410e87970daa109414e8b8b1b8e213214ec383142e398210ec21d083a220a10ec63118a200441008f0b0dc220d441b86a90d564ba41ab817b070611fc05982c3053a022c28b821d0c15277639c86330e82277250ecb8d0ae62dda4eed23f24f21c3492e8b8b143e32bc610463385de017c3cb86d50c663e7c06e92fc8c671d04177805f0f2e105c319813d0e721e0c3868bf1143a3a1491f925d144e287c3a88caf13ba20845a18b751b5e2f924eed23f1962277432184291dbe1812177c2ef11eb4a245ff47eb8b962e9a2e2c6270c4a23fa177c74105dd0dbe305816515fd0bbe3f582ef06de2e3c39c803916c20e743f5836f0e720bbc5c7803916c20c8c47a86a70da633ac37985c5040207e48ae8a110a16019c06d8e6491eb0dbc5f847eb8e820dbc5bc8be90e722fdc3d4870d05de2e3c2b98a43012e3a8c5228df5148233546d18bfd16162b3c544929d168e08547fc912d0dd61bbc34f8bb5099a03c40778ad111ba236c17989af1a7a40e43f987f90a5a01221b7c74106dd154e0ff86a711ea1b821b7ce071b66154c19182ef0e721b4c386836f109a0e0c73d92710d4e33ac2e287eb040207e4948915522ba4a4c3af47eb8d4e1bcc2e28d3103f20ddc33dc0f90085171619186e106b620bc35486ab0fd50dbe94e8e171f561a9c19186d306de1e9c2e286f30dc21d7c3ae820103f2402428580670106036c97f436f8d4e287c65783230da61c34446888b085210c421986431c4619ec3b386f30dc208040fc915d0a1614440338d71027616841b74e238c860c8c369924d073a33ac35383230de634c4370837906ee08040fc88311af642b40114e17943e32bc4ee8bf3143e32bc9b28433086248fc5138df50e1a2fbc556867b1c2e2f9233dca2119aa297c5138df5155a287c6578ecf1c3a1fc42a483fd0a4a19ec7ac89ad135e242c5258c3e9c2f288466a8a5f086610c450f8caf0ede2b1c5408bb11fee242c78490390c4e2e7a703c2ef2715171636a878524d5154e6d982ef253a1ce4369870d0e8217142a984df0e1a21341c6802499d71b543c29044942f03741af4553a53a381c50f8caf0aa62fac5fc8f4f16f5154e50f8caf142e4da42a9888919d62ddc3d48b7299d71e9c50f8c2d195e28844be8cd506323f04675876715fe38740a58e170f521ec45a08b9d071a18940c18f469c2f2d146178be699d70c6450f8c2d144225f447786a70de61b843af875d01fe08040fc827b2012142c1f983d5255e020c03381210652036c061835901ce0e0c76d4a17943e32bc51387511bea288466a8573111a222c5998aa714c22b9c5bb8b7308623fe47b58a171d9e38743f8854907fa14947844a1796e62ddc5738a61154e1a9c3b3876f0de61b8410081f922ba285c285809f00ce052c48187e911c22ae634f86e88b8b2e445c48b8d166a2d9c55c87a919d621344148a27143e1d446578c2d0b89381e5c58dc726a9379615287e89b670bbc39c8741155534c66868d3104564c52555d2e10b964c222e2caab15d62e2459a8b670f5233ac10a907b0306222c34f836b0dde17142a78db29ba3059430544919a06335485e84911909371e91f8a1f195e4daa6dbcb5107122da24f3d20d13cd0dbe3028e0901b605c4061836f06b1)) (q (ReplayFast.packedGroup 6 0x198c294898c858f1d446fa87ad212e0b1c3f94f15819a1fba74fce9f099d3c1e6278880801b003497e405f90d23ad478a400d80be00343a58f071ea630127acc14501093ad64348eb49ea70ef4025862d119a06d46ad868f0cc2199482c92110139398e5a88c818b962d4a63fc6990f5231fc4f58d01190228243748e630fe13cee61588829e4f2f442ea8ba08a0f140c28384da9e0f0034783805f25124a3a78dc23f17a13c1e783805f001a494c9474f0780be00347839285251d3c1e0068f0700be3eac947421f843e47ca785c59f0b424692783c00d047e017c7e2928e9dfb0a540ec416782ce05a41ac4edf8c5616043454e8d974208fc5d24e7b976608fc5db4e7989ee150a737c0a701a9003600688f49ccb3d2c90488da9cbf1dfc3274e5986620fba713c19b1ef5388e189911e9c2f0b941f54e0786061ef48934da18c0636843034ddd836a466a42ec01b10b9371e77b87bd1cf136d68c98441091536ce6808d031ea627126c3c01d01c135c61d881fb04e1358e498858d176900363a3800c994b464c2df45298b0a14a2623c6210ee638724eec9dd0c1530863ba83fb1d9d28e643790bd211528162dc88fe93c31ad46af89e1003127a601086b323b127863de9348933f2354661458b8b1618124cac1ef05160b0a3fec3bd036a123a33fc6b30a26294a327c50b209519360b780668aeb0ccc78d912f002d139e35985131abe360403f4285a2a6019a13ec13d0c15067e41a85f7265d0036006828504fa00345f8800d09ce2e3c5fe805f050a1ff4407880d0ece2d1c5ef8be916162a243f1870d0f023bdc3bf814b0c9a26545e981ed0c9e067c5d188610d32427430e899f133628bc51c8c3f195e27844d7867f1a5215d24cacd7b2289193e5c7841b1b0e123c2458b79070610a47cc8db88c9b3f34321898c89cf00345f8800d050a20343f187811dee1dfc02f8be917be2d1c5fe864d029621843b3869916162b3c544870d1746139c5e9909d0c3a267c4cd8a35145e28e461f8097195e27844d785171a522652273c13d1af6139c1928411140919360a587670d322c2c5678a890e1a190c5d189e917a61934327909d133e266c51a8c3f012e145c60d49e9827a35ec7ad816913d10a166968284982f16cc1a44285801a0a145f84c079402284435991f0850b0a146024a018d6a0cc47374995983615d40bb867e850b265402f800d17d228045d18b6117fa21845ef8699168e1c345da858d180e290c7098f1709260a12603c88f180e02645c7428596c22f7c5f4869916162b3c5448a431482384c408893119aa0a1418b849b188d301e2c385292326222c44787a708524a344c68e5f0b7e0c0c4298ddc940328047e64c03a0963a6c2859192951f0ccc78d4a018c86161c29488d5131a1eec3de8dd7035a1a4a4f2c7b3099a1ba24cac00d00be2f7c5f48699168e2e8c4ca8c0293373c5c3ba899a932b161c4ca88d5171e279433286611bae1ef499d49e58b0e14a48d888d50e1a1ddc4c683090f4e1eec3de8dd7035a361c5bc93891b5d26562c38529082219f44ca86650cc2375c4f282930d6a1acc2ff8a1093bb412c0a28a10933f1dcc249899b982e42724cac4110cfa0c944ca8c4d20e24b2c50885110d6a0a546c083ef02863ed24cacd7b051a30dc2ff83ef142217e482544e7827a102c3ef84e6863f0c7c568400da50a34b400646cf802e3bf214ec5470dd1003602f9253001a009202acd291e12223a006cc0524e2161c294800d07060e341c983970d9e0154332866105391b3e5a88b1b11aa46c40da901f091e0c246bd429d91aa172c97e8b6b16a647540da844704cf46c424440558b0e14a4133400da4e2161c294869900aa1c344268a21144e287c6808751195e32943bc8517053a199433086fb132a32c4694888f001a1e9c5d2826b1e2e2354367814b1e1230fc5bf8c1b027a10dc5528b688d9f3bdc3674995a53a218487688d52326237e3de83030882449c245400d909a289c3a886990ef2287c6578cb11a52223c3d384290b96475446a8303224e122c5db800d23622d4a37dcaef0c63172c579429d80be1c344268a27129249c42c3852900aa18c414e8ba510c21bea14ec70d0d32213451387510ef228846808ca50b0e14a446f886113ba26345b187a70539237e38685870a521bee4ca8cb08cfb104419285bf87d60fa409e85be8c63161c294870d133619f202ad2710c620152165c2cb173918c63188c0485a721a446f405580aa4a12165c5d517990b261658c2705920b4c12845298efe004c2944055804a015460386fb173118ce3598a8e89772bbc2ea8af880ab190c938870d0b0e0154426839711aa099c315868a84cf161c46a898d24321a4c3dd87bd035a2b7202ac05f0b0e18cc34c864324e228845138d011292099c02a8529133e12ec7d549dd8e1a23548d8898d0f4e20243dd87bd1b5e43b45bd81ad1b0d145e10987b5212d12ee2c385290e1a12ec28b499f8b0e266c1cb921915b5266e049808f0e1a0b5412b81db042a49ac57344bb943e32bc38688610cf2190c2f184bb111a26563d3898d8b0e23543bb878103b91dde03381b31eb516fe14680668a531dfc285862b0a85145e510826b143e32bc513875115e2340478b8ca50cf21a642f1852910c2287c657888d0f4e33e45778a270ea21de42c38b950cba) (ReplayFast.packedGroup 6 0x21c451a8a37012e37f4498431f81622f7c1728bf717fa1da45c78865023e00343e787d11bae05d43d38be90d322c2c544870d0c1a21bc51a8a37012e2e8c5da8d63058e1ba418e831e9bfb0b1c374859915a117de62885f70f16499a6b9c84523f6099208fc0b1023e2fc2459c0d31e290a1e6b982871bad047e08f800d1eb6301208fc0b117d22f7c34c82e5171e2fdc0068bfd10ca1da408f8831130a22b45d18bb51182112c5e98b790632402a231c44d089e375a08fc0b117be0b945fb8bfd0ed22e3c4328be90d3200346fe811f16f20c645da88b316c22e8c8058bd311822294455898d08c5402e30e9110916702c45ef82e517ee2ff43b48b8f10ca2fa434c90bd116628d26fec0b117be0b945fb8bfd0ed22e3c432874b17d20034306886f146a384c67a81db20160ec46fe8c61153a46c4289939506ad37f64178837114a37f4456500b97fa2f7c5f482e517ee21943b4860d10de28d434c8b61062622ce6b18ba2831307fc96840b1801a0b940588189180a22cc3168f5b112e408c41885a11b2622a480590151895408e31688b31c8940562b18606a01b211422d88ac9f77022400f850d028e182a0c4c0b1001a3014459862d0d1e3d6c3e787d10312181c3a68a329eb718b445989851c893c2e418839f1f5a3c2a4e9c8b51d55119e5ac869916b502c6058927088c71814347927f08c6119c7a948978112021c3ed45f391823572272c8c1204d02c67d5800d1f761f443d38c0501621a9c17284e51b1a1b4c38685f31062211444b889f271a2a546468d5f0dc20ac415b81f7040230dc040925d028228843028cd50c1a274a2f9c00d1f761f443d38c0501621a9c17284e51b1a1b4c3868a950be63d6c646caff0e9a18bc6464f5b8b3e168404087d10d4e1b8480481f70ec6142c03381a71eb517ce353883b1abe1e1c7b882b1056e07341008c37010247ec0a0938d24ba1814510860d19aa21cc460844f0be52a5600d80171529400635386e1201208043b1850b0eed3eee0068c0501621a9c2728d8d0da640047dd8f9ea0031a9c369808708321b5457f87870c5e04dc6af90710c0e20c441c85a10ea6480492780809f7720c47dd8aff0f0e18bc302815f1eb723047ad4fbb8d4e1b843ae875f0832142c28982b1050e35ec3024f9f918222926c6c7cf0a2207bc6bd8d8c98931f3c6244d5f9af6032c3014c8d826e181a0d8c1b10d1912f634f84bc86df41c4403836e93a717cc43944e7a6e62d4a1b7c51320e20dbc4f444e58e8202c220cc6a709cd0a1e9a48287010507be2888a52823f211422588ac81633eac00682e51f7630143a5870d191a357c4e9884d25fa0e0c0258d5d1f3e22a44199001010e06ac3ed8f5b0d26047c08e806109ca13840588633008603940f78419246d400642683831fb306d482c49d39442287c66a8d5d1fb249c43e889d3035a3d6c34783050c1a122c1f9935c9fb30bb422789d393a6438400d801923aa005c57488651432278c18c858d2001357e3e7855d0ace1e6c0098d5e991b00341728fbb180a1d2c38688ab114a21147ec9285191a213497e838300963e7e0da8f9e991b288466a8d01143e2634226801b13a6006400b8c8d26c62ba44328a1913c60c6443785a920031a6448d4fd9801a3eec452882f130a0b946029271185218ac2888a9c9f773aa40064fada70e03ec19182649f3f063408e905908b602720c6c18d032e0472646c017003232344f14f7f87624c024e4cbe717b22e244e4876910ca21ba7bdd26f1f5a2dda630c50b18c139b61d291fb06f138ae226844f21d9374618284849b1b15ec04492611b42057c3464d5fa2624bf2672cb91174a2edc5bd858d0632246a603c86523f92a3e5d285cd176d27863e3844d11550b9639c82e493bb1164040889d8b422a3a406c6a71abd06260c4815f113917ce1f985f309164e5c243480596fe26c473f8b688eb70e345b541a5973a26c40d245f39cda0fe44e9452990ca3392273c75f20121b82172c00d05ca3e7c1728529001a139c7158bf10be6203477b813d1ef517ce14987c708ae36043ad876089cf14a400682e509ce3f0c4188a8f1f7620344028c0717e1139e294800d05ca115c22c8dd70f8a139c19a8985105e2fc42888fbd1ba230a2273c00d0a520b9422b84591bae20345f88d5f106a144427389dc85cb14a400689e105ca3dfc715900117e21df46c642e58a5200344f088b11fb238ac4518bf105ca45dc2f98af49fb300347bfcbf111621ee43be8d8d114927862948be917be1a6400688bf176a2e8c2c689e1252e3eea4f0c8bf171e112c227844d16f2375c71583190f8a0cd441789e10afe3dfc7ec49e1971e2ff44328ba317a618748878bf10ece27827f4c31907f241827eccbf11f7b3bdc6af4fbb91561ee45f849e193c214449609157100e180a7dac747168d3eb618c89c48b87287c6168a270ea228841c682150632170a7d2c8451f493ea61c98a969f4f006400d89e28a5314a49384f9fa05e31443ca84151b1d3e664e68bf29f2b21148e44f8b88b6229a7bfc6630c5e3df60d986909ef732844198e329ed3115c50080829ebf21148794d8d9ebe36320ebc6b30a26075a6c6cc511b193d7e03087b9105e20041598d8e8eb720bc3ad8fc29ea720cc1ac45fb889a17ea4c6c44f0cda22aa319c59f0c6514a6602800d0f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a550c1ed16fd29560578a11876a217a18fc41b02de3d4a058cba516fe2e9c47b8b68815f02c439e80b10e920c7c50880af016222bc7728e19107a35947c78eab1896158c2ae8a5510b20f0402684ed0b12167c7dd4a55915e3b9443e8e4714a92846058873d142109be316887d1b2618b47c78cbd18da14ec1378da0942302c43a48a11015e02c43a18aa122a22d3a550caa117cd314601c8be2983f07b46308b80969f2fd43f192d89543284405780b10e862e345fd8bdd16be2d1493788690d320c4c48d89eb18ee1d9c4c74a55a50e3682508c0b1015e29540fac1f5131e231c1da8f8f083a34ac8d08c5119ba0afc8738a1106ad29560589151015d27262e48b6883eb230c2118c510f2502be058873d015e27240fa8beb17120c7c5f380b10e922f645ad8b411552307c1c28b72942302d407049c983ea02c441e89c9117234124e4c0af13c90e8e2e48bcc83eb02bc0fa8b5b015e2fb40578b89063e02c43a4803883eb02bc5f280b10e7a02c418f81f501621cf40578b8917da0e8c5b9842f063e2fac43289c9145e32bc94d43a3815e279418f80b1074607d24f2cb9d21422f323bbd1d5003247d2057c0b10e7a02ba3b5c5cd1659042e2308b4f27562d92057ca110ed6042c18f80b1015e36345f940af816202bc6b98bda815f02c43a4910d08c220f438689e50ed2295445d8ee5114a10a43d387690d321d24386886519161634550890d1262246c4e28edf005a25fc51a89eb13f21ddc67a8779053e4e9c1fc8d3b18ee21d456f8b330c4e02bc09387ee99172d4c59c8fe916d52a862c689c513f21bac805916894ab2dfc5a88b371fd22da24f2c699107a2e344328a551176367a3b5c10b183e02c2085c0b10e92042a0a3cd311329042e6758c8b0162234c76f877700c2042c2c482630026007c2cf860b0576051a1fbcb91151a2b4c5878bf917c22e945a48c01176e2a8456283130d32163494e8eb5105a246c4fc8a41197e27ac28b89e507ee1dac78488ff112a19744854ceb94220c7c058870d19d649ec469868f036a369c5c88be1174a2d246008bb716f62d8c56286990b1a085475a89f9212d369e4ca8ce31a6309545f18b4b16fa2d941c28aa899d702c46878c8a99c74d2c5fd410b8162042c3a48a11063e4b5263fc23f00722d62085c0b10e92042a562cbf90f523002547cbdd0f522f8a4b8c08926bd051e160814685172a3c59641cf8a821e92085c0b102160e0c0e783c105151bce3b48fe885170c7c508860d0515051e4b88fd7028d0a2e12a828b16c90b765d38a6b17710a2e12a8c0117262f8c9d08b4a839f02c41d4810a82832f846008aa118fd042e18f8a110162042c93d8d7b11a60504103808d057e0adc0e782bd0ebe499c243856305da4be20a0c62f1af602c418f88d310b220bc41888330516050497d86f305760b0424341418162234c3158d7b063e382c0a0851109b62b1416e82bb0582123a16ec8d305ba0bec948848c958b06d4344919a85bb234c97c8ac51bd21d7c0d682b3091d05063058a9d02820b7415d82c1090e0bb422f42dda18e1d8c97a82b319c50a2e14581d904720b7417582e9188a121a085c0b11082042c645ca11063e49ea508c0b10e7a2842369c32721990e8e353873f0da621041d183231c1233ac2d0859f0dc234c40fc8043191528460588a111b4e37f47548bf29b4f284418f8da70f36004c7858f0117b53c2e058883d1c6e22e44528897189627ec2ae90a719ba466a780cda7063e48d45fa4ea9863e07d40584e2b80c60194285862b1abe36826d3ca110162369c6fec83d1a25369e0588a11063e07d24cac995172507d646983b51a263b7c41788330eee46c41ab81f505620afc15b8c370ebe1d8c243848f1c160bb428881ad002d28465088f389b1b20f445d8ee5114a1f3c7154a55968a2ddc7bd8a549ae720f445d8ee5114a113422787cf002e3e9a630c5c91709284650880b1214a3cca614c931063217245b74c1f91763572508c31f0e9526566d38b8c8e973c04374ce7b1d1a08fc309c5c917a10c7e3a180b0808b072402242e5946a3b3a161d34516fd0a1e3e7846283ef0adc15e848a815f0c6434c858d123220b44868751097212dc37486eb1d46133410c8c1f015e306a089c38516c102c6058811317e1047e0fe82c28227047c006930501620034089883103ee1f3c3e88dd709ca30120fbc113001a3aa44c241138162047c369800d022641c461486050c06142c14387d11bae050409b81f6850f003408986030a16181461490710162047c353828715fe04dc4ca8dd6822702c45fe811f0d4e1b4c5c7800d0c1a044c3e787d11bae0c7c5a38c05118217cc6468b7920021b845b081db070a184a089c11f0d4e1b4c05882e5001a318418f874b132a375c562844f131a230487d864106de05c40b5816509b612140ce919b022613b24cac44d1d5222aa3a5c5111b1a4cda18fc741023d07de508806703ee3dc208fc0b117e2047c0588be917be1a64172874b171e2fdc00687cf0fa2375c22789d317fa0c7c4328769106213945d18bb517a6402c18c831316f23c2c5b0431f801a02c408f87cf0fa2375c22781750f4e2fa45ef869905ca1d2c5c78bf716162a243868bfd10ca1da418f90710c0a180c0a081370322142c3a68a111ae6019c0dc8bb516f20c1418c899507e6) (q (ReplayFast.packedGroup 6 0x3fe0da88c115164c92079ca43171e0fe44328313159e2c2c54483370bc621c4992849b1fee03fc3128f091f5e10cc15582a3125603ca137cf8101622e3c7d688cd04dd3eb635c8313176a2e8c2c68bfd10ca0fe448d89eb145e3e9c5fb8c0b0ed21b0c2d788749f4f235415392fc835706ac3474f8f8b0e20527c0c0b118093dee3d4805e9ed3297c7bd4f5b910e4a6a729d0f71ed1381e433905c9b2f066c7ad487b90f6288a64cc41b1c0d23263f18c988f27211c6cb44239192108c71e87929aef23347298d77197924fe80e893e81ff21a407f4f7b90ca40e22e1c7190b8515d60a285749cab407472a4f69876e3eb27b0c84522dd026644380989bab21a46ea4ddd8d0a3772163c70f058d0be604982f89133110444c46d7864a1b5a202c331080937a600d8de89eb7021c8ff487b90f6470279ec06522e1381e0308fc695e31c4457849c7864a271a005c33700151a1e3438e06991b19946464e6d889239b21fac44107e9145e38985169e6b00848b34f1b86263d826e3c0611b8d3c563e88f6889cb19a42724d71860a35c264cc6e5193133a64238ce89bdb0c4c6f64d3b90ca34ea780c3272119365e3588d969c9f1a948a04e37874a48426e0c6ab229500d646680349b431ad472749e1917e27826abc39d1aad30464238c109b3f21048d341238116048a019c8cd006534f6443929c99bf128c808459d85821672667c3bd21c930ce3c18f8494ab1eac60d480d8ef620323bbc0a31f9502c605891510eed27a629a879e8eef02c43bb88c518e51dde058826f13d21ddc0578f791e2a359496d49e99a5a02c24f3cda116fd0dbe63f81ff028f09e413a82ff047502c605780b1076a051c19ac8d310bd051e79c80af028e02c41da8d31066a31fc1b78baf0a962ecc5dc89a316d621045d886a7199e3d442cf8a1a93471ea45598af314da2e0447b857307f60ff45218a41012e335470e8bb10ece1dbc35389a30dba240c59c82010e2e36bc7b589e90d3e286c04f88e086df02bc058909b015e051c05883350b323184057814701620cd42cc83a3015e051c05883b51a620cd42cc8a550c263de4084858d1aea31fc3d48f1b1486290466a8a5f0b9229d455d8af916de0c644988bcf0d2e1a7c3508a6710620dbc4f38a130c4e189404f8c328b330ed46988599174d29ae0ff93808b332e54535884121b201146678b9e8b2f16642cb4ccf8d4e382263fc1f9208d29ae5bf8b9d14d22bbc5578b9916d22e8447887a9148629046d1809719aa34f4533882f106645b459b89b10e2e36bc7b5912d0d3e3e0252ac0af01620ed46988f3293cf20cc6ba931710de0fcc3b38f5306ae1b6c06c820103f213144f3433594aa02c605780b1051721046e040b1828e02bc0588f0b051602bc7858461066a29ac5d78b9517022ecc5b58b53163a0fe40688387068e258c6578c2d18fe234c41e8e3719be10a480b4a6b866a02bc7858ccf1b4a367c0578f0b11a611845358ed9275529ae7858a6a9b4b35d45ce8ba716a22da45d082c316361ea41308da51119333e0578ea8866b02bc7858461199e292419a8b9517022dac5a98bb9163a10bc1fc80d1070e0d1c4b18c2d11b2405a524cf0b0d4e1dec40686db0b0e296c46c91ce866b2e2c0578ccf17ea2e7c2308b5d16ea0fe40578f0b085e2c9c0688387149102c679c8ed5066a1ddc0588baf0a962ecc5b58b5317721ea450a40b181623a361d18b9c81630cd43bb8d750bc63ccc058858d0b9229d457c8b6f17a22d5c2c5c7a9085e2234520897d19aa290c1fc88f70c4e189474640b19aea178c5348aef17322d445b48ba105860fe447887a90162290c520860d0c4633544be90bd1a7a392c494894d0242162c7804f1b9b1215cc5b74777815e363219ac0af066a42dc46c929e866b234441e8ee513c2215c19a844f0782006c3bb4f198b7a1bba78ac3bb10bd29ae5358ba69d1b297485e88ff125225347804d658786217a672c0d906b131fe7a78bb895c34dbc804876295430eec53343f78786299a0a3c14717d62a840578d6518024a744698be10d322e445708bf910be1c3c1c183a9076a0efc6728b6307ee2d244b18f3c84ab210442d41479d1a2a84057814717b22e1c5ee88d31aca217c5f183b5077e31fa0a3caa11d1a02bc0a38b891aca26520a3c14715423a3412a4f0b91a63c6212ac8d3015e359442f8bed07520ed41df83c104a9051e55088d3015e326c34c88651542234c74680af10be0e0c1da83bf078211846b28eab021620b40a38cbf152e2d126b2c8d310be0f041df804d107a38dc6b284e5089a3c4c98684f10af6006c2c44f019b460c647258931079e02a4691821922593aae937823f1ec53aa641e88b910a93a365508e39919e2b826d3c5cd164936865c08d9f8b9a2c626c9cbad0b9a2c8a550c0af1542363641e88bb10a92aa65cd8b5117422aa459b4d31907a216a550caa11a6235ce5ea8bcb179a3c6c5eb4d319a6242845ce4d319e6a2a843a5c74b1e6533767468b9a808b0c8c2d0859f2036011471c4aa194aa33741c183bf07520f045508bd517962e145eb8b57167a2dbc8b48a97085e427a66ec8d119b929564688a5481c302cc0b080e09a570f0c42d4ceb90824202645c5c916d519065a78c8b0c812d3e2a08b4e99bb02bc42f4c8b82e205ac2474b4f8a72207a550caa103da) (ReplayFast.packedGroup 6 0x2434689885f169627e44f584b3105e20cc2e68c571b5e33d45fa8b2f09921e9c0ed863319324ea41ab8c4501b20a44507474b99ba2e9a085c8d30162198c3a588210e7a0d8c6878f0b021520865248b5c8e9702c43318b6516b619845ac8da516be08fc5b1915116b91ba605886610c271d0c30946e7904e171c373912c8c27233c2c3885f206a41522ccc86510d2300202ec05d1809106643483191d4d0a1e454828711490fee0ff87410dbe31fc8b684c1272506e63538fe280bb279401a81b9131e3ce401a81b91d8e017485280b11b22263c95486970c861d2c1fd8bb91766152c5d887a91b921d9c3af90090ae10fee2cc80b11b220ed42e48bcf0e7a3de467d8aa1236220cc1ab82011bed017601a81b91d8e01744688699076a07d4760405da14a1a641da869701622e7c5cd877b101a1cdc36d8675098a066c8d8805c837327947638ed501e642940dd81b91e720c8c0588d9101e64aa41da864310ca0fec20c8bb917562ecc2a58e7b0f522eb44458a4119aa427498b876707e62ec41ab86a713c5106620c873d213510661fd80f30b9235ca1fdc0f3174e166466e41b981e63ce485280b10376364407992a90c8621943098af3177229b45598b951766152c5b58e7b0f5223dc6e483191b722eb41fd83fd0ece1dbc52188ff176224c47a584190372004c4d14613a14a02c40dd80f30c861ba42cc858d10ca3ccc30987a9111630a452145998e7a1662374c8651ae63ccc3748cdd16e2163418c8ea511e107d639b885e83771d0c4688a1081e74c7c8a881f480bf0c3c88a8460806b178c19b80f30c8601545d18bb515122c2c5f48b8f0b1a0c4c0dd86650cc2198c6eb8bff001a21a4410869917be2fc401a8bfd07f22c045fb87a90b1600e44458b7905fe0e945218a41044a09cc74a8cd503b6017c9924b0191aa0c0c3bd87bd102d2086331800d176a2fa43318bff0cca19846eb858d0c8620847bd8bf690430c0c73487bd17e106ee602805581e6190c0dd866300aa20844148b0117022e245c98699170e2e2c4698a49171a1ea44458a431b461cf468783631e16217c5b38b3516320e0c9134a498e6e2922580c6630cc22c046288bec96032c04628c8d31b4a0d8c01c4b018d32234c5f189e98e7a2a12273cce11649017e2d8834a80ab03cc0dd86630c86015402f84e717d5017e5ce8baf0b1a017c6568da680bf2e241fc8bed10d20c4c48d8a2f1d6a29045808a7d15862f9c85e805f262e126c52e888f0a5a1ebc784476d8e8a359202ac0f30376198c330864300aa2e4c7eb8d3d24d236945c687a91116343c5218e2d1261015607981bb00aa18b4462887d11020b0498f91511a5a32f44f4853f0a76198434a92b708e6217c42c87491062377430484db003e1db2542cc6110a9015618980f30376198c33086650c860cdc64d8055176e30042c68869138a29046d28ac5112a343c9a34055866e199433086630c86326c4698da500aa3a7c5428ce10e7a3142542c74915093a7e4698f0b1db22a1643283f906260cdc01c8f6319ce4c7202ac86506263aac48d89c5145e29046f1849b217a16e4312876915962a14583805517f5369665687431ad3161c46c8c9f809a415264dc26f174a2e9c5ca88d3193e3374984873f19363c2c6d24c9f86061d0c73487bd173d318653d885e8b23233c3a18587193d06ee07981bb13ca164476a4a2b91a20efc18589f70cea066c76949e3a0121d7a2c8cfbb0cd619b42c8498fa63e45447144591907a22ec34c8591089a229c3e88f971c51164600b801b00323e5c4f141bb83762792273d15117c906ee0798643066e37047c08c6117022ee45368ab3172a2ecc43487a91116017c5218a41148a164c2c88e13012e33546fa84e7176e4c7c4c78bad1ad21d9c68c8a2b0fe206ec2a38e9e98c33ebc7e38c609faf45445c54fc79f023eee7bc8337031e07b27d7cf811b82190c19b8b7f17422e645d388690f52222c5208cd51f763f1c9848675031e3eba7e3c86919ba2e941fc90bd25e61d9c3538fc89f5f2e9c3218ba10f522dfc434888b148233540cd81991f5e3eee8a88b9e9f5f2e645d38b7f10d20cdc5d2930907f2369498b90bd075a4bcc420837b0c1a1d9c0eb91fa9f0319ac3368f81117620f47d78977a3aa11344bb4faf917620f42e4885d089a229c3e88bce9f5b11348774f81917620f4137844d114e1f445cf4dc19ef232b61e08f6484df005c00d826e831f012c3a48e710cea06640c78cac9893172459e49818b922f524bbd19d114d09be00c8a1881ff14ec18640f3816202bc5f48f8101e603fc5fb8b8f0bc61a645ef803517fa0fe45f886a10d3e1a5c4108313176a2e8c2c68acf16162a2419b826f17fe48bc3d4800b0b164a8408489810ece42f451a8a2f1d2a32bc7fb8a83111a10cc7d7890f11ba25dc066839b068d26064c085e30b1a2c2c544858b16f241c40da83a500961a346ec8d5b0af603ec94a809d26920cb46e0498183fa35ea137c8c125fa06d434788c10c5e35ec57f8c4908c607dc36e40ff91aa2ed45d185cd054e2caa079cf81016209bc5ef8d77016209bc5ef8f81171e0c4c5da8ba30b1a2fa45fe886507f2246c4168931145e258c4c08bf10d4e03fc5ff88710ece03ca07fcb8f06261634432891b12c628bc1fc83370be62de485f80ff165507f618281fd199d))) (q (ReplayFast.packedGroup 6 0x4cca03fc66500fd34be1998d2e9b1308546c0c7a907c535961f98d2d90c2223c6a68ece991f20cc41782931cb531867ff83f084130afc1044c57906240dc3024b03970e2e245c98b8d047e2e4217dc2fb1b6929de1e08fd894b71a9c1468aff0ec528ae1e091c4943721842fa4a1393ca17344c7c98f175d284618890be93cb2c94594823f16451f762ac86a70c5e35ec57f828d26521f7236fc6df057e1b6a4d8cb7d11e22dca03fc07f0286227486f808080ff021c044807e93371114454498196b62d945b1912916b125de1da885a92db018c03087a490f72a045638b031881208653c8abf15fa3102406ccbb0c151a062a087a08cfb0e1c6d8464f877e23447284641877e25b22ffc23b04ed16fe463887b21ad15461808225844a09da2a5c13d07c913462608f40894f1aac86443e59c2e0fba186cf9910e50af627984f10a6e0c32142c31107c507d61d68e4c836f13c425390e882f30af41054117909601740bc8117107a22ec22288a9142219ac4bb411782f2212c02e811703ea0a145a98bb1141a15440db8d651436083c1028781186d0a160bc8bb102f22eac5dc81f51a5a2edc43087e3175e045c5d68699172a2acc425805d258e2dac18881b71672079c389899b070a08546d9894513f2290412890970a2e3ba43d982f8836f34b4468830b0e8a0efc5158641189a41c450d86b5036e20c442b41f582f2045c5d68bb9175e39ec8a88bb0822f05e4425805d263e045c5068407076a07e410081f50e6e12744688c8f07ea20bc14286d718c205143c78a1b09861b6a142c20103f22034524877b23aa1a04142808083eb05e4425805d022e2ec45038b3917724c7c5db8861104215645b5867d18ae10a458e838b1b9d045e0bc931f172a152c425805d16a6045c0fa8bb087c736b4446427d89a221ca0fac7370d4e20343bd88d91b021b748ea8a511a7a110c0a183e6822f2ec45dc931f176e2184410855916d607d4652811708522ce41c28dce83eb1a9c5dc8baf17661ea441c83310666286c2898d910ece2bfc6e4813d07c5045e2ac86a717562ee44308ca5022e10a422184411eb6475452085112582335484e87671f924c9a0dbcd2d11a20c2c3a283bf1456190413e91af0c0a01843c084090286360424787d9227a06da0bccdc102f1063e8df887a82f305e45e789e502f305e4425805d22a2063c41e88bb07ca201c5088da6831f45446d2817982f20ed40c788d103e9063e0bc90a502f2212c02e8a0d0402063c5cf884b00ba05e450682011e5a063e19285591bee3de20bcc1791096017479787370d4e2034524877b1b021b7446c8a511a7a13048c985ff0b7e1724137818f143116fe42e8a13031f110c601417982f22e7c7968179909601740c7883d117611144038a1102f2369a0c7c84b00ba208498f818f173a29a457780bb17322d445d08ba5166e2e9c5b489b10f520e1438b88610622362452d8a43086e10d46d1809721463dac95886ee831f0e8c799884b00ba15648c9818f0b7e0ccc41c8e9b13021a9c2e48bd114261ea42898d910ece2bfc09e86090c1618343218dc8831f3ccc425805d0882110c214818f1cbe163441085c91eb62d5c53a8abb15f22dbc59e885d14860c441c285451bdd1566327855894b736b47ad418f877e063c419896c831f212c02e81170b92063a08bc6a7052a07cc3278e25022d156635387850a1629dc96090c6831f212c02e8821077e1cfc98f86a70b9a2c84533804b031e1564418814721f61b642798ee714b5397e4c085c911c938b61e08a668c9f1e143274e2595fe464c89f4981a63e26026c8c5131bd636443ae48218d4e210421f832b075220847a88cef06f2010c0e98c031bb7102c57f468189861a0433e4dcf975e08545d98f5b0f521c5c5218da3012e376c1b34551864a1ad414a8dcf24461eec00c814307de397c2084285828a168419280891c5a38941aa85ff0aa20a12712c1450b42030c71285749c5b036407b80c29b9f1ef414992229b4f21742e4826e9b4b35cc2e4874a9acb083c10282bd0bfd1d2e3a58b9c850b05142d08325235e227430583d70a160a1269ec78f1cb9328603180610f41326e353832503f23bf263dc061040231ea630c41100ce04f436b4c578776314253bc6a70f0a142c9b790c71b9e29dc280860b028a48f21dcc73f077245b2628c325082241241ac820101ba019a614c6e100261b7251dca3b05312ae619583788ab3012c13f84f50ab235f418644cb89962ae2547c841075a25b2524c737037128463368a0f88b222a24f2c5c9173d277622c89dc900f201c1998145194127760a190df010e19b44ee807f8a2601fa403c7d105263c5435985130ec90f9633581790a221f3c6df92c12586182c40381cf07ca1d824f1c3111871268e447888b08521e9c50048218d6641f213ec51104fa3ef2374c73d10bd1b9e05886650cc2343c07983b511a6198c32186e91bd21b9c5ce8baf17da2f645f58be70ed24d9c5208cd50b9a3b3c59283f3036a123c16f84888dcf0b1407983b510421b9c4c7ce7b17591b9e478874b0b1a234c1b1885f0e1a1b9a47bc699223d23c69a18b7a8dcf10646dc86990d42290c57e8a79167e2a3c6d189c1012e085437386ef01e24ac2410c0f30e9616641da88d317723d8c6008be316fa2fec34c83190ed21c3c1b189c51236) (q (ReplayFast.packedGroup 6 0x12c7a9825b04ee11dc6ec425b877a37641de883306b6096c0f88f531efe012c0da81a908f6046c0258375044e1bfc3ec857709e50dd61ba823b01160bac76b82bd09b6007c0834985872a0c5c862489f8d4a1c9c36d48078aba15a4349467f8b1e2f22331c41d118e21fa316c8c510fe21f4008c6350021141e1e18340850f0efc1a0801284df2e3c78d8b6084cf1a9439483b722da20cc046415fa51202be2ba85070cc649cc057808b0f9e19fc0f78f9e815f02bc283866324e6361470a82670c5a057c01a8b61106238ac419882f08c632941378dd684cf02bc6c285070cc60a1c939415f815e49cc4038c9e815f49cc28386631b0a02bc04587cf0cfe07bc45240afa4e6361413385070cc638544ee80af1f8a1ee44528985105e0adc6bd92250c0a057c34742b78f022b0440b4267a4e6361428386631cbe27744e98e4d105e20c44198e2b194a39444c6889f04ce38946af829f04de0adc70d871508c205d43d388650bc628845138cd512fa37d43a88aad0b9629b45b58de916a6171475183f9029a126c494894d1f423f2a15bc5cb1d1d09be28386631abe06b46528e152362122c2448305056e0abc15d937f0766492c61b929501c20672133d2731b0a39344c6889f0a0e198c70a89dd1cbe32944188e2b173a09bc0d68267182623bc51a8ea484cf0e0c1338db69d4b49cc6c28e4d1062141c3318e1513ba02bc652826f1abe274c7288865105e3a943068de310de30645a8876717363a9e10086dc9d4b49cc6c285070cc63294895826e931b141c3318ca5131a2a52728c9dd271539362838fad1ca2172c72649d393a63eaa4eec9d313b938564218e149b0b2304283467f8a221f3c28386631b7e4b046c2860b0cfe3d6274fc1311f9539ee3e8900c93bb201c4ee8a949cbf141c33185f29ca313948ea4e4d89ca09ba722c84508aa22a2018c76f006138962e591d49c37304c2e58de88c5b20c428386630c5a3912283cc050a0e004c639883d1c352aa65548b7e9b371ccc6cd4e17a6224d82456c6a50e461c020f7c511105e20c40f78765115a007414b45c594be17147b44e0b917e4dc26f7c1d1046537ae10a82569bd32dac1c48b529b5b04c41e94cf790861efc45f88a495271ac454942b185620a62336c229240519ae2e58ab2819303245fb8dad17b9032667b80c9168d141e6398c050026141c45d90028a0f004c356883d0cda19ac2834ddd890e12348c991b1058205a42134dcf908a3e2a581c735160504562458115090d116e814884c8457211422d822b065a0e026e5cae311fa2b7a6d8c04b20a936b638f8b449b4f2f8468e8bea915b022428891088dbf1c9c35286de912f225c0c988ac9b230ef47564d6983f240ca697c82f115126ee4dd884c997711d423d905884e71cd41394ca5889a1f444554c9f93ba375a649d37507a50c1e18381fb04f131d6244937d0919315e9628b849807089c9014b03844e1c12574ce1319e928ee59385d1176128ae38e906294271e1c36e4755889a1d5244ec7cd2055226611483ad23d5214e3e6876490a3135468f47dd98ea00623b6c8611b96222a373c5650ad21c02283c7310a0d1b3e51d83f08ce70b8c17387028c7b2d645d68b7104c22c8a319c28d0f021d7a2bac5750c27004c2ddc8d31c05137626e868c8aeb004c2b8cfeb1ef115662b1855f0f250a2614483ee8a0f023468589fb0e0510161f2857487b7231c7654141a5462f3c5d88bf31f324c0a085c8c721ad03ce5ac831116e102c626a8f34811b1c1c829870080ff135426086328027004c08b8663016220f464940558e920f0c8714023919e1db2009c1171096004c02a80b10216198446983b501e6184c37486e71605004e08b80131eca32b43a18587076a35a43308e39261a15c2009c11711a60d8c0098325141a101c1da83f523961ba42478359041e06d407083ee8027045c46985bb1a1e0d8c1e38013088611040118de90cc215ec3458693261a35ec0da885910be20bc38681410ece4ca495140238882110c21488d306c64c7c374838300fe198488b885323ca006400b86cf21c243b45748311004608544308d8080ff1104221930d1e2615ec3ee92b28027045c46983630b7e0f6c03f879b011a19843328de90ab220cc202854b0026214444c91930c56150c34a85071bb9152e46983631e16327a202c5810d0a464c17d854b00cd023608b88d306c616fc1ed807f0f3618f444e8edf23261564417883318ae0fa40a1813d011a019c20286731c1632ec6f44559822e234c1b185bf07b601fc9518d0f078e215442c870d194901fe08b88d306c616fc1ed874b1a1e01fc50986611bd20a4c6978559020e20cc1f889ed14560b7616e898f0b9a27964f28b2c8ab3045c46983630b7e0f6c03f8a130cc237a41498c030ece15643868d0f078e2164652c3c10281300e6978c03186e382a509c1170ab21c3468788d306c616fc1ed83c7113a3b7c8c98ca51d3620cc70588591bd60f043b381418e9601340a08a1324a105065f58bf924ae12cc0a0455991a60d8c7858855009a20c44198ca50c56160499f905487b7045c46983630e7a3c2c42a804d106615642b886610cca41542c086852326122c1f482db055e0f6a2b8c8d30e7a2154419882f06c63b7c8c98c5707d204f45288067139e15c22acc559194932ee2bd84d31976) (ReplayFast.packedGroup 6 0x40146b8c505002d357e15f820498cf1ca46334acd90722b3250eca27143e37d465787f3143a2fea5a6c6ad0a6a45345a64d5ba03a29e2690cd210b6935660cc90589a8320cc1ab4d0b88860fa2678c7cb0f9a005a66cc443002d32ee03180610836037490a87a4994b2cbc1c78b7c993f16842cf808098cf1a948b64c37918e3342608cab315e629b45db8bb917022ecc3f38ba8969b1d343804add8efe161440a4ac1a326110c2454aa7908e08a439785e0952b2e9c30a8bc894b32e8c30a8bc48f871f0c3e080168e171ab43e088bf1086385485585610e1646b46114a1989ae38d22f0c6ad0bc127ee0578ba8838f218c4bf89d1146a0f441e785e910ea071c24f852105463c0a4eecbfd0eda2ffa4e9cbbd0e3a2cea4e3cbb3165217445e8475591821d524c7cb9b0e362e824c6c2af0135259e413803f0076171a4b2cb8106322daa496ccaf185a36e42e08eda9133194490b409d80960272441c61710e921762c7910e900307840049007068a055c75747d9807600f48518aa685af222c16b888e8eaf0ef467846ff8e7e34c236bc94f11ba04b47e54675907a139445c8fad0ce3005c33390f08c6f3ad45a6461b96fa404c5b5460f876a0cd22bbc6a70f0614f643e86db0a7a0d92209cb2919c22d1215ac8810c6e3bd2059c587103d02161da8cb88107231c042857501050216209887f110215042bb8325003a021477a8067138e02cc79e408580c205bc8074083882621fc44085410aee0c9471f82b500ce385c0b781cb201d020604280830102005a2ffcddf175d160e10783568aef0c94209887f110232443cb879902ca4c440fc86d68a9f1da473b44f19a521ecc2a786ee844b287c6168215071a289c3a887190dd620a41b5836703021a7c3778f6b129203b40778ad111b624b430d401b8036043a04ec5870e8e13ca020c30b0e8e39a200dcc4f0449005e00c801b002e010404e8a1923aa17242e6885d15ba356400c8017003613c450c91d50b9a0f0456e45378e86298a278ca951bad138643386530f521d5a26dc061051a2002256c8cb18cd12ae0b8863e89072e9c30e8c0088f70c8c8b6446fa2ca1c1a20ac41d0f1a3d5a1eeccd910990dce57b80af16210b9649c82e486e30fcc3b6436f8ba22c9a1adcbab176e18445d443519ec60c1e057827184e20dc45ca42bd8c2a17d2144c615173d09c61b88e6a84d320fc4bb426790ce2f0212dc331051108ee5e4916114b10896440878b1c79087e5be8bed042a428a0fdc20100cd07c60f3871d0ed224e20bdc8d119f9051e5e88bcd1776245c6ef8bd6823728fc5e38bd50c1e2e92087c87f10fa105471e40f98d5a1ccc44c40f78d4a345c608844913f5015603387971cb9011e07b83bd0096356c07c817b008e0154023817b01ee36440d4804b077a1cd41338227003643a202ac96520aa13c415e8537060e019a023c0f70096356c4b280f71b22012c1de811b01b2356c07c805502f606a4087804709aa006c7179055028e0dbc0fd80670b0608920bdc17b01f2012c39a84d709e615dc03381fb060a333a0bdc08b01ee36440d483bd009605ec3a48d9f19c232ec2418f010bfd05ee07b804b1ab6301208ac23f1785043e0f8821f003103fe33880af0ce9015607f80f700960ef408d80d901f2096c0bd8d910352134c00d82ff083a356c0878d0b08de015477a92ba821f03dc6c8804b077a046c06c80f904b605ec0d484d3003638bc17f84ad0956135420e8115116a231c424810f06a220ea087c04b077a03dc08d80d901f2096c0bd8d5b1b2206a4269801b05fe107408a88c7095a12a413882eb05c61d9495d40ff80960ef407b811b01b203e412d817b083a356c07f806703f635c491b8837060a49ac667873504760bac1718801199e1d2495d40ff897e13c427687470aee03fc29c8882820f150431d40f9877a03740d78dd881ef0ef41ad80fb09b6037408784e101ee15ec2c0809d088e11ea07bc04b077a041c1ad80f909b60374087826909c21d243a3874101ee1bfc89b88450896199c7294269883a096c1ee929503f609a40338485097e0dcc8f084d312cd13864b2810689b7041c3a483bd1d7e37621adc1070e920ef4025835b1d7e4162006c0af00190d6e08387490e821d1c07b83bd0096065c0d481991bb2037423d806506b6138426d8c051c7a44dc37fc74b251e16262e5827489b70664932435b832e11ec3a4835b252a12fc276858118090d6e0cb847b03321d243a0802106b630121b8c58f0b1a2ea21adc58109da1624346425b83e20c9c20e9236820f03dc1de804b020e022407d836f04b60084875425b877a041c0d48dd901ba03dc07d804b06de022482a8197028e07ec1aa80671a82160429c853b110608966028d3104431d2c6b981b78b9209d2083c3bd020e376412d81b5196e3012083c0f7077a012c06c80dd021e088494a81b709e2134c04e810705fe08920dbd295097e46c4033830506e103de1de804b0e6a482c11380f7013a135c1ad84f309e2036494a855d098206dc68b810681ef1cd41de804b241603dc0cb81a90102376426a80dd09e613c429b847ba36237440334227844e0bfc13b437186ea09dc242837104750dd6045808705fe09dc685848486b70ef40258dd909e613c40d78537236248140334275931e2ee2110c10703e2088413a425b877a)))) (q (q (ReplayFast.packedGroup 6 0x304c38a87a91442289c50f8cb1143a33543a88caf207621c401886ef1bca309a065c5991aea2e42061c36712e628a46098d8117fd00663bd8613080a1a9c06181050a221d4c3a680cb0031069e75a8b148033006411680af1c9e20cc0ec81f903e64c62065c1050e9a030c3c38d7b15fe1a9c0d38665019620c472781c90e4e359c26e8700820b030c3c38d7b080a1a9c08282910eca3e0c28080890cc207bc8c8450180324904727429181861f2c6468018820b0a4442940c3818601fc04040c38f0e35ec2d0933f15fe04ec30986090e9a1e0c3bd84050f0a1d9c353813b1af616843028665015e190c2808833108e23d406d80c31bee041247acfb11806167c2e58b6117fe2e3c47a8b788b3f2dfc5a88ba70586167a601cb5317722dac5c088f5885e167e1fc8d2c8a03005c05785a11076300c9c244058aea02bc47a8405180a19943308aff027a1e1c6bd80170b3e1e0c32185011f61167e2cf92af0c11167e86f91e31b7d14063b385130ea60c041f883ef08523592202caff027a10146ed8e2a880b2bfc09e859f06021e1c3c18c4d0a0202042ce816f0b421012280cc4d258214443058165028a019c280808086030cc41804ee7836a1a3276fc0170f9635522d4c827104621bc2d486c29c0f1504244848702d60aec0334d57905e20dc1be81d51f71339606e8d568bbb1304040451785be472a209c5dd148500de7f5803700262f0a01bc3c11fd62f9c0848acb1dbe2ddc67283111c222fec433803708261ba442f838517ba1c345d9869903ce165441689c5160a32fc8bf82f8806f234c01b42f98e2608544a2896f13f2290412881830a2e13c417c4d438cc646821fac4071a860fd48e5848e99cb339439e8f0b006d33961e08e1117f62ecc3298edf16ee3fac5f38b5f008e2f7434c8bef0cc62fe47038995064a101c64c85e31dce083c6728efc9c0f0c642178e0717653bf62038e3f1a160522773c791171a10642c78ba09dbf343c01b4b058622079c5824ed9888a1222769c73110bd3b2e41f907e9d8f0ebc7004e05918a380a133c57504ce38145f9426784ce1e540c7c8af21ae288c2228541031d099e1338bf485d30ba411c4ec1877e0d0275fc42f1eed389e18482b31c4d27964f28b2e9d6b00e458c4eaf8f9e1f4400b4c959176325267fcb3b0ca62d2a31ac6351979230e59d858f166d0d963a1836490af2dac2ca8b6c85870b0c5d3478d9c521e544e244218112021c3f043658f1a230c1b28881084233fa07ec44f0915010e07e80428f2b2e2c4358bc08cff19fc5d343658f1a1e541b2877d10ad33066608b2496b720fc5ad83111fe1215e3d18c728f1b230c43e887f0f1a2d3c461847110bd1e364618cbd10fd14f65d78653177d092e1258bbc86cb230c39b878d06ca14f4417885708e221fa29ec78d0e6e230c29e436591861cdc7ba878d11861cdc40f8d7d06c934f641e88bb215133262278016954706d446a848e8d0b1ce469e41698646112c422837902d20ccc8ed8235039243020b4c84508963324191830313c218b455184870d0a05a499e879d1abe41ba756c303089a123256cc81908f220523c4c5410b3a1e2250bc615166d0abe1958485142e0abc1f44a178656026c16d83e88c5b0c0c9074555908a3574272862c89471ab42aa446f88de1c02193c32709450ede1db8a16912308541f141079102041c43f4425884a2242331c8c7083a3b0c3318ef50f162b62316c667002d0ad681682b50b3a18b2755c513010139ae35b8dae8987130c03343bb8e7a2a8441788331cd6015421283ba945b23143168a2d084a1e5a752c3b5233d3a7643e8f2910fd0ca6193832901013a3e06e8e8e946738f45194e8f87420d6273fc0db010139ae3cc8ea68667199c19944a78b46129a72fc0e106b139762b480fe877320bc41983b889470c94194915d094602021ddc3bb236d3966353877b1e45394e244848f05be026a56cc16f076a0c7c8538ad8895f0084257915c80ab1cf402a43338cd2005a180c333010109ce2b28199002d0826114872f190646d40cb894b23ba1ac4114872f0e0a45f400b83010aa209cc2718209103139464678a849c9b337c2b1875e8f7b1eec3de8016987730ec437429d8e1e1eac14e87f09c8f1a6434e821a9a970e146a544b591ba12d461f4d4b862231dc6a58c429c7f0c941f746398c7205ca543c319150e39fa29ac75f0ac61d8a234c75f0eca14d428a40df907211a41da84750782037c1f54e2f874a33ba648c4511f25273e1e08cb8802340b400882b4922f1ea480941f5908207d2448ce4710fd139e2ba80bb1d3a15d431c80830176231c7658a230a8210348df8429088a10fc1df863b02d6123c18584e70b1e22445eb8bd1122e2d5c5b787a906223a0444a8a4312621a645e78c911795224605d85d70176163c2ba86390106231c7658a230a8210348df8429088a10fc1df863b02d6123c18584e7139e2ca458a8b17165e1ea418888670c8e22445218b271262324434c8b22939f15d431c88c719c1139e5e685d709cd063e8c988c7031d1e261f589cf02ca019a085c40d0216288c46385bf0f1246fa660c5cd173919f6188867c989b41c462680808b3f167c6604e2b852a3962712c7b50862223270dc611187639da70bc8d51ef937a634f8f449bbf113400b4dd78ed2450a6c2d1df0eba) (q (ReplayFast.packedGroup 6 0x3ce44378a2f195e0af40a380bb0b3d0af65d985ff1771051e7408a2f195e17240a3422d860235120d3cb5500722e0a022cfb3008904ee01b8b28808b1e0c00c822d22c2045c3bd87670276069c1b387670ef6006408b8783045a458409d81a7008a1cf44698f0b0dd20e0c01a82bd07722db45b4848116e50ee6188845d07722e545d784818c2a1ea42fa445d967636245df43b99fba290c5208da319aa450c0d2436797da2d945e48b4b16fa2e9c30a8311070a21bc0aa8c42857b2d547c682bd16a1069e6008b6317d62dec5a48ac5077104ee214822d022e1cf422e81a7058604ec7858c1e834f1e1435391931d3612041b3883a8277117439e8429045a045c3bd813b09020b0c7bc88d310be29ec0d385cd25c112064198aff0f0a1a9c8c98e9b07d63d0409c85dc82771cf43c1877b0ece1a9c533885508ea234c0f6813b1d360d9c6a2445d822e006457f87830d4e117209dc13b170911764188e2d20321cf42d18f410982020406084058e7a299c42a848108ea234c31c43b986220e14448436789a20c0217bca0f002d0b2e45d883d1f5a229445487cf199108b645d822c854b3d7c22e8670845b20f47cb42198e7a3aa20f7c83d117206c422c84570ce106c645c883d1dca229c3e88332822f045c39e8976822f20cc3c38aff0f0a1dec1da90451066059c1dc91b11bee04144698f78820b123c28b8488808b3d6c08d8d4e806b00dc44d40198032011408b8045006a036e1da8eb080ff10a4244405d89062f5a01ac01900ba01fc55887670ef61e0c0578405003201fc01a80db020a04ee971813b17262e9c5978b4b16ca0e440688f1a82774c242eb81a6820b3b0401a40db970a2d5c5ea8b211732034478d83831d6101fe02e80350ef6101403f8feb015e48ba03fc05d006a1e0c3c387852042036c03f8bfd107e34aa03fc0af00fe0a1c5ff407f8ece1e0c20280af0196006451c8a2f195e1e143c39021047a1b943538507171e01fc0828db916f2211c86e889d1cda3b7a082c0af1f99036e2838b6080bb212c022c019180900d605787830ef600642028aff0f0a00d4793884b157a0b2c78792590e2a212c46b80cb0ece01742148045077a4af202ec7a9111a17d4520908b19aa42f47d18c56808b1d9c0d78ddd09120bc41f98d6e806b0064202805c8033184c3bd8fe7008a0e0c30980af003200343c187871af610140658aff02961e143b386a701b62ff45678bff15122c2c5c78ba317d22ed401a87a90b1a2d848d8813b07f62d1c0af8105111629045228a4719aa37d452f87f3048a1d44018886f12061bbc37585b109963dac61f88e1099a16f44148c1b024e24420afca8305e63aca09dc71707f62d1a06dc0450c2600643c1877b080a2bfc3c38785250a02bc6bd80cb0bc6057c33c87670276036c7d5413b8f521c5451b8a2f1bea32bc3f8888b25fa15b432181b081b74e2c3b3886f0f521c5452f90bd01b618942928b511baa2da41918df725f9036e0a580db149e04ec2e58aee8277172c4ea40db972a2d4c9838cbb1bee2ce4191875a808b184c05780190f061dec33c84050196178c57f814b0ece011401e8fe70276036c5db8a6d17722bcc5da8baf1702304c38a87a91442289c50f8cb119aa37d465785490062297c784888c8277032c5d18b7f174a2e9c5348aef173a303460987a91396288466a8a5f245221ba06dc7670ef61e0c57f814b015e10143098019008a00f47f3800d0f0e35ec33c80cb0f0a16342e58bfd17fe2a245858b8f17d200d43d48b61036646c406d81051116290c5208a45138233546fa803114be30fc4ad89af0276012426685c725fa039c06e83b3023104ee3f887f70e2e0bda082cb0b151202bc5ff86430cba196c838890b0b8a28bc657857316f20c8c1ce829081b7084c10c8b4716f207fc93540458c261dec0228fe6818704ec04040458032184c022928517d1011600c87830ef602bc3098679080a178c57f814b0ece01145d18b7f174a2e9c5348aef181a304c3d48a211396335470e8a5f2451011630980af0f0610140658aff02961d9c0228a6515d62e3c5c88b9318261c543d48a21144e287c6588cd51bea1d44657887100621fcc3778c27054a40ec3f440458ece1dec3c18aff0296178c05784050c260064061800d0f0e35ec33c80cb0f0a041406d8bff1826288466a8871217a0fcc0228b6481b71d9c3bd87830bc602bc20280cb0cf2184c00c810515fe052c061800d0f0e35ec3c287a903de22345218a4111de33546098871217a0fcc5b0804586460e746fb8c7f06b2011406d8eab1c3d07be30980af00321d9c3bd87830bc610140658679020a1ea457f814b018600343c38d7b0f0a07bc1168a2f195e222c3219071006a2d84191839d23620a4663f8e7f06b108b643890bd07e62d841918e8f25f907be21884330f52304c38a8a271962272c6fa87510a920254377803f13b504166008ad3161e2ff45628c130e2a289c50f8cb11bea32bc2a4888d150610cc4ed40c3819604140f78c0116f64d1c18c80c283df07bc56b8bff06e62a445be8c130e2a0c645108a27018633543a8842d0856171448587ab1396151c37741ef83de2de418c842f018507be3d48c130e2a28845138a1f143a32c466a8751195e024c81d803114be1bbc613857314c21fa2082c0cb14ca2bac5c78b911726) (ReplayFast.packedGroup 6 0x3462170c8670f5e195c658428986660bda10cc5d7027507be1448bc082ab1864481405f8432017a074c7ad14a9017e45c8363107a344c2a485a106661f443ea8e2904ce0bac4518155015e3aa442c8c7d192a1c341c181ef031e0c1c3ad805f1232271448d8b9f129225bc4b18dcb17622d747ae87d901d21d9c43f841f146503a648c8c551266243436288b303ce1fbc59d8b13025a03a448841ef8a92168419987d5117220f442c8ea90e1a31f41b18d130fa2099c17382e105d61f1c45186690f4e02bc44392a30f360c3c02f81ee861f01347148675061e0c0497b835100c606cc6da43518292213c1f68581097e0fcc239869509da183426483511232246c3a88a2f10ea369a33ac3e907e2102c0a4801d0c7b03046c545a18a9222e441e82cb10b233f470185a1115107be0f78bb08b434c342bd8c4a85db0bb499145499bfa22e441e85a10a923a1c8dc8dde8b4319d42d08ea90e8622e441e885907061c3442981b10eb6055471492a316862d740f386c513ea32fc6428bf283df099c2d08ea90e861c340aa80af16ba2f049518e290b2a246c4f5925f0d8906c645388a508ae0cca0aac15503622f6a0aac0af177a07bc6fe8b59117210a4222844d0896113c230833316e2005c1658155100e1f4c35181b51c522c8c5d6838720bd0556368844d06660b2c222875b089610a40578bbd03de37f45ac88b9107a38645f092a307f2216463e8f130c1a21d40aa863c8da311342278017066615fc9868e1083df099c43581ef0bb91a8e0578bbd0b2a2eb22ffc32b18c23d822c8c88703d90dbe6e9901282f7159c3f0408da4e22fc404683b51eca2b52046cb9f10da49c45f8808d00262f042c7861504ce38a456a8b5d0b222fd46358bcf0fba2c9c06886a302f61b44189836f04fa2dd42ff88f48d4720f446886a30666266a2c8d27117e22b544438591179e1d0c9388bf1173e2b5446885d71b52217a2c8d27117e22b543ee88d90b211f769388bf1195a2b522c8d27117e2023456a88d10ece01343a185870b2238e440a8e710fc1173e46a830b0b0e44ca2a8c6191dd9138e19983ad8b0e4cf205fc57f017d0dbe1888ce7142102362a8808d17e22b5439590b6816722f471983331149023693b8ad506de1d9c46a808d061602ca046c86d011a2dd41d684e315aa1efc5fa92470b9e2d0c4ad814f17b5173e0d68ad511aa1e9c50f8caf0ae6222c5c586430d2606b446a880b0b0a2b02271c36f15aa1d9c7218bcf11aa3e3a1d7c669135d0eb656a876706de265493b436f8e5a2b52046cad50ece1cb45d8808d01120dbc4ca85ce86df2b54046857d09ae0eb43968ec7239d02362718bb1075a2b543968847138e1abc26a8d1f011a1efc93990910fba2f3c0f6875b0656114c1bd83af06dd1f7629b87dd0099271e2a883a701c6138c423844706f51f7646783af1da5173e5e785cf17e115465d88b270aa22b545938bb11a12174c5f844e397622b5439684e309ae13543ee8b270ba62fc468488198aa22ec23eec84701f61f7433d44e3875a138c07d804d164e2ec456a872d14c615462e88bce89c72b543968d95075a211c3e187051a3e08c433d8017009a15f427943ad97622b543b384e3075a2fc41d585d3164d138e114917d02721cb464191b5032e005c3e182df0aa22c0c2718818817f22fc05f499591aa1f0c7f08994935f113c8ed49958f86005c181881692b72ec447a919517e123d647a8cad2545111e2238449002d0876191821c91eb23d45ba8b2716860e5c5f892c7254523d65a1838b164d23be46a91b10912121c0d9830900cd22de19988aa83231cb42be8814817302e40c8801c817302e40c8814881fb06b407e489d9a521ecc78641a392960de20bbc1770345226e1c483110305225e1888389080228f41ee48938bc20adc7c14891836a23543ab48539172380a19ac3a90669004646280108eb71d6c5bf47e987523802080c197020105ee707817a8eb73b243ad47959b8627d207cc13901f11d6e5c285bb02f51d3632d8cf28ce31c5c62188291b5d05ee4f3817b0e7a3c2c76a46398e6e32222ffc8b7112505ee4f38b8916fe004c2ff8639172222ec41e8d05192a0d8c0bd910c8c733b546388b8a8bff2e0c2c78b931d062e4c5c38699078232b45c689950e1e1ea45c88cb9118e151c7828ce116ce11844768b348b4320f445c8c5283c307842d085228bef06d41d3848c8bbb17dc63885dd0f2917de5c880cb015e2b222fac26b15e2310207bc72901ee41e22eec0af24f116f618b80cd069116864118827105636ca25ac66f0d8a1b0c0f084b48b3f1abc358929482ff05fc0c292e68b3342f479285288adb23044804555840213146fb4549915e3c722a3c3651a850c3692d830c8a2f20a457d429d8d320a72280c195112d13764348e2489a30c8c747448386563242197c5f7193d04e661280e3865a038a040c139010104fe09f808081af035c04040d981b202020a2c145010102d605a80808183030404040b7816e0202071c32f010102f605e8080813f027c040401f803e038a072c01f01c9052600f8148803b00740a44101803a0402240cb1b163e3e74596445d942e2cea1dcc08b010e03fc73d43679182051e7af8554822f00643c1877b0ece045c022846d028d0af601b89c6828f046c39f83bf0dfe4584740885b1082))) (q (q (ReplayFast.packedGroup 6 0x1d843ae827b105e36ec1e74071855624ec038405d80ba03e466a83f9061a2f247ce8ba6861b017466a886d00be16b202ec05d01f202bc5f18cd5217a1da43ee8bfa80bb0fe407c805d0c8208ec02f80af19aa2194436811b10e5017607c8cd510ca0fe4436883d04761cfc542887311a601720fac075026103e66818cd507f20c4c19b81f5002620fc22e80f9061a3e6c5e586a5217a1d9c61481db069638b443c430d88ba33549ad84bf11a2335422e935b097e07d400983f910da1274356830c897f21b496e8de2893b0c4c1fc8d0303ea004c07c8cd526b6127422e883f07f221b41e390bd061a1d9c3db84be81f311740fa8013107e221c66a83f910da0f1c5cc90bd0ece03e49ad830d17421ab43db88d10e5612fe449875e81f3335443283f910e6183485e87671dde188453480130072340c1898337078e2e6c39286a50dba076c710834b07063b2c4688ba125e629740eb930911d207cc49180f9013e03541c38b68893b1cac399813b03422d1222ec61303eb335431885bb0072340c66a83f90626117424e8b97177a2efc31888d30c722c7c25f81a116da07d459d463991a629c45cb88651e0a3c2c5b6873704e2162c5e1463190da16b608d8de2893b11746818cd510ca0fe419b83c70b5a2e6c3188737093a2da475f8b991e162c6c1c38c85173e076c72c4631910e21b4439930908da046a2d6ccd507f23e7222eccd507f211745ce8f9d177d117643283f9062608fc34c89c508ba2e5c5e185ad11b2230a2d6cd031a02079c38985ad0695117666a858f1742378c468858f12fa340c43283f910da0c4c19b83c70236179c1e888d9085217f422e87d91c420e4458d43738d5a0fb201cc03915dd0a1e0da8dd8807333546f18d030c3a185457c8af706e618c45858013107e0a1c0688adb0d7a2bf431c83f700711af668186bd15be2a5c1c28ae70e620cd2143c01300da01ac0348053009e01441fc8313068e0d2c1c1828715b63ac441081e715be1af63998f0a850f0e441438ade80e31af4038490d8c320f7247bc30311aa06d4551848d0b3a47a247ac06500c218fa295cc3f0a4214ac7a485b491732ee405788b90fd62ffa45cc0af050e08ea454d005002d21de11d8b4b07262ffa3eac72300191ade0a18c348cff1cbc0064663892a13fa307cca90ff51526393800c8a8f1a7418ec31d1235129e783887c884b211c674939106f50fd62238fb687771a6c0968f030cde13e460d424b8bae27920a0c549028108b613a824b0a7a194c110c23f178d045606d823b076a088446985bb0c1e343c68980130a8e09c41fa86d10e9609d43ad822d049614f43298115178d08b64d88319047610bc13a822d07762f845f584ed11ed0eee18c870d1b7210645218a411c26270404b8cd5135633b44b383bb15fa2ef45ec85c50c2a17ac3d48ea31bd204b446d43bb847e1da490e8e1c845b173409d422181b608b4398801307760882202ce1d187628bc4c885eb0ed238745178caf146a26dc445888f05ae1ebc0be8c1b134e101428e84b709fd101651585b5014619ba1ddc41d118e198c2128106844308b439880db044108b606d822d12ee20fc110422d876a30dc463854681bf404c5d840db808a1adc43b40458aea037c353873d076a31fc06d80450dba1b6c10084c509820c9c8d8867f00cd037e451883f0d4e0eec39e87d50eb6202c2538aff1e821304116808110aa3ac406f84048fab1f5470148a38e7a0114405485b9a9a450a405c6a71015214e2c084c509e9213e74c8b949033159c2ae84f29017202c36e43bb96121cf41dd857518e61a9c61987831017294436d8e4d0ec51fbe6378e5287770eec5168f788ac71a9c619878315c21b6c66f84c50982022c80485628fbb1d0c4688a848de71bcc2a740b1864602c419446f395d228d211dc23b1e6519fe73f83d8856b06b4560423b91a616ec5f6881917c61a643ee874317f62fd43798b651a0e2df415a8c010ed234141da883317720fd43ad80cb0632004c5d3867f179208ec30a891b146a21d44f583f3211e33d21facd0510660ed4506840707ea083c1ec8e3f036a03820c9c19300391bce3ee874317ea31c46878b7d17f620645f185bb17da2d2c60086f3109d1f762dd8bed0c1e0cd45b286e50fde0f1c40587dd109f300419b92511033234c4f4480b80362fd23f7c7ef180231c45fa47ef8eb62df45a583370faa27a45f186f317f61f763a18e508fb33c2c1e081b5091a122490d82b900ce05c40b6869509d216da3eac8d303d9158e3af87630ac61452229c6150ca61db21b7c36f0ff111461f4845308a2005a3e3ce710f5b380c82a47778116021c33b46d18aea458235bcb9f18ba1cf47858bce8b4316842a48bf51176380a2d0cbef0a92168485a8b270a922fbc2d0805f103119d61da8d308a9348fc41f85490cea1a8e1e0885a8ceb28ec5e7923f107e334c2a4c5490e6248fa2a4c54917ea20f402f8bcf176217444e78b2684c309846938b268b4323245f6454997de1cf4951873117e648fc5fa805f179e1cc45f2874916861cf45ed80af1782153c51a8e1318ee42945ae44ed958a2faa00dc8c5003512fe1fc8a1088e71c9474943ed8f6e1d7a1a8c35107ca18143048561002d0d460a18c64861f112c1d381b50bee122415c809b1d8a373a183c0d500121dda17bc9170d6e) (ReplayFast.packedGroup 6 0x2d1a226c70d0a8a017466a90bd001a1132218c0a719aa42f4155886507f221cc296870d0056017401c8d0306260e54067884d13aa289c7ea875108660264784843100e21de454f872f1e8d11360538cd5217a0aac43283f910e614b401580391a0621b41898481072a1764067884d155e2e5c7848fd4801b1d9c3ea800d132e0232186c57f11aa335443283f9217a21cc3b3860d102a15a43454307836a031c55142a38616111c24385ce818f15fc4cc881d13ee16743ff40a79a060c4c1fc834b00520a8401c8cd510ca42f4439852d02b2029c35c84971a060c4c1fc834b19aa219443985b1018d0a1e1c9802507120c32063cd0306260fe41a5886512fa335485e82a307a6028c7e0817d085221cc0ac82871c4221b41e380c707260e241ca802501aa247449481310bc6329c183830d96de22449b643079636046c0fac30b021b23542fb40c780ba2e8a053cd0306260fe41a58cd510ca21cc0ac80291c42031c2d580a703ea043406a41f599aa21941fc8873217a14b405f803912fa0c4c48e8923125223a42dc82a31f822f8c1e984330bce04c2063cd0306260fe41a58cd510ca21cc0ac90bd0a5a00a4710805d007227140fa8395018e2b3c5ef8d83140907d64328313138a335485e808d1a060fe41a5887302b214b414380291c420a8405f805d007225f419b81f517be2afc5f1849707264cc41518fc1004a2a9c1e98bd901461a8434f88e311ce24bc4918955061a3e7406a41f599aa21941fc887302b242f42968029007225f418985b90a4623a4483892f124625541838fcb0c2a07d2143c2a107f2340c710805d17ee0e5459483130696335443280bf10da21cc1e3833719c603141c1828725b90b3e3538c288543335401c805d05422a2405f87e3174617144a6892910ca126c5ff82cf07f221cc85e897d1a060c4c005844f069616ac06681f5138a0c341e842a1859e335405f87e3217a1da44328a5d07f221cc4be844d093a2e9c005844f02a637b415081bd1f222542227c02b19aa42f43b4886507f221cc2968a5d007225f418988e9120e01c4497893d12aa27140f582a1015a113a24ec44d0056335485e876910ca0fe4439852d14ba00e44be8d030626126c2e289071252253449e82a103ea0d1c1c981eb0012113e0de937683eb3354432849b07f221cc85e897d062616ac06689c5026205f40fa444d99aa21941fc80bf10e6183485e852d0ece297401c897d1a060c4c19b8e2106960e0c1c983950052056401288e9120e240c497892312aa0c1c2d580cd138a07d4214830d15ae2fd45e492cd03ae038c6418fcf17d90c3621884331a4636b20fac5291a7607d469142cf99aa21941fc805d017e1f8c43990bd0a5a297401c897d1a060c4c2f18f9d0c3229645d38a69155e23a448389031246255400581711c420d2c1ca830682e3335443283f910e6186485e852d007225f4189830d02e10ae67df8528854321941fc831307a237b41678fbe82e301c44e240f991823eb430940bf80ba03e424e88c112fa335443283f910da0f1c05f8bf106ce2de41c38b2b02e2113423183330f9e113c3b388750c1a29fa0b8c38311820cdc0da848d09120ae4213817105421246199868e85433d7c17f8b79070a2d1a05fc0f9093a230402e8bf103822fa40a380be8383230442187c905f902fe6818c85015e017407c8bc5176a16544328313138a07045bc80bf17ee2a245678039135625f466a83f91bd20a8443a82ab0ede1b5c78183d1113217aa150c0f900ba02bc52c40f9893a230405f80af007226ac4be8d0319aa21941fc83130b36325c64280f9066612446ae8e150c2620bc2d68acb17862ddc5f38bb31bd216544e281c10d322f7427c87cf115610a422785291a761d9c15088831e0513e65e185951596076c4328017035a2a2c43a876705561b8436b8cdf0ec609ec1e783d3242e3c0c32884f90bd1184e46082fd09ca1f3c00b45ad9a060c4c64b886519aa297401c83f910e642f42968eb900b6275c24e8679015e16b431485bb8b962ea22d6c86519aa29741fc8873217a14b401c8d030626325c75c890712aa23a4491834700ba25f47ce830702124bf2248c3f910ca3354057849081f30fe44328cd5015e03e4248c1ef10e503e60458d0307f20c4c4328cd5093a166c1a388c10fa23eb441788730b6202fc057897d19aa21941fc8313217a1d9c07c8cdf09222e843b48b9a8b3723041c18393072a0094439859b0666113417f848d036a2c9c7af936c8b3718344608d5d14fe4db2271c1710aba1a4205fccd5217a1d9c05f44bf9d5a0cca243c48724363772235c69917590ebe5678a8918390bf645388a5089a0cca05fc49d015e017401c897d1a06335443283f906260f1c05f846b17e202345e08ac715022f6c17e8fa910ea32145a186170c3207a4481830d0f1a1cbc1d7899488d7127445e897d0f72113c1d688b6889f10a42268529066609ec81f88a4817f127445e805d1a060fe419b80bf03b6388425f82fd917a2fc417e8395036a2c9a17ecbf107260e241ca802516ea2c9c2258756817f127445e82fd089e113400b8333017e15fc235869285fb127445e84e313c2382c45587c525660bf469786dc85fb22f40d682fc89c7138c24e44bf8d4e1ee43af8a510e76413a24ec0af08bb3354318430d8bce166c0de8dec81f3)) (q (ReplayFast.packedGroup 6 0x8ec41087b715c600cc58786ad018608340e68945135600e457583ef1846048427b875f1dee07d409e884315ee45845888af30b2a194c2f741f59dee04f45a641cd83ce024c047824f07260e445858cad15b5030e028805300d201ac036804f034208ec41087b702f200cc5878ae30d5a08f42f0870503b220c441f8843108e1d7c6118b0b16223a143b3877f1dee4534254871f10c2371406180cf0c1a0d44575417995c61ab411e806d00d601a4029804f00a2076c52881f51042081c1058179039a072415f824307da2c1a121c033161e06843568093012a1da438e81e3161620fc381837f0f4e1f343fa8017141201746858aea84771dec1b941f5847a294457181a103ea08ec0dc8b0684772b8c11e8a5103ea076c0198b0f03421ab4049809503c62c2c41f8f4108e63cfc0e687670e060dfc3d387c90f9a01c400b87f71412335402e8ecf15d60fcc68541f583b61b641b98b0703c62c2c11e81f5015e01120fac6ad0ebe1d8c3e58cde83c70e4c39081f5153100ce0d081e315fa15dc4638033161507d665182d4806700cc25d41e38342078c585883f1fb631c41e08aef15f2175c56d41e383c62c1c38e86b9047a024c04a81f5047621345138df512921fec6e58767190d08ee1cb838d07262b6c5738ae319ca107477a41f58d721ab411e88cd03ea0e0c1cb838d07262b6c5738ae319ca0c8c423841d18563cec41d8357065e083c31d85330ec507d642581e3160e1c7435c81a10d5a08f4049808f109a289c6fa8949155a372c16a82570f4e10740ed820d0e064e646a041e38342232c35687b70efa1d7440a852f197a12b20ebcaf3037b172457741a18df61cc458541718f4e2ab20aac6fb161504c655b9013156504363538ea6819f01bc1c98242817f0c8c82840ad835a1a243de928c814f0ecc5514099851a0fba048c6b30a26075c9978d7a80eb2e9c8b58071847611b4799406f80ba02fc0068bff00de340c1fc831310ee0d1c0538b4b1eaa3ea401582a10072335443290bd09f621ca037c099012208f405f800d014e00ac01c897d19aa21941fc8313078e2f5c65390bd10e60aac29688e900e224bc4e2806f00ea00240de8c92813302fc150800d17f60c2c02e8bff066e235404c8383072a4b3459781f5088e1d1c1834099817e0a840068bfb014e076c68183f906260d1c1858747199e280c5974091817e0a840068bfb00ba2ffc4be8d0319aa21941fc8313066e21cc55a81531d722f5c1e88395259a10a40fa8b2e80df335443283f910e6029c4be85291a7606f42f38074801b0a84037800d014e00ac01c897d19aa21941fc90bd10e60aac2968091013214a40de8ff319aa42f443283f910e614b405382ab005600e4481805d159e0c4c038817100ea271204cc0a70056335485e886507f221cc29682ab00720034037809111d225e4491805d0212340c189842f013201c41cd8347138a16ac737409180ba0a845fb897d1a0621941fc886d06260cdc1e3814b0c46054c75c8bd307a20e0c46a81b5085231d2037c00d014e076c02e897d1a06335443283f9062621cc067806f0c4618640a98eb908620f44012842906160a1c0868bbb0cfe333a037ccd5217a21941fc88730a5a029c155802b007225f418988e9120e24bc4aa81a1012208f403889c500de055403a8009037a0f3c1e98433026101d60538cd5217a0aac43283f910e614b401c802b120e2554474892f12fa0c4c7e580ad026201d40be82b880df21941e3800300de001455d8ca71d3d0686053802b19aa42f443283f910e614b4155803911d224bc47f80cf001a25f4189867911aa06d42188071138a00943ab84290a5234ec0de80ad0bce2754098806f1e95033e66a90bd10ca0fe4439852d014e00ac15080390626002c067849b00e249bc4e240cf85422e82006c2a100ba00345fb8acb1652002c0aa85d9019d0036006845d0bc6068466a886507f2003443981e30c3a176459041e39636033e66a90bd10ca0fe4439852d014e0aac01580391a060c4c1ca80cf0bb627520d0ccd500ba00345e98f9b1745003605382a100ba00e443283f906260c34226800d165633540ed81e717be340c0d083910a36033c0f182a310ea185c5e28bf10ef60b3a151c767089d078e0f38bdf03c62b3c33c802b03b6335453782a313aa125c43a42a39bd22fa47b68bf0801b01742268b2b001a21b419b83c7168e0a8c5bc838709010a8e46a83a5054512061fc831300ba11346818b2b068e03445d1444f9f0a2fc2226c00d1a06335443283f910da0f1c4398431089e3ae4226444f91aa0cdc1c1936d05460092226c865062600e4053802b19aa0fe443990bd0a5a01c44e282ab120e255433c897d1a060d1c2d589d502aa179c0028fca8863029c66a90bd055621941fc88730a5a00ac15080391a061132186c679014e00ac15080391a06335443283f9061a42f4439852d055610c4226cfa907263ae424b443180ba10c454d8b1302aa19fc58f4155814e335485e82ab10ca0fe4439852d005600e40b881548863029c66a90bd055621941fc88730a5a00ac01c8d0306260e542ec80cf08622754481807302e10c3602e8fb500ba029c0f3873917bd003646a857f061a113402e8089014e00ac150803919aa21941fc90bd10e61d9c29682ab001a2f1430c8bf1092e1ef40f3881b0616) (ReplayFast.packedGroup 6 0x1e3c788400380062b5c7c488bb1f12000c56b883d012a2152001cf89007e075c55b85950076194c2e389c30ea2270452189bf135633544338073000e00140018a4b007a2aec0618acb06ca2b4c30885e90bd604c473b88730eea1dcc0a889348263075c55b8595007600fc32985c71382290c4e18751007a2aec0618acb06ca2b4c4df89ab19aa292c129403d807e075c55b85950076194c2e389c1148604c40eb8ac7007a025437287a70f522b2c46781fd157e1c4c1b18a9e83fb233c3538117149220542bf8cdf0eb900f60eb8ab70b2a0254372803d0076292c01f81fd159e082c56982430b8e26fc4e18cd513561d4468d86ed0dde2afc34b87a7158e045c1278ad70f522b2c1298abb119e3e3a129c01910c6184473b88730bd217ac156852102a2125a127c86300be2aec3ae861123cd090e329864500e2017c55d420b83fa2b3c121820b158d090e1b28acb03ae2adc2ca803b007e23144578ad71d02104c48b420b83fa2b3c0eb8ab70b2a025401e803b007e15dc55f8d1b13fe255c42a85c7107a194c56b41d783ae2b3c0fec66b155d075e372801282af174454d40c3807a00fc3d490d50de102566b08acf012a1d0c5654095807e00f438680c3157e346c4ff89571ac22b3c01d81571576017c56b85750129055e01f803d0e1a030c55f8d1b0ea229144ff89571ac22b3c372803b02ae171c3228013156d055e4118595156e02bc7c38ad68187358439e8ace812b2adc2ca86530b8d015e00c86570cb221345108cd522863e7415686150b1e26ac4da88631836269c04a805702ae05442da86630bd9025600c892b0b1e26ac4da852a81271cb46b582df19b501b62e48b9680d70c8c11491d7073e474c4a5859f06b101a62ee8ac910d62f1a029c295051a04fc09a850900cd01465e183651789013e23c827704f2088c8ba40238ba22ea200cc0c303fa1bec585801915be2b6c0098af700a22c440eb8af900462c1c027870d1e15014657786fb16162bcc02f820a809f2bcc034806b00a201b4027805303fa3d1c049809509c1082e2e48af883fb006456f86fb16160d0400c8adf0df60efc58540fd8e8e161c71883330082173c18587c5002e06b407e859d0d2102ce45e80b31c661f1414441cd861607320fbc74103fe0d5c41b81f59a220ca20f1c7a7008107361de913c837b103441990d70f1221fa040c08100cd043e41988cd081a043c3c48880834306d41d287411cfa012c6ec81fd01f6214c033816d02de0dd400b857b1ce23b9a0bcc73b1a4903de09c80f682e31d0423d41698656462a0aac39d02d2357419981b50c59006600c8154811f211419190d0803300640eb8af880332bcc02f8b11011e2c3c00c801315ee01a4035805100da013c0298f4706ca2c1c3d48717012602541b7408f847a05c40478ae315e605e402f811482f306f457c408f82e22c1c0bc8afd0e7a01a4035805100da013c02980191e8e1c5c0d081db039a282c4a3808f1f662b9a0e6cb07012602543fd87f90ece3e142d041a182e22c1c0bc8afd0e7a0cdc034806b00a201b4027805300323d1c38b823d012602540d0894714161fec3fc87670b421ea458880af1015068604782d515ce0e0c12a417980d201ac028806d009e014c00c8f470e2e024c04a81e70ed233d44a987fa811f01a4035805100da013c02980191e8e024c04783851bd505c66568adb01872bcc2e68aee803301b4035806900a6013c028801910f500e60fb82028033068400c826902a900ce41f8cd0803300cc587809300da01ac0348053009e025402880c3160e006441087690e3a1fec0198b0f15c6030c583805100a601a4035806d009e006441081e703c62c2c41f871d03421ab4049808f141628244a3803911fa094c5758383070a0834573837f088e2ae200cc17903421ab410581cd02e22c2c00c86dd03ea0acc57f870308163e0a0b8c0c3160e2b8c0d086ad02e1082e0618b0702f22b8c0d086ad0126025441f86dd16161d9c1c987210c1e2a620e6c0c3160e2b8c0d086ad039a0064585817187261c8454c8243144e08346fa81710e0500660618b0702f200cc58781a10d5a024c04a820b0dba1e9c3b3801915ee1fdc5048cd51cee334c57c42438126023c1c98a72841705e40d086ad0dba00645a68764839b068435681f5039a1c0a0fac17903421ab412f41cd8d5a06843398179047a074411981cd051a1f7c0fa87cb0e9e414c371813f026a130a0fac6ad0e0207d457f8081026a136400b41f58dc61d742508531028a45320e6c1d114260a5a061c17901863db457e40c383ea030c571823d0d72073441f8b0b0e3e0e4c0a78ca31b9507360d086ad047a178433981d1046600cc58781a10bc208340e6894500722bac4a48a27087e1f7c0a78b0b0aea0ea44688cef040f3c8405c41f582f22b8c036806b00d2014c02780511eda20840d08033161e0fcc0fa85e1041a07344a48a27128a33540a78b0b0aea2bdc7ce8aee829f0e4c0a741f583ce082a061c7b715c600cc58781a10d5a01b4035806900a6013c028823b1042079c0fa80c307e6081c0e6820d0bc2082e41f884716162b9c38f8cb4840f251401c8aeb081631120fac05100a601a4035806d009e068411d882100662c3c41987ed0bc2308c254820d06020734575806f1289030e028805300d201ac036804f0342))))) (q (q (q (ReplayFast.packedGroup 6 0x2d02240cbbf00e22e745d785cd164a3c2c1e08beb0a7a29f439e8f65006a11e60fe8bd888e720f422ec3b508da3d9408a444f97ba0d945f0444d853e09a2218c8cf0e86161c29b8e690ace1eb2211cb41047e2cfa1d7d2cf212d08b613a8653045a2f0a00cc019075d0eee00c8ea08007000c00c83ba883b006491440158006006400a40e98006006407444158032000c25a42f980060be2209c0030032351a202c019000617d2201c0191001071e0018019038d0896001801904490fb6001801918b50f4e00c85c487a3000c2cb439b803230f21cbc0190b150dfe0018e6486eb006400188b286e70064201436f8032000c48a43558006006478143518006360a1a7c01900061f9a1a0c00300323a2a197c019130d0c8600c8f68861b000c2f243078006145a16fc01915a10b6e001801913bd0b560018f4a859f000c33742b98032000c78442b380322752156c0030add003e001800e8557000c46e42a780062382152c00311b50a8e001801918350a860018019121d0a7e00c800312150a6e001801911d50a5e0018019120901ee001801900f50a4600c88e885130064483405b8032016a143c019120509de00c8c3e84d3006447f425f80323d0a12dc0030032262a0abc83f002500462ba884104be096c5bd80110e7a158c5ba40119082096c5bd836516d620f40388b6d0ca620fc12f875b02ae290442b8ff116e21a6431b884104b62dec1348b6f00222dd2134c84113922daa12fc84116ea210412d8b7b16d6006c4e48b6e84b720f4038886d10822dac7f88b6904b623c406d85c908da2dba12dc84116d62da42e68cad162d095e2038d0a84a7000c190410186fa04041bc424f908a1ee47af82a5116d090e0ca8e5c83df395c5c741d9a6ce2fb20cfc74709d5055e434861e82ab0ec40fb40c3917e3ab2048c329033d01fe03f888e80d346dc0334057808e0ecc02b80af00d210740ab88b50122041c43f81af02a901a60618057109601a4602419f81b20d62098c2db131901a60578047076606d446081d701960954098806914420fcc8d88cd50b0215b430688731f5504c60578e53020a055424488f526721242065c4071db1024646584151932041a02bcc0909be030c02381b50122055c0cf80650a32160409888d503b23b9c3218777013645841d9833704aa287c0658caf078e101c7d5848500ae10a44478a9480af095450f8caf144226ac66a805683b304c446a8157033e146404884df0186011c19b884b0c1a09545108a1f019633544d58caf078e3ec402bc0570322172c129419196721c845d94057a2c24a2400c827107ba21bc02b8a69109e2e5c8c281510bd5015e00c800307ba172c5368ba91766461483d815100ae0932098c157033e019404881b50186011c1d981311ca6095420380ca82630ecc0488157033e16040c88131048624042998541036a484c349806503de2b64275880704e619dc08c81d90f6e41b4706802122b907661a783550536108426a86f70dfa076406c41ef83220ecc1218157033e160448081b50d2614cc2a0806524e246f43de8809033612320c8c3b30486055c0cf8581036a1a4c480854100ca0244023884b080e122422180170ad2064440a88490e72101c1d98791040a168c6624157919a055a0cfd1b1012206d406180470766067c2c3901f026223d41928df6833f46c41d9825514423354065832518a207bc0cf8b9517522ecc5db820b9bae2eb20f7d161179230045d38bfb17c6185460c419f8b96095450f8caf22c22e945d0884f0e962e6c445888f183207bc3d384290d5a396c24282931319032e50f8caf18221fac2e582c31fba2e5a048c1b504ae082c8d88fef05de19e426f80c3008e095450f8caf185a0244065825f117239044b28182812306d412b824f008e030c26f867904160bbc8d88fef04d2005c2bd868d1af609545108cd5076631440cf825b0bf209dc26b93330f963f940488faa84ef16243a5425b84b6327c40680d8833f0c941af8119041e487c1f740919af6183400b886f0ece49c4288896b0122067c0a2860a84d346c40ba825f064a1ada12fc255143e2884065938b0032000c6168caf12fa178c1d9831911723b6c6ff842f04be433a127c1b504ae082c8d88fef09be030c1d981b5041646c412782ef0cf2011c06588b90032000c1d991b1049e0b1412a8a1f185a32bc510897d0bc64e2c18c8edb219e10bc0c1825f81ce33e400a8119120a01ec49680dd125e255448d8067038a0a7c14080a9879e0f540a880a884af212c12b927318e23eaa12bc3b30cc2199400b8243036a190c26f80c3008e212c45c886104aa288450f8cd5195e36e444587a704ae0fcc8d884071d9e44146f3854919f5095e127938a84ab095459c8a99176509562e5884d04a72cdc3908ba0849f11044fe82db0909090e0da858711ee407a0abc41d008e0ecc0da815684171604315868c83fb006400186150b1e21843b4840483af23040da84bf054d030e061838d09bd055e211887f02ab123c15d8e52826306d446a901f243223dc244833325ea066c33b40c3808e009204acd7d09d501ce0468e76807f0ca4148403d908e31e401dc7c32399000e55780030cd62b3a003c8c102aa0c3a001c00315861cc441f8cd315662aec0018ac30e6220fc35181568007000c5594005876207dc39d81ff2362) (q (ReplayFast.packedGroup 6 0x94612883f300462cec1d78bbd08fa2d540f38467178e08845dd80710022234c20484711786274c3b482e507060e441c28b1f16da05a421f91c30bed11c6128840b232608845dd88d307e611f45aa8bc108ce2f1c230807100462cec1d78bbd00221f8c239847109022b746d0872b177e0d14181823502d22db21a2c1e706220e141a28a311a061dd417c448191a6202442f44738efe16144698743103d094623e8b5504422eec0118b3b075e2ef4240848716da11cc3b382510852352c2354251890e12041108bbb119e2f042398ef70366204c011801120b6122c178880f04a217845df4473978212442398441052634da248c221177612044678bc10f7a1edc22181ad177e122c178825088e712041108bbb119e0ad4178846b04a311f45aa80231676121c5b68385062208845dd848108e60ebc5de81e708c21a6410a8251128a36cc5cb42b5a51a15fc2c282b5002d121e1108bbb0902233c103c011075233bc21f82070fbd12061108bbb08ce2f1c1d78bbd1786234c038823f1c062efa23ec22117760044689447380462cec1d78bbd0e2611ae6848bbe88cf08845dd801b17811186038826722c2006c74143c38f5e0a8a110ce97172d008e1d78bbd0022008c58f8d7f0a0e11845df874517860f0c5dd805f118a08840384023804611b45dd4461802234aa1e1cba90ba22c7c1e1844f802239ca1d7c0110c820eba218c43514990ebe1d788bb01b50fbe02f8efe85a71aac35282d2876b29446b643af80223e5a1d1c3251db90e36045808701fd0d6e5f88c7118090cb61df86fe863f066c88e4101865a040216ec20f0ec9097612e84fe85a71aa433d8d56857b1ab43e5876484bb269c15141fb908e1c0a0ecc1fb24d506f63538ae10dc106ee29f86d924d506963d48a27143e37d4657903b0fe5056e35486ab01b1055e423866c827710441f2411382b60aca085c55b17e1041e046886e80db07bc48d405d97a62ed47e68645015e2f1202ace85168e044c5bc40459052287c616838d044a0c1c77582a0802320f40ab805522c20174740883f105e01b45d58ba906b62edc083801119aa26ac085827504e21f5c2f48767176213dc022875d218e1cf40258818821732b40834011820e0f04084805500da2edc41e807100ba055c1ad883f175e2ea48b08e81002220bc5208db9111e222c3ad842917621e9c3d4813b11a2042c1f9840b10e6392451784f7132209c42f4410b906620bc72d828d191e0fac2448f21035239246b88066820f01b458e805d1756175c5ca406d80ba0154036939d17a901b602e8dc100ba015441e883f00da1ae46d2406d80ba20fc7468107107a01c40ab803500ba015408d806d0b2a004418891611d0220cc41787a9122e37243b68a4314821d9c3b8876f07e60fe42008931135637a43ad86a10bd617a495a812101b61cf436d83eb07de0f9405d86dd0982110c0e585c9013e005c53a8545126901b60ab805d00da2eea083c107107a01740dd8f79008e0452083c05d15c9015641e815700ba3a040088071108220fc1b28055104a20a418883190eb6020c5ad8b5316ae3e344458a43012e174458a88c70782453c42f870d274d01560ab883d00e201544338ba900ba01b4169405582ae09c40de88c706ca01740ab883d00e220fc41781a50f4e1684761805509ce103408584db0882041c04d816b057a123c3d483c101e733045d7405580ba20f40ab8e81002201c43ad841902ae01744638365037a06942d080f3107a3a040388841107e09743d48b9d00aa076212ec36510da2f9c34c844e80ab20fc0ab805d118e0d940de81a50b4203cc08785cd00a906f64638011107a01c4214842f037a1d6a0d2c83d02ae01747408071223e22540d280550b9a175c5d541a5907e0694116cecd17390696463815700ba2e7c079c73d1e55015646380f300aa47e443e4055918e055c02e882f034a3a74031806500a906961b288c7107e1e5c08b879902d636a42ce825d1ca503ce463805d002220fc7148ec3021e03cc1da8c87063e30aa079c46701e606946709100834b1a6477c410f88d62eba079cc491486368c1c28c43074501760ab8011107a01c441f827100ba0d946388d7704ce1684714846d022a03cc48c8b9f034a1d445938bb11e161c34087911f0a7a36bc67f410f80ba004441e8071085210bc087875a81e701741b2846d107a045463885a104ce35dc0ab801100e221041888b5b01e611845a98b5516622d7c387810f0ca6085421483ae834b0424714882d16ba32fc6c9867d03ce173459c405d8902004402e8215047a11cc41e815722c2234c038883f105e069408483c11e1606d465686e902761c3411687a905ba13a4480869311ea1ddc729809b039e12ac246921b0a6610a41eb83af0ec62f6a16ec1a5195a06d41e0805d047a11cc4698841106629dc2db818d13da1f64246813107e106960d2805d047a20f441f804d0862036c16e443191a61d0c2c38f650a6e10c42a5856508fa1a4a0d2c05d047a1204239883d02ae45844698271002201c4420883f172a2d441888385090e06944b789c50d32036c5cd4487878232b43748cdc80bb11cc0ab8011107a01c4243884f174a2d4459b80bb0eb601747fa448791a620f4038883f08da2ce45a485cd16260f0465686e9084600d2240c83d02ae234c41f848106c6) (ReplayFast.packedGroup 6 0x3c5cf44518b463f7a142c8c70509108e3ad8b8e882f01c45ff40a58d6a42ba01ac0a50069056e35586a5105e056c33d83a1092d10364538c6d18b108e63dc88b10efa363c11c88a7231e105c4178c6d1c910fde18b82a68153070c054435d8dd61bbc34f84ce86b310d483b4205880e0c941ae8359076208121bcc39d06460de21ebc16300390f4e0ca8470878340247b743bb85261a9c72d4371865611441b1c47307e10cc61d3832b08490cb60cd845e82f30c2c0bc41238b0e1ce440a408191aa22ac46f88b680a70a4c1468053002e141409180808637160465e42e988823362172c77304ed0b7e42188c10eaa139416f82fc840f210c46082070eaa139416fc7d3002d07de1d881f685af160448042cd95060a7c1e942cb8d32227420242c786162a8a156c0ef05bd0a7623983e885171a841534045844a1eac02241f5876207d20f9c1f30e524492125cb69001e09246458b6e8473116422b80170f8a1df41258c630ac208e43b0424b8efa20bc3af823987ae21fa10cc1b50742101c21f848911aa0aba0fac1ff03ea45b2103c83305f906fe1ce85850afe111c47741b786161ff20d3c6b10d5e036454940a190b63f7201ac0a106d1003e007805f093a00d201bc743119e161c656846d1c7201343e34035801e017c4368575036e06fc469846d040e00dc6878034806f017c7018980806b003c02f81a70c2a01c401a8037146a38743b48d92806f18542c789b71d2a00dc6c982190ca62c7459c8b6b03ce19f210cc1fd167217345894207859a003a0dfc011196e04520dbc0110955050611b823905d20bac500410f80220ea421f820706f60de420580b921be120c11a4037805a00a42da400f849600440078aa11ef1003e7bc8141015e06fc10c81b7034e0cb401b85c916d62ebc5368bad021e003a0dfd1a30281003e431858f0c3a153c3b4870f0de628d451b910f20c606fc04b8df5058e0c6c25b84b9001e0aac14e89a90546192427f8e1a849708640db8141015e069c431858f065a21b4125828b0fc617245b58b5305ca043c4f1428b9ef232b401b424b849608647bc8141002242cc2408bb0849717241964219836e05041968731078231720dbcc95028306dc963814082fb32bc4c8888f11160b5c2f485eb02fa153420941b782820cb443686d10c3a0b2c1458013034e09c40db824b043229041568cd513560cac43985eb07e63cc210cc32d02820b2c145824b00e221b4368888b04321ea486d90fe836f0a2c196886d036e050421f82ad855a00443ad864103d90a2e398828b02810ab60a08011055a04546cd91d70e66119403542ad822a0504547832d049721b40db414182820cb41df8dc100e2004c0d3864710da1b4430e80db022a26c44c083110496042401b8423070a0cc411f87a9042a372453c876d11160f8c3b8876f0802291c21a843707760ab4666433194fa11e2125c86d0495050624e8731077e0cb4038886d0da2187400882cb1b82050408a86ad08fa15d419884d709aa0d8c44589a30f4e1c0c234829304650d8e196849d1b8215d40d38a411ef2335401b854f1d790cc6356846f0e021c1c19881d10f4e1f2c82983711a150506436814083ef07dc6f984c523610cb61b18011065a036c1fb85f0865b0d8c196846106c610345e78481815e228a206c3630e7a10341b1873d19d63de2230c36300222a842f8436388c20d8c3988dc110da42946b9446186c61cc400981a70b1e2f2c5e68699147e37044368d730e922cf43868bd10ed223945ab8481160a2dba1b1cdc117a22f2c3b488e510da11840098bcd1ae6069c34c870f0b1e12445b7867511762d5c58283631679124651f80111a6612066e08bd10ed223945ab8491146a21d41fc848089232d5c7098c771b3e2cf2240c2f70eb511867f585f0881b2f3c1e0c011204a124217bcd3d117600441d48e4502d233bc2b490f4850b15d420682068493008c6ce808580223ff43a4805f00e231c404284290b7e4d4c3ad408586ca3814009805f08c200447fe8749118a21641c1808518e22f942d0807116862dd45ae82150509008e011801109563ce2011c575174a008c2368f3680472edc5d2876b049212045fc84a11802008c5db8be11fd60bdc5f54249974a09244698f36849308341e08481022a2d8c5a48c0104923fb436884a117c200447698c3117d613b434c821516f60de40b484291c461d6a09fc13f07d508463d8821107c512ae4678cfc89530d44363444f8092016c4d943bf877e113a250c481093b004432080da892f06247dc4491815e1ab43e487030e02135c26a8469090f0b8c6f7448180be2f545db8e1107824e8a238c08708b21b3a165c4710c860b2c2ba8e8088fb16443ad447382c602e2238cbcf1762192c3228071015e069a235c7b91c1645644524467874a04e411491ea85eb0a2413b895f11f60bd2168c39305a10fbe3d38d1c86fb0eac33d837c85cb2edc5d68bb304ea153c4fd42d18e3e079c4dd425187563762121c1a7178a16ec5cb4221991e22da0d3c02317520fbc5cb40519176017c0088ccb1336090c69e402384422eec00880231a262d52011c1a7178608845dd846b04a21d6c42581a700a22f1c1fc802316760ebc5de822117761184038834505a1069e3f1822117760044689825100e2008c0d3415f8f62057a166c0110599))) (q (q (ReplayFast.packedGroup 6 0x30405c8bdf017a2fa434c80af04862ed42ca807300ba1ee47d28b7917fa39d401190ab00a620bc5b0875d062213dc49989610bd1030e0078087018202e45ef80bd17d21a640578243176a16543dc8fa5117e008c03981ef1266258404084f708d60e348de40c18f7208e4458877d15ea363c20f8cbd081a14cc8ab40538f7242ac4178633088a28040438ccb040a014c0b08ef6817b22fc03987b9108633dc38591b901fd02e60398c0881671d1c6d84073801e22f403987b905fa22847d34073917a1ee417e882f00e6382c45b86870606030c24580b30eba39242ce841b001e02e49ac83c4817322f407e40b3917a1ee445b8e0b0cce0b7c03980af075a1dfc3a985150bf6008407e8236810f020c45e87b90ef6048a041c00f1809020600780af04862ed42ca805d00462ff473a85e880e722f41274037810a11541958845015e01cc0438037070208ac171823107d20fc431e8163029100de03980af011611541b882e71f2a0e3446080870116115419580af006e3d84173837080e70cac057845500e6020c36780b9053901ce08a800f108a0cac22a838100e620ec0ea82350df23e5419991bb157901ce0078845065611541bd83830702083404280af048602f411a81d101020fc4280819501663e543d38bf11c52116c8148a21144e33543a886eb17d601cc5e640bd908a0cac22a837b015e289436780c1017a0a641f4816302920f4c23a8e4481b7160427740bd88aa2894422832b06f60e0c04280af048601840a483d31f2a1efc951802317e6003c0648b9f002218546e2408588aa0cac4228085070202f40e9891f1a2a0b8c77880db022e08d435290b90dc212940604117810a04561958455108a415a05ec32b08aa21140428381017a074417183df0d9d02f6422832b08aa02141bd8381017a046c16087a10a7e0454512822902fa045c6b34115815e0cac22a8845017a0fc4280808102c60524060883b108a0cac08d80af08aa02041f881630292030409f808506f60e048348475237604542ff413f8d9a20ea08dc085023604fc0bec845065611541bd83810dea11d401b413f810a02f41958455108a046c13283f106f60e040578501010208d4045813e823721140428e2f023505ae00792fc823702f4195845507e22114042837b0702045408d8501027f11d47b0411b86561154422808506f6289435281170db9045622a832b108a02bc044808b010208d43e986a50dce3e5205ec32b08aa0fc40b180850f3a02f408a411786a60ed208ac84501660cac22a8381022e0454175838d1f29045e422832b08aa0fc41c080af0d56072404081951f861b7208ac845046a1efc45687231f2a15946cb917a817b003c42280b3065611541bd83ab1579021622a832b015e02141b183e8810b02bc1958455010a02e41738f95071a0214057832b08aa02e417388c1006d02e6367829900c202e2042c455065602bc041c085051e020a042d2210101020e04183330be5020e1958455015e045c861800f074e2af2040c3e907ae0fc2038c301027d014e3af80530eb9008e00780230486218c7d8406b85be302202fc18104b500de4228de0806722fc222840b061602044f78c5e8047003c0578fb110c201d200dc00f1f61004e43385ee80232fc4007c013214a004c1d78d8d0e861d2445d805f0022006c00789cf1ef1006e0088d52801f006c011800f1551004e24e8013006e01ac00d875b00660cd40f64033806601ac00d875b0e86046c43680bc80d700dc9638114806f00cc00887490c9e327408d40338752004439880371d6e0454191803300d608a471d40378752467c011800f0e620cd45cc8b9500e2020c00d875b00222d440f6806f045204e45208d3f1af1004e00d8013006e008c007857108da342422e9308806f006c3ad8e0507b63a940f6401384960044009811b139e02147bc4013802609c4038801b0eb60d9401b80231d02003c11684188237008c007874a817b09240f6408380361d6c425886b10d2020a001c69d0005020e12180af082d016e057824280a320dc0d3401b80a20efc02d80bd0496020c00d826700220d942ba88c7031e16fc2d080711d0210a444a8a431b4609845d84083803601440418b5c80a3014401140db83960ac202dc01b08ae0922028c00f173e006e02d80510036017c06d405b80a2092400780ba8037014446980510492003c00d8e031739006e0288249001e006c02f8071006e3372028c575048602f412583c70022046c011800f10c629a45cc80bb166e05f40288b9b02d62d442fe8311070a0b6c5d090ab00e20d1420083ff05f2340466a8de91fa2311c02d826c80a301440c5807080a305f4372811b0046003c05d80510901062e08d8023001e02ec44380da82fb046c011800f0ae22e720b5c11b0046003c05d8575064a101c50683d9041e38fc1f4825701c205840a4819301b1046e5118c2b118e129c627816b09ce1e2c1b287ee822f07440e983f12442102c00e410f8656128a05ec0110aea116422882f7050a008c0078d9f06560ea40b48cef017a19ec35987e9021e343446881170e9502f600882850046003c1d48cef02d210fc2ba845908a20bdc038884f04e2090c4318d9f06560d841e38fff0fbe120c1f883f3046a128c75b80bd0262451c0c5848d11a6046c0be8a2f10e51166142802308af) (ReplayFast.packedGroup 6 0x135411b4111849e098408883891901045617d83708223118413080c1070e02f408881af08cd044622c81a70222045407f8023018207b43b38383026e290466a806f10e2108c1f98402826f11640d38111022a05f407f8023022e092c13080c1062207b41c18ee90296122409b842f033a108a0a5c76708520ba4447888d19f2108c00886470f620a5c15183f9217a301c2cc8aff125e253c51a8fbf02963a547b9834a826f0174447411188b203fc0d38023022e092c13080c1070e02f40f6876700aa0e0c0da8111002e0bfc0b18a4103861214214813683870e0c3b380c108b2008c0d380ff04c20e1c05e81b503da044400b805505fe058c520811704960674211842f026d0676205846682c73354037887108460fcc2208484826f22343d480af0e52012c113411184c203041c380bd036a116407f81a70046045c125831103da1d9c02a823d02ea09ec08883f31d9e28d45178da3195e003c3c28aff2326058c211842f0b32042c5418f4f19f2190c150819d1282039c0e1836c8223119c1c1826101820e1c05e81b500aa07b40d3824b022e116401180ff04f61d9c6508135148203f408885732026108c19a83ec826b030466a806f1c3a108c30683ed2286093a088c14b02ea04fc3d487b10f5e02bc1518111148233540378a5d1c3a108c13b860d0c2e0fb2088c7290f4e03f4088842f1112108c09a89a307d601c441988508223223c7ee8643066a04dc1b88173033a0bec08881f284f705d4188876708520ba4211806f07f242f46038599148234b451a8cf915063a54008829705462bfc497894f02963efc07e834b0ca63dca0d3c1ed034e09840608387017a01541c183d3036a2304246827f05fe005c19981aa83db1d9c130805508c2115c02d83af07120c441c380bd03da008c07f84650cce06d446082c1049e185423488ab0852111421183f910ea28bc4bd83cf04f644dc2bc85570f421a9c3b244698cce1f3c2ae86810d210b0618282c10ff9119613083af07120f4e0be8261075e0e241e9824e88af118413083830496119422b80c1070e02f412784590cf21d9c01180ff022a42745178caf00222bfc0d78469111e36e4214842308161222234c67900b9115e22b846587060154130846507122d5c52b81b5001e2bfc02587410af637647388ee088cf2bfc007446582fa09840608387017a06d40448055070644ea231c3270eb911863bd800e88bf106417d845d864e116e1a2837a823b04746ac868e88b31e0c00744578baa093a22ac8cd1c7a1a521c9c7170e2a062a124c393049111460da816a86ff05141b8403b908e00ea18ec31d06fd107e032806107091066198833500cd1056279856720a910360d687c282f323540bc440385d212221fdc8d506a644aa1f8c57f068a1a421f6c14306a60fac41c837087d3161c6f843df8e76235418581ad1a4a2b021edc38701790f66321837082931a1463d920c81b309143fc401d8292007406c43d7872202f21e9c5c901f90f161bd8ee304850efe095812508990e8635886af06460e8433d91b500a10ed630a858f19aa26ac83a43af96a603042e58b50875b15ec89b43ab8b1e30e47ce40518d4a01421d4c8470d6208bc0d1439f8fe6149c3fc439790c20e5a0e3c829038d000e095800280030c5400042af887e0aba0adc6a902b50e360308a5a870b178c31f401d8bc600720a4c5e302910e062f185a286fb178c28a42438c12090a1bdc60304850dc63028242828b051412143658a1a090a1b1c5f9048504de09b8242827b04f412141438286090a1adc60104850d4e3328242868b198412143358c5e090a198c62b04850c9e2888242861f140c12143018a26090a17ec50b04850bee64f824285f321b4011887285ef21b40118c18800300042014211886a0842027c475009d0bae80e8414855f0e9c15742e790c630ea156c0f1055900f6396803c85c71ab46c242df93e204fa16dc0e306f90ac6460830e853b1ab476f4299906a12ba016c02d07d9056e194815a851f111c19842858e6a119a0b8c39f02e108761ce821c84ff16747034271906e0c9a137c847224509b63e08a1884cf0e7c23d426580ca0bea0c8c19101f9098626f811a821b1e1c086425b931e030a12bd331010d093e6db80c284974b3420b4249804a062a11cc5cb027d08de260827e84131f0c10442318c0e090a115c60b048508263978229108e480c68b8837041107be38a86ea821721a4447400d9b720034520400f801e042a02ac00f00a9032600780c880bb003c02e41ed801e0d6a036c00f00d9075600781ee8033003c00c417f801e05fa0e9c00f13b90746007826e8397003c1fd41c9801e358a0d3c00f08c5064e007928e831f003c917418b801e2d1a0bec00f17a504fe0078a888237003c5bc4117801e2fda08ac00f11ad03fe0078bfc81fb003c5da40c3801e2e8a060c00f16c102f60078b2a8173003c42440af801e2fa2043c00f17bd01ce0078c0a80a7003c0238abc8067003c04380c1004601cc3dc80af048602e45fe8bdf1f4a02f45bc8bb517d2165434c80c30ece3bdc07e805300662d845a38713160903f60078e7503de443a061c00f010e030405c8bdf017a2fa434c80af04862ed42ca80730f723e9445f802301fa07bc061893303ba258404084f70afa371c23587611c4e005a07ec00f010e)) (q (ReplayFast.packedGroup 6 0x28846808d4903c2172c59c88d5036a010440380b2813f0fbc00d40218042092c01080c1010e05ac3968587019e003c00886ad0f6e027c06180fd0b1a105c1f7818b03ce1edc356811b0622161c39680c301fe04fc46a935905de0adc7348add102a18343218303070a1d9c2ce816501aa038c2118e2b046645f438182e9206d038e1fc8a97085e3a540e340d58046246c4f58963182e1b22067c72d02d6211c06786ad0f6e1fb413784d51aaa038c63c40cf802200860108093917a1efc019872d0b0e024c40e881506660aec3d1868a804310945a88209174e2e6c0b581090e5a161c5cf86ad0f6e008404fc04b013a13d426a82631cce131a010c3ef00462e945a88a690fc62cdc2fe871f029e033c5108a27143e2dfc6808cd51a06252465789bd0b723d34164802116d2225c17a402187de008c5d285b90f6e1ab45ca8a6906c2211c201826d1c6a0dfc32985511fba008426484d50b8e0a1c0c0832f013e248406a8daa884b0fbc2e58c81041249c43db801b175a29b40f0804116710786011871f03ce053c5108d0119aa340c0f085b909363d342de8269005a12a2201c8470f6e1ab43968e350bc2135411780e305f6128a104c00f041209221e9c40b07a50ade46a87b70d5a1cb42c38e6915ba0adc1818067083206cc70b83f105310fde1f78bf28413235418583a507b60822011c02307df020c638834287d7114434a43e785d2005c0d6848887b706b4224848c87a70ba4245438d8d4e0d8c193838c879b0f341e7c44708490f36356820f0a6a058c6af420d81ce08344ac439fa6ae2d721cbcb1b072a2d42054c8691e9e433c76d8319085e02a20e2c301045504de1de81368017002c0e290ce86ff163c77d437d80662e7a145cde9051627121b8c7950d890d961d482fa847308e453642cf8f4e048a12fc14306a60dc20f7c25f03dd086e2c084c506c9068e2de82ce82731ab44238735045204e40d141c5838a086a12bc39f04ad0d9617e8542868749c4008431b8b9a02f216ac13d00cd0a661a9801684af113c3fc424f85f60dfa113c31507ed088e26483ee8387157c1be405580aa050c3de41ab83ca39520d3c37d0ec9065e6a886ca82c7156415e414586ca116a080c22f020100d601a80d4826b20ac1e685ea8267046c21181d5224100860108da11b7e018c1be411d8d4e1ad484c40ad866210648d883090f0202b4247411185fa1d8a05bc61510b90176203825d200a0ba400b81431b99015609e805d1b420512007c083001e04442e7805480bb0c04359875c801f058c1c18055044e069c00784170106013e02d804b036a23046ec811d20b205bc1c286690b0244da007c00f034e058c07f8133009e093c30e817d063603f2027c1330c1a065c32181a702c603fc08b88870046089c02a804b022209841c1825703261da439a86ad01fa017432981b51cfa06343478dd920b2487c02783711ba20fb44188299016e108c1118135085e1c0c5208dfa8267065c0d3816301fe045c01180c1027e089c1308055047a0e0c0d582570ed2387407e805d145e194c32d865d036a39f46578dd901ce10c406282a305422504061892b1c3a28d46d18e95136e28bc188858d221e16d41678e470d7e2424896834b02a204ca0d5c19702c6069c088822704c201541c1824f035604dc02e41ab8d7203fc08b8023018204fc1c180af0f52285421181ab00ba0e1c48b80fc83570c445218a41012e335452e849b006221cc13482870686267475d81ab08fe209c16a82170de106ae4db8931097a16d20cbc1a702c603fc08b8887044e01540258261070603f404181b51cfa41640cb8199038618340d5868d0b020c6c12b81930ed21cd40278dd100ce04d41278a410c2a36e40a584228637089c0d3816301fe045c060813f0222098402a8383026e02bc127858d0c2a0e5c1c384228387089c041805500960e0c0da9059034e058c07f8117110e008c060811104c2070c3b48087026e1a9c0578971049e1ea450a888b084629041da83868387020c0d380fd02c603fc08b826101820c44088822700aa0e0c70e8dc9145e1e9c3d48caf015e36e409b86ad0846095c0e180a482c701541138111010623340b18635063624021b1c28d265e0ba41b183e6861b10c4445830d11190f0e004812e8713194c07e411f860a1024146811e870f1a9c0da82c105d20dec2048dd086f706d420c82ff05fa464c0a5806685ff4dbc825801705f60d4c1bd42c1864e0e34825845e857f01e432f40a5a00a1ab4052875d064e0c0417e82e9002e09ee8c9807084f31ec41e1425d8d5a1f2c231418d8096063482c4137836a04da0b1c8cd0ffa22141828e3c8223089c02a83830222058c1858236849700cc008423780961d1c58682bf04f1089e1308a5707b603020f9c0f101de00620e1c6530b2a03fc011811710de372488782e7145e1e9c3d887af0d3613dc6578a9d1c82146412e41638706015408881c302c6020a0f6d10f0b2a03f20b1c04b036a2304160816318e2073c08e41c380aa069c088838308ca058c638819d0325058e0da81630f3506be07e817d0b92030a0d3c26107120eba0cec04b036a39f482c818d033206742ce8dd1039d067639a868f0d1a013c2c08dd10f49058e46682c10f3e14ec22a414b827a38ac0b982fb01ae0c041214137809637646c881f3252a) (ReplayFast.packedGroup 6 0x9ac20282b91ff5006e46a87bd102a205c2bf801a81cb0fbc5db40d380461dbc30b8dc481a3097445440b78e5e1d9c04687b72271012e2148ed0804f06cc1e9401b8606005a000c3ef0002006c04380c1022e009c0c9807300960fbc01180ff0186016c30a8087015e1a643b4886f146a384c67a83390391012e08b83ef004603fc061805b0c2a02bc34c87690182418c4378a351c2633d41ba81d100960fbc01180ff02360c4405b404b87de00dc1b38082804f020c013801b005a006c007800101a2012c00788470706063c0b4832b0022128c11782fa81a3006c04380c30002003c02583ef082e045c07f813f0147062c017c38903f9009e00d8027005b070400840278002006c0138417018603040118087022e03240168a41005e28d474a896f027e03f42c6874d0096046c1888183086224c415186bb0345012e1d28139002100be1f7802301fe04fc24d935b021e108c08180fd023639043a68431054500b61f7802301fe04fc66a8d0300de126c2dc8031084609a408180fd0236163418889c506a21aec2de402787de008c0178a41141225bc00d8417010e03fc00081170ed2030c060813f014628d470989b7029e009c08d8311030610c402a80e504ee0bac31284b90b2603342da402787de006c04380c10186000408b802f12de282452080a3145e25ec51a841701fe1da4016802703a2063c06280d1017a06d4128402d87de008c2c7804b01fe03043b4814f1d2a384c408802c80970fbc07f87690182100406981f103a2040c0c5402d87de008c5208a090cf203fc3b480c1005a062c081842303a20fe454180c501a2033405e82eb238e24dc07280e7009605fc219812b030d00b60f38f670b7a00b2051c3ef0046105c07f8769027e126c8a180a3021e046c1888183086203920a7c3ff03d224e2087c0230b7200c413b40e580460a8c13c898319ad009e1f780ff0206009c0c583f303e1028e1f7802301fe1da49ad887108460fcc013402f87de008c00d8417010e03fc00081170ed2030c0608d0119aa01bc43788712286108c30683f3004e16bc7b38011031605ac0da83bd031a37640a58d911d36039494a4027805e004200dc08307de008c000801b16a22e6c5d28ba10ed2009c116874b1b32016c59b80bb16fe0c4c85e8a3506fe24c2013c01b17362d440008ba104b6009c1f78023174a2d443b48a690cf20bdc6078a21144e287c6808cd5135601bc4a48caf0b7221c45bf8b9f080202ec0e08b370bfa2e9c7a68d9905920acc13b8269104e20a434d835105c20a8c4d282d109fe028c32c85ee805f043c17d8e9b052a058c3ac401ba3660fbc01788c1075e000400d814f0706003c1248395028e00dc2258b27036a17dc71b8489060a0ccc45b842709c61f6a0acc8c1028e0fda0a7c001005e008402d861505ee3f1200dc02f075e081c00d8383001e3f4c124414d804601e481d8256805f0fbc000802f0b11027613c87f280ff008c165404b804605da017cc81004e006c8d940278706003c1248395108e0a1411481390d621abc16d8b2680370fbc2e58c810002006c0b58fc514da1da438d8c0f05ee078451086150b5e2ce4680806f032e1b0c5d88735077a2e040ed8697199e04e40ce825d060a0dea010c3ef24550006041804b004e0e0c00080c30182021c010802f03160e4403f81d7017901fe011841711aa0e0c057869903ce1c4c1c880bd05de06d432180fd03921634521891b13d6258c36385b306960fcc03f404b80020304013800f018600840178313084610fc46a833b1056161c1c18087015e1a640c58713072202f448082ef036a23dc13f8489029a464c25985330096412c008404b846a05a44ac882f106209cc258867a804f009c0008021015e021c389818b005f012c0b540278046009c2c380010042021c05786990186030401784b30b4a16cc4e2891b13f2258c1a481e703160104111819e805f009c0108001010e02bc06180c102d600bc0c5804b813a173a017c0230d32079c7e884fd13d6169c48d4027800200840578087004e1c4c0c5870d0b0e05ac02584150081009e0608317062a02bc34c80c3027e00bc25b82a511f2053c0b58109004e0c4408d83130846235421f88910bee062c17881e706e1053e1f78315062e04fc06184b7054a23e4113895d0b6603fc3f187670eea1b040168401069a25a44a485cf03160964013810902d500be060882b015e1a64061802f029e1b0c4f988f30b6a18349ac816a829f030406180af0d3200bc415876702d605369ac85cf0c1a062c2da81e7137100be01183ef01fe16c419f833d124e00ba067c0410f7a004204ec30b077a08da02ac0230802189c069827c8003033c5a88021045a02745cd8b9d00020df45d3400187de008c3888ba514d221345108cd51a0609ac2dc80551056038c1348b950ba600041e8405580461c444268a1f195e289c3a8889d14422714188831707de008c5b48711174a2134510806f16fe29a45cf8a270ea2287c65789bd172a05ac0a6814f1b8a0f743b383f300aa1f7a0a7c60d26b10536011852315e233542dc826b00de26ac32985511fba09a42028341054a126488c409d96a202741cb40e3804610041ee81590299035609e8ef700a9033e8d98c8102d60274010809f019e1c44940409d84920bbc04e81cd063e2242067c587109a)))) (q (q (ReplayFast.packedGroup 6 0x1ea419d814d06c20c4464b8025044a06045ca414d878e19e401282df143e32bc3d481e9030a289c3a88a2119aa1c540a682bb01c62e54414831704b2132c0f7414d943e32bc3d481e9030a288466a825b144e37d40a681dd04ee2e543b78259034a104a0a6c7a903d206144c4814c818f016c60480eb01664a2411e8c131442335412d8a1f195e289c6fa8d030e2a19e43d4833b036e0c441ac82f7192e031c3b78031067a10743f841b7943e32bc3d481e9144233541e38679017608e40ee85cb036d035e18882770e2a035c06f41fb88120d8c74d824e83030cec38a87a9056606146098a2119aa096c50f8caf144e1d446fa8d0300620aec0fd8311086a325c1b78181042a0b920fdca61036e077612d8031057609da0dbc1851312276415f8438816702cc1d7405f842a30bc112805f214502ce0759285182628840378b810b9602ca079c1a101e506b638a87a906760acc32c814d829a10e20caca9918262d020c0c7150f5241ec063417984be117400b416f878e0b141dd8413051502161b3808482db0ef40da83870f0e2bfc20c840b0295042e32e8433021503ae00d8fc481bf0a24143893d03d6261415340d7842e3a8c1b580eb01d1031e13b839b061a1fe203fc2d5154900ce63483d70181006e019800f0706020c06b80c1003602f41c8818b061600040bc873b0b9e23543ce82db0366111c063848e803700cc0078383010601fc00082d301ae004439c9359036a006c1e880fb070a0464342864c81af398c0418033049201fc007838300020f4c1cf407f91aa0c2c019800f112206dc0da84470afe201c34a859d251901d61fe8619262d00e666a8ab51d1201fa019c033049600e2019c039006649c201cc16b00ea00e4041800106a60ed41a1407582d60004041803904ca01d45fa82ef0c8600441fb826101ae172c5c0800d16a5035e5a8800d16fd02ce1d58b5080eb020c000803902d623540da83a70c5a01d4044844901f60f6c2448119061205b4147818080eb211c39186a50f86005c0fd88ad0afe08bc26c88150cf61e7406b81188097186c8098573170100e602580b30106000406180fd0636235417781b506a60f540ca801108861ce43bd90df00721b8c26284c104f501c642d81e880974a2404f8083000202cc03a804b250a020c221800107be06b439c88d501be07745108cd51f3a450c1f987670916048c18484211d3601c410184c10dc5037e46a8b95173e2cdc329877b0e32048c3d382b280974a1439c801b11aa2e7c30a804b03ba288450f8cd5195e450c3b382cf01bd012e46a81790b9e0c2c02091930ece1e743d3804b143502ce1ee8417078201d404181ad11aa108c07f80c100de25bc18980af0112030c07e85cd017a4d6417780b3070a06640cd818b1e3e046c1d38119091205bc0c043dda512398c1e080832716027c1fc8313035a23542c391130d2618340b58643033209f400680c504c20e9c08c43c18782000404183d58e72006c00843c18106000439c801b24e10e3642391cc86a723540bc9193036d0996391823b0ef62c041e041dd909a172c38c8b388167161c0594075810601d40b588d505de06d49ac834506a610641328016833b0e3420c407580ea020c0ce81dc87a7235439d830b07a507760ee800087a70f6c00d41dd87a200420cec1dd01050086010819c83bb00040ee83f707a3235439c85870ef6006c1f481ad06a60c241e841dd80020774731806f2715077646a8587148205ac17793590c860cd420c81e90f3a1e9c0ee43d188321a4200dc77b0035059630b8164876b08ec5288f6c875706740378b7e856b022c3dd82b4874b10fc6de423395da08ca1cbd013041209e21cac65902150a2e3d381e68047008c145430d80460c321c4c023086104d60118134863b008c18e4133804604ca1c2c3ef083d0df60118d3883db008c0f6404f87de013a1bac0230aa10dc601183aa86a3008c1da434d87de0e12040c3ef010100de1f78036810b0fbc0424211804608421a5c02311d90d26011874c834b008c0d2434187de25b2036c02300d9041e0118106867f008c2a3433d8046371219dc02319650ce60118dfe865f008c44d431f87de256a00ac02300290c56011889c860b0fbc27642f78046225a17ac0231bd10bc60118a8685d7008c88f41d387de074a172c02309e109d61f7827485b70fbc6ee4031804600c213ec02304f90b4601183e2839f0fbc0e742cb87de1d2a164c0230b85072601181c88577008c24d42b980464d9215bc3ef24a9064e1f781928567008c65842a987de4d1a139c3ef25c509be011910e84c7008c83141838046060a12dc02314b909660118ff684a3008c28f424d8046093211bc02319f108ce0118918845b008c4984229804620b2111c023138908260118e4083e30fbc54641e98046222a0f3c0231119078601185ea83af008c2f441d1804617ba0e6c023111d071e1f78b7a81ff0fbc07f41a387de2d8a0cfc3ef165906761f78ba4832f0fbc5fc418d87de2faa0c3c3ef180106061f7842682ff008c1ea417787de1e6a0b2c02310dd058e0118870829f008c43a414787de2d2209cc3ef172104ae3ba82e4821f0fbc189831117222dec0a380368207008c3ba887105521b12073c0230e22213450f8caf144e1d4451080e707fa2432073c02319aa30843888699113a) (q (ReplayFast.packedGroup 6 0x3f7420981752321007e30a858f0dca01c40f4876f0ee2290c5208289052208b44d58351125e09340eb8cf1093e05d41e1891280130c4402a86150b1e1ebc3d887a706a225bc520818304f201ec49581dd146a28bc1168991049a075c097849f0012244a006c00b0002006400d8015082e030407f818f084601bc52080fd0ca6404c00687a702ae046a005c0150022000400c8083001601fc8c9801f05820344174819d07d9007e03f91930f0e2bfc20c81b3027a05cc0a5801e8017005407e800100321b9400d8417022e030407f818f084608f4189806f12de29040858a83069201ec14b8943125e03dc08d800d1db6002c05485c1045a25fa00cc01b002a105c08b80c1027e03fc0c980af0f52030c07e858d0032108c01a89170ca61854520801100e2074c4d586a70ece1dbc3b8840103ae011413484f70236269486383110a8a0bd427f407f86621a9c3c282fd05820bfa01ac01500220054060801b022e105c0618019084603f42c680af0f52064c0418679027e03fc01a818b0726016403b811b06220854108805506960b44350843700f2282c51a8a431ff207741a4812880f3368c04b90a3055a1bba03bd19300fe0a341d240598662016201ac16d006a106402c919300ce06cc09e8173003f38ac80c801f016a0f940bc40598f0a086a00cc0fd015e04fc07f831300de0fe4520810b15060d241668a351d2a07241a3869f0d42033400c404581fe185420b81e903a629041f989ab0fbe048412640358f0e047a011c31307f209f200ac02300d6027c00a8e628007000c30c812503c100ae02c81aa800709dc30b8251026a09bc00181d680530d142bd8ee6802b00ac00a402588660e5200ac16b008a008c00086a5003600540128b5f16ca2d4c598865315321c841598a210f4e2d741a88b50804b4a2400a8045003603ac03b82551442287c66a8d03195e096c1ba802904c2009401a819080ef006c0228015181206d40118847074e09545108cd500f20cac67782af18f20fcc8c98f9d02c62e7c3b382e2802b398c94480eb00ee30240da80450046000400d82551442289c50f8cd51a0637d46578c2d04b600a41308311065e0e2403c801506920a8c0ee8b370e42038c13b85190ede464c19e860d0a4a1fc43d38b9f014a052c57f40158036095450f8caf071230b41978a271bea288466a802300021a94604867903222e5400a81dd085209e418682a305661fc42a286430ece2ec41bd932f00ca0c040fd407980362aaa03bc01b008a008c6048aab00bf0e9c42381b519de0a3c1578169232608bc198867b05f60512022c16b0046000409b8c08806b404c1cb87e502ca09da012c311109a038c5108a1f19aa340c6578c2d04b600a41c4832f05c2034c2264023804600940cf85d301c9009600d8023032e06340d181f1181201dc1248147032a287c6168045078e00944608035021e071c02f80e4804b011400d8023032e068c03b8249032a287c6578001028e063438a81f118120c140c382b303ce061407286530692089401281c6808b006c0118197034601dc1248195028e06340f88c09027209cc18982b1038e30bc21680e5008a0b2203bcc0900ee01e4042c035009d01e600080770036008c0cb818d0e2a3024182818701ca021400782b30ca601e2042c00103423022012c02507ed01e60b683f680ef008c6048077030e056402740778046000400d8197031a30240d0800f05520cea027c3bd009d008e0118e62806f0c840f0812d054900d61b380368047008c015c00f0492302400081a102d5008e01183ae804b1a9c50f8caf08520f1c1b0832b02de104c0d287670049008e0119284804b0b04863801705fa050c552402381660f1c00086b901d6302433c8715182628845138a1f19aa340c4d58751185a096c01280d306ea031c042802904d20a1c07889a5006a165426582270046088c03b80bb00560c1c130402b801200a414382270522248c144893d04ee262459981eb0b96037c077802b1a6900d66098a2119aa096c38a80d306ea340c0148277131219e41e380c7143e30b451387511bea2ee45b583111d460bd40a68bb11d5e05d401a8671087a01e40944035850e0a9c188829112460a2449e8277131224940f580d71a6a16f407a802b806a177c21e4029805200ac69a8a6081e3009460480b30cf203ac1e380c70f4e05342ca80851826288466a83750e2a034c12d8a1f185a09dc14380e9030203c44608445036222dc6478b7516860c44183822281e32df45a580f1043d060605980bb8b9602ea0a6cbb917622304222822101f1021633c8001078e031c6098a2119aa0dd438a80d304b6287c4de8a270ea237d44d58361010a2ee4548827704d20a1c4c4894d134a05345a5818109963dac153828300ee10ec0d6865105460bcc10982d8835b16545488715025213342e986ef0b8e0834597412985460bcc12b40778b2a01dc32a812909fe07420c0c7a7119203a4353865506a22e9a0a6cc13144233541ba825b0e2a034c000808515220a1c13b8595144e1d4468186b9047a053426582270046002406f81a1165d05363d388c901d21a9c32a83510175031e6098a2119aa0dd438a80d304b6287c6578a271bea1ea419d891705c207a40c28a6d04ee2624151907b0359009602d9289018e03ac6098a211a0602cc1e38c090cf2) (ReplayFast.packedGroup 6 0x41c2860d11aa0e0c0da862d06461d9c18f807d0a6601fc24484490f7a160c3b0407f87e61db43d391bc80fb00041c28323236223bc1a6811d088e037429a820f06bd01be000805f000a01bc03dc0571cc101be0028383181201bc0b54079800201bc016832311aa0c0c184806b0832019c34783fb08ee005c1878e5f046101be00081bf11aa06d4316806b0d220cc420c91b10612029a035c3450531017e0b58047808e000202ac7391d21008600083b118cd00160028020809f000439186a503e901166558d5a807314243b0403380020e74191804f04ba0f3a014c0011086016c39386a50f92043467d8e4f0e023e0c26b84d5034d0016002806b000200cc0008005007200a40dd816b00021b7c1ce81f70e4e02c435283cf1bee135c04a4039800200cc0028039005205dc35680550ece0a14064884d067a288430a8d011ab6011202ac001005200e40028055006600040bb81f70e4e02c402f4055800200a400280550e4e07dc3c38785016237dc0b5405f80020e741b2807c80ab00040198001007200a41a080050d5a1d9c423839d050a0324426833d1442183466a816307e6015401e8d5f05f60d7c82683c5252a0c9c10e405580020e7419183cd06ad01165d3804516fd00a6014816a809f00041ce8323108e0974223821d06f233a47ff822f002e0bec0218199038900f642381008053000401c800500ae0ecc023884706460e8463c83cf007a00fc064808d0052213419e8615171629a45d38045869e2e8201fc0010e4e227c2aa86dc8053000402b800507660c8c1e78039008e0324046833d0c1a00a44e6403d81160014423803919e20a7412a91910e1a0b7c12e8fc5007a0cf430a8ba7069e2dfa01ed1050ed20d3c5f14039800200e4019403b80020104206899e80730014011816a804f00043968323073a0ea442386ad0fda09b401d84d500860872011c00106460e8401e4005981200140b580078002015c0238006802b000401180568017000438687190e2a099c5a24005802a06340c3800b000a0c140cb87150566194c072400b802a061c0c6800b004e0c140cb871505660cec32182a9056e0fdc00dc00100b246c40ec926b017e0cd40b081f90229005694480010066005460480052716002c00d884d04aa03cc38a8fc480370b7c1a78fc4802b3024002800b002a49c4007c33100c6003a00ac0012716001460486790072002c00a83b103fe46c4938803f066a42ec98783b7159a0114194401584aa287c61680150b96006a01fc00b007202e4000806704023dc4353805709820ca4974883b1b0e0bea01cc00118120014005839d0072018c030841b066a134405f8a6b0da61c2473f825505f6287c657803f008b0c041e2403f87b20ae201cc0010016001460481d9066249c4007c6a7001e0bf401a8aff218d00d60448345210e08c2002c001001600cc6048001037e0e7400287390046013401a8063083600fc47784c1088e134c277403580020014011804d0e7206fc46a879d03b2048c1f484c5060613bc0dc817a804f00040058c09004e00ce02b816a804f009c016c00111aa0e7403181b3066a23bc1f88446804f00040028023009a009c39c81bf11aa1e740ec83e902460cc4262830301b6150c2af87e0804f00041ce873918fe0bec353810d03721a147048067098246c473f8f52804700041ce87390646056c0a4401b973a0b0c402401980020e7419180610836059c5358e52801f01943538aff05fa4572005c09f0002003c0058bad0ba6015c591400ba512003c00d800b001e1c444268a211a02352407380188017003c00d800f0d321c444268a21144e287c6808cd512fa1d446578d4902060c54041867900320054085840507fa007c17c800b16d1005600a8b6a801f494c94292890e2221345108d011a924e2c11f8fc500021c444268a2119aa340434c8103144e1d4450f8caf0072020c13580e7001e02341ce88d5037e02b41f5401f8c4e0ff417c4015885e0c646578c2d002a36e200dc001173a176402b8b24802b0ce411b8014803300045bf85d900ae2c6200ac18306dd003e388884d1442340434c8cd50206287c19e816322f20ff408984b704d216a418e400b82a6392a004c3370003006c00a8009001e020c0058001040e007c0c582b1006500060058009001e00540008019006603dc0c540198002005407e801b0016020c004800f01ee063c02f80350185002e0418009001e0054005816b010606d400a80af0036045c20b87a90032002400780ff0342063c15780fd07e6464c06184530106005400c80590021006600a80830012003c00d819300170d9c0084009802a0024005802d0031007e2259078803300540d7400b802a004404180090016111400d80f9106600340b5808500321f446474019836a230402d833301360eb43479137004e14e41a6400d88123bca005c015002200542118009015e020c1b380c3002a030418980ff07f2002407e805b0c2a173405e811b00de25bc00d8117027e0dc47ce80230d3e1a8451a80cd0556013c0c58393042a310c215842d01d201e2004c01b002a105c08b80c1027e03fc00c86e500021ae4352800b001a0f1c07e86530186004401a811b0622002402a801e806b005420b801b01fe045c0088653078e1a941b08847065610fc02287a70f621ebc1dd83511482))) (q (q (ReplayFast.packedGroup 6 0x25c4d58f6b0049005600180110002001c00180af0326020c07e841700b2015c060818b07260054000805900ae030400d80cb006601840138019009a1b54066868309e9005608d80b9042a00dc00a80d2806f000c003811b0f52108c0ea8f4f085e290c6d180971e320db2013c0570d4e00ec05f80cb0066018403b804f15c20c0404d4025800e0b7c3d4858f049a054403a83c906aa0f2c34f82ea80431a9c05986db098a024402840078002000c08b40018006009c00880830002001c01082648003000c008800702d6002c0418587036a407c47b809305de1cb404488d5004e00943db800115ba0cb405440278006001c0138010804b05ac041800b0b0e0bbc9ac88f700d5001e001824b000d008e001811b0846075486989730451001e0018011000e1dec35387390d0a01140598095002701440b540078006001c0418023004a00440b58001818e161c009801d11aa002c48082ef07ce0e142b48561000239240318068804b000c02080108047000c04f82df0106001c05780870d32105c21180c30c2a163c02e818b0e2603f4329834302d6008c0ea806d026607244f587b30f6a274478b8493077e0932011c03b0b0e2354480807f05de0e1401d8035004a1ef43dd880318f203ec2248023105e0ddc2998f830ec5009601d803511aa01bc77b827f0b3a00dc2238001004a158416e406f91aa00ec0da862d00fa14cc8de405d8006001c061808311aa02bc20b800f061603f4329805d07b6033a02ec0030b1e021c34c81e3026500b673581e8800f000c04180070006030c04188d5015e021c34c8417084600b408d842f00be062c10a80fd0b1a0bc40088383071602b49ac80bc805b000c04180110076034401688d5015a0fec03c806e800f001c00840558006027c16f8087003e308413440458d520152010c01d00421a9411d87230ef61edc24381b900ba1d743828cfb182a070a00ac2fb00f601140a04007800e005404c404b8d5a031c00e80a500ba05e43c4841900960ba2020c8d5018e004c00780408133007406a8099000d029600982fb052a38ac74d835b057a0ba2006c013014a1114070800d1d36035a001c00302d50106020830b07ce06cc77b82b4818f110414980c680030474000405d80ba0002056c0ad00010366535800080a7014c00040d7840a0002069cdf9000103460df8000819b06ec00040cb83b20002063c3a3000102fe05f80008183055400040bb82e20002047c08f000102de065800080d301a400040b598a20002004c00904a502ce0868000816302c400040a991de0002053c21d000102966658000813739fc000409586520002048c271000102366a080008117062400040858396000203dcc9b000101d6004837280cf154c0004065a6420002030d26b0001015e8d8800080a337dc000404f8da60002023cc7f0001011650380008083330c000403b873a000201cc41b000100de06e8000806b0c8c000402586be000200ec3250001005620780008027101c000400f87620002005c3b30001001e20c8001064a035400382fb048605e417e813a800f000406a82951c561ad4208877f0221001600083b3080e016c66584450746083c098835f090a03740d4801c80070004001804700ae0864604400382d6000c0038c08800705ac0008057013e00040018033064600141c1800b079e30242bc872709ae1314275400ba512000400a805f0006056c01a800b006630242c084c50cf21464032800507064e2c9429271001e1e143708d690076004c2e58b3914da00945208cd51f3a0fcc1fa809102623b1401c40258f5213740ae8025059a0a8414d8a35146e26844d980971bea0d7402480d880270dfc3d4851914d22cdc5ca90130ca6290c520809719aa26ac2658f6b14be0d5401b80130c1a39e201dc50515c100d600a8fc48067000419181d900c237da005c00b23a1000e0b5800100ae4a24001809e805700cc193804b0682073c01a845e800700040048041000a0e0c19183cf0a8a30241b0805f00a206d4084801501923f149c5857b09ae00ec51a8a2f1c2632bc4c880451506013c012829f054625d44c983990006172c5d681fd0c8649c40008323079e1f2c3c9856b0a1e14148d8809080070dfc541804517362e543b4802b0ca6000c7ee404f8af6022c035868d083249c4025c7cb064e294a01dc001008200141c18323079e30242bd938b002a3f142a2808b036a19e402f80c914be012c03a806714d200ec5218a451c2637d402740678b96082a027c045166e2e6c3b48e1d0c2e0a1c49f8ebb0ff6091c72a403b80ea2a0c01282cd05462e6c095803a809701ac346860d020e38743b380328083005413a85cb059500ee6108e1d00ea185c13b4023800206d4477806705da037408c40158002008c002807b0046005400283831812022465280850002013c05b803b0b9e01041f991b10a821e9c3e1816300960fea044c00111aa0c2c3978891058e46c42c28ed7169e1f0c0cd9244809735340254085838e0e3c0cf402382d6008c00a406f8f7a3bdc40d4015813e0004002805f00f605ac0378c0900be0054944407fa6b206d446a8cc70c5a0f6c55180170b3a0f8200ad359070a183400a81b511aa331c3218005070618b41bf80851c3a0b9c9c58a35145e13dc6578991039a10a409a848904fe08b403f8e28810b) (ReplayFast.packedGroup 4 0x12e4024400d800200143568035108e00ec041802b088e0f3c0538ce9007a3ffc035801705f608ac18080428013001c04f82df146a290c10482cc800b000c008800f00be0014041816b118203e400581b5016e002401c8057098a0b5c2998aff0379002600081050119001600180af0012046c02f818b042a003c02d80870d3203f42ca801501f220cc00280bd071603b40068022800b001c0008003013e003c02d80af0012017c043869901fa0054061861501f216543b48393000a002c0ea806d046628bc0ed814f07e6023200ac007013e000c00080fd010e1da402d817d0c2217440f680bd000a0752004c00f00b60d9c04780090d4e005403283b9070208d2004c0070002000c04f82df001e016c1b3817d0c220d84057808700e61bcc3b4854f0d3228bc13189910032062c0f281df01fa02042ca837d0a3a125413783550156002200cc00f06ce014a00ac003013e00ec01a808b01b2019c06180c507e612cc2c786151a423e72007c00300220004001809f000e006408d8015015e105c3d481930d4e030c30a800f03160e4c07e8653202601c4016876d14821dc43b786a113560092007c003001e021200cc00300220004001809f000e005405784170f52064c35380bb0186062c1c9861501fa194c80980710eda290c52087710ede)) (q (ReplayFast.packedGroup 3 0x1c3e583cf02d5001e00288470e020e3426b84d50086029a000c005000207040414001800e0b7c04f80030186000420b808700be028a000c0050002012c04140018006001c16f809f0186105c043805f031600bc0008003013e0b7c00380c30846105c043876900be03240c580fd0b1a057c006811b03aa10bc04186790012290c5208a451b4608b466a897d1bea1a6c34e803100aa007c610894d054a09dc14080ef02fe44b41b48127048a0272004c001013e0b7c0018007085e017c06480870ed2062c0af858d04120d2414f82cd001226b451b8a2f1c26368c1168df5067e1a6c0f9912d06d2091412087fb0d96) (ReplayFast.packedGroup 2 0x1a180050006001c00e80010d5a03f406185cd017a002c05a8785007d001e00280010052000c20b8423000e046c21780090006027c00280c300021c9c07e80a10ece00840b5400981060014000805f0e4e016405980b10025001e002803500021ab4393803b008e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h106 h107 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z3810,Z889,Z889⟩,⟨Z1500,Z4167,Z1500,Z1500⟩,Z2320⟩,⟨⟨(R u71 Z308 71),(R (R Z3207 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z3929 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1632 96),Z2464⟩,⟨⟨(R Z522 u107 107),Z3373,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1196,Z4003,Z1196,Z1196⟩,Z1879,Z2641⟩,⟨⟨(R u7 Z703 7),Z3596,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1374,(R Z4080 u107 107),Z1374,Z1374⟩,(R u100 Z2048 100),Z2783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2923 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3859,Z926,Z926⟩,(R u96 Z1523 96),Z2343⟩,⟨⟨(R u1 Z370 1),Z3256,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3946,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨Z1237,Z4024,Z1237,Z1237⟩,(R u6 Z1915 6),Z2665⟩,⟨⟨(R Z760 u32 32),Z3645,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1404,(R Z4119 u106 106),Z1404,Z1404⟩,(R u121 Z2109 121),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z3029 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z953,Z3882,Z953,Z953⟩,(R u96 Z1562 96),(R Z2381 u106 106)⟩,⟨⟨(R u65 Z412 65),(R u96 Z3300 96),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z3966,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1722 100),Z2560⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,⟨Z1280,Z4042,Z1280,Z1280⟩,(R u70 Z1951 70),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z802 1),Z3719,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1420 96),(R Z4135 u53 53),(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2183,Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z3909,Z983,Z983⟩,(R u96 Z1614 96),Z2410⟩,⟨⟨(R Z469 u106 106),Z3321,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1831 100),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3559,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,Z4060,Z1322,Z1322⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z854,Z3762,Z854,Z854⟩,⟨Z1465,Z4151,Z1465,Z1465⟩,(R u44 (R Z2249 u36 36) 44),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2892,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3827,Z896,Z896⟩,(R u96 Z1509 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3933,Z1035,Z1035⟩,(R u96 Z1636 96),Z2476⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨(R u96 Z1204 96),Z4008,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1884,Z2645⟩,⟨⟨(R u71 Z714 71),Z3608,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z4084,Z1379,Z1379⟩,Z2061,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3864,Z933,Z933⟩,Z1534,Z2351⟩,⟨⟨(R u1 Z379 1),(R Z3260 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3950,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),(R u121 Z2522 121)⟩,⟨⟨Z593,Z3441,Z593,Z593⟩,⟨(R u121 Z1252 121),Z4028,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u96 Z771 96),Z3670,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1408 96),(R Z4123 u107 107),(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2122,Z2811⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3050 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z964,Z3886,Z964,Z964⟩,(R u96 Z1566 96),Z2386⟩,⟨⟨Z427,Z3304,Z427,Z427⟩,⟨(R u7 Z1118 7),(R Z3970 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3512,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4046,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z821 65),Z3729,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1431,Z4139,Z1431,Z1431⟩,(R u44 Z2224 44),Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3118 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,(R Z3917 u106 106),Z990,Z990⟩,(R u96 Z1620 96),Z2418⟩,⟨⟨Z478,Z3327,Z478,Z478⟩,⟨(R u71 Z1153 71),Z3986,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1844 100),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3568,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1345 u59 59),(R Z4066 u106 106),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨Z863,Z3773,Z863,Z863⟩,⟨(R Z1476 u125 125),Z4155,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2297,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3833,Z903,Z903⟩,Z1513,Z2332⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3235 u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3937,Z1043,Z1043⟩,Z1640,Z2485⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨(R u57 Z1220 57),Z4013,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1892,Z2649⟩,⟨⟨(R u71 Z723 71),Z3620,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z4088,Z1389,Z1389⟩,(R u57 Z2072 57),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3874,Z942,Z942⟩,Z1549,Z2363⟩,⟨⟨(R u65 Z396 65),Z3292,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z3958 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R u121 Z2529 121)⟩,⟨⟨(R Z602 u5 5),Z3456,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z4032,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1938 70),(R u100 Z2681 100)⟩,⟨⟨Z778,Z3691,Z778,Z778⟩,⟨(R u96 Z1412 96),(R (R Z4127 u53 53) u107 107),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u44 Z2130 44),Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3087,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3901,Z973,Z973⟩,Z1571,Z2393⟩,⟨⟨Z437,(R u96 Z3308 96),Z437,Z437⟩,⟨(R u7 Z1126 7),Z3974,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1769 u36 36),Z2571⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1303,(R Z4052 u106 106),Z1303,Z1303⟩,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1451,Z4143,Z1451,Z1451⟩,(R u44 Z2230 44),Z2847⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3180 u58 58) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z3921,Z998,Z998⟩,(R u96 Z1624 96),(R Z2430 u107 107)⟩,⟨⟨Z493,Z3335,Z493,Z493⟩,⟨Z1163,(R Z3994 u106 106),Z1163,Z1163⟩,(R (R u100 Z1849 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3575,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z4070,Z1365,Z1365⟩,Z2025,Z2768⟩,⟨⟨Z873,Z3780,Z873,Z873⟩,⟨(R Z1480 u125 125),(R Z4159 u53 53),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2303,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3840,Z916,Z916⟩,(R u96 Z1518 96),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3244,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R u57 Z2490 57)⟩,⟨⟨(R Z576 u108 108),Z3408,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1229 57),Z4018,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,Z2656⟩,⟨⟨(R u71 Z730 71),Z3639,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1396 u32 32),(R Z4115 u106 106),(R Z1396 u32 32),(R Z1396 u32 32)⟩,(R u57 Z2080 57),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3878,Z949,Z949⟩,(R Z1555 u32 32),(R Z2376 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3962,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,Z2541⟩,⟨⟨Z612,Z3472,Z612,Z612⟩,⟨Z1271,(R Z4038 u107 107),Z1271,Z1271⟩,(R u70 Z1946 70),(R u100 Z2685 100)⟩,⟨⟨Z792,Z3712,Z792,Z792⟩,⟨Z1416,(R Z4131 u107 107),Z1416,Z1416⟩,(R u44 Z2175 44),Z2834⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3101 u108 108) u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z3905,Z977,Z977⟩,Z1576,Z2398⟩,⟨⟨Z450,Z3317,Z450,Z450⟩,⟨Z1132,Z3978,Z1132,Z1132⟩,Z1784,Z2586⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4056,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1991 71),Z2742⟩,⟨⟨Z840,Z3752,Z840,Z840⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,(R u44 Z2239 44),Z2854⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3198,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3925,Z1003,Z1003⟩,(R u96 Z1628 96),Z2435⟩,⟨⟨Z503,Z3351,Z503,Z503⟩,⟨(R Z1187 u32 32),Z3999,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1854,Z2633⟩,⟨⟨(R u7 Z695 7),Z3585,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1370,Z4074,Z1370,Z1370⟩,Z2039,(R Z2777 u53 53)⟩,⟨⟨Z880,Z3786,Z880,Z880⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,Z2311,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z3816,Z892,Z892⟩,(R Z1502 u32 32),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z309 71),(R (R Z3209 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1029 u5 5) u53 53),(R Z3930 u53 53),(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u96 Z1633 96),Z2469⟩,⟨⟨(R Z524 u107 107),Z3375,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u96 Z1198 96),(R Z4005 u53 53),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1880,Z2642⟩,⟨⟨(R u7 Z704 7),Z3598,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u100 Z2049 100),Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2924 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3860,Z928,Z928⟩,Z1525,Z2345⟩,⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3947,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R Z2511 u53 53)⟩,⟨⟨Z586,Z3417,Z586,Z586⟩,⟨(R u121 Z1246 121),Z4025,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R Z763 u32 32),Z3651,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1405,(R Z4120 u106 106),Z1405,Z1405⟩,(R (R Z2112 u106 106) u107 107),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3036 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z955,Z3883,Z955,Z955⟩,(R u96 Z1563 96),Z2382⟩,⟨⟨Z417,Z3301,Z417,Z417⟩,⟨Z1105,Z3967,Z1105,Z1105⟩,Z1725,(R Z2562 u58 58)⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨Z1281,(R Z4043 u53 53),Z1281,Z1281⟩,Z1952,(R u100 Z2690 100)⟩,⟨⟨(R u1 Z804 1),Z3721,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,Z2185,Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3111 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z3910,Z984,Z984⟩,(R u96 Z1616 96),Z2411⟩,⟨⟨(R Z471 u106 106),Z3323,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1832 100),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3563,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1327,Z4061,Z1327,Z1327⟩,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨Z856,Z3763,Z856,Z856⟩,⟨Z1466,Z4152,Z1466,Z1466⟩,Z2276,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2895,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3828,Z897,Z897⟩,(R u96 Z1510 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z313 71),(R (R Z3232 u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3934,Z1037,Z1037⟩,(R u96 Z1637 96),(R Z2482 u108 108)⟩,⟨⟨(R u44 Z542 44),Z3382,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u96 Z1207 96),Z4009,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1886,Z2646⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,(R Z4085 u53 53),Z1383,Z1383⟩,Z2064,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3866,Z935,Z935⟩,Z1545,Z2357⟩,⟨⟨(R u1 Z385 1),(R Z3261 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3951,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),(R u121 Z2523 121)⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨(R u121 Z1255 121),Z4029,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z772,Z3684,Z772,Z772⟩,⟨Z1409,(R Z4124 u107 107),Z1409,Z1409⟩,Z2124,Z2812⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3052,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,Z3895,Z966,Z966⟩,(R u96 Z1567 96),Z2388⟩,⟨⟨Z428,(R u96 Z3305 96),Z428,Z428⟩,⟨(R u7 Z1120 7),Z3971,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨Z633,Z3515,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4047,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2695⟩,⟨⟨(R u65 Z824 65),Z3730,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1434,Z4140,Z1434,Z1434⟩,(R u44 Z2226 44),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3124 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,(R Z3918 u106 106),Z992,Z992⟩,(R u96 Z1621 96),Z2422⟩,⟨⟨Z480,Z3328,Z480,Z480⟩,⟨(R u71 Z1155 71),Z3987,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1846 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3570,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1346 u59 59),(R Z4067 u107 107),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2765⟩,⟨⟨Z868,Z3775,Z868,Z868⟩,⟨(R Z1477 u125 125),Z4156,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2299,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3835,Z905,Z905⟩,Z1514,Z2333⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3938,Z1045,Z1045⟩,(R u1 Z1644 1),(R Z2486 u108 108)⟩,⟨⟨Z561,Z3388,Z561,Z561⟩,⟨(R u57 Z1223 57),Z4015,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1895,Z2651⟩,⟨⟨(R u71 Z726 71),Z3632,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1390,Z4089,Z1390,Z1390⟩,(R u57 Z2074 57),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2938 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3875,Z945,Z945⟩,Z1550,Z2365⟩,⟨⟨(R u65 Z399 65),Z3293,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R Z3959 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R u121 Z2531 121)⟩,⟨⟨(R Z604 u5 5),Z3462,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1261 121),Z4033,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u96 Z781 96),Z3696,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1413 96),(R Z4128 u107 107),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u44 Z2132 44),Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3096,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,Z3902,Z974,Z974⟩,Z1572,Z2394⟩,⟨⟨Z440,(R u96 Z3309 96),Z440,Z440⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1773 100),Z2579⟩,⟨⟨(R u6 Z642 6),Z3522,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1306,(R Z4053 u107 107),Z1306,Z1306⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u65 Z832 65),Z3739,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1453,Z4144,Z1453,Z1453⟩,(R u44 Z2233 44),Z2849⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3181 u58 58) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3922,Z999,Z999⟩,(R u96 Z1625 96),(R Z2431 u107 107)⟩,⟨⟨Z495,Z3337,Z495,Z495⟩,⟨Z1170,(R Z3995 u107 107),Z1170,Z1170⟩,(R (R u100 Z1850 100) u108 108),Z2625⟩,⟨⟨Z682,Z3579,Z682,Z682⟩,⟨Z1367,Z4071,Z1367,Z1367⟩,(R Z2033 u36 36),Z2770⟩,⟨⟨Z875,Z3782,Z875,Z875⟩,⟨Z1481,(R Z4160 u53 53),Z1481,Z1481⟩,Z2304,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3841,Z921,Z921⟩,(R u96 Z1519 96),Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3943,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),(R u57 Z2496 57)⟩,⟨⟨(R Z577 u108 108),Z3410,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1232 57),(R Z4021 u106 106),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),Z2658⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1400 u32 32),(R Z4116 u106 106),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2081 57),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3879,Z950,Z950⟩,(R Z1557 u32 32),(R Z2377 u106 106)⟩,⟨⟨(R u65 Z408 65),(R u96 Z3297 96),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z3963,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1715 u36 36),Z2545⟩,⟨⟨Z613,Z3491,Z613,Z613⟩,⟨Z1272,Z4039,Z1272,Z1272⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨(R u1 Z795 1),Z3713,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1417,Z4132,Z1417,Z1417⟩,(R u44 Z2177 44),Z2835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3102 u108 108) u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3906,Z978,Z978⟩,Z1578,Z2399⟩,⟨⟨Z453,Z3318,Z453,Z453⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1798 u107 107),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4057,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1993 71),Z2745⟩,⟨⟨Z845,Z3754,Z845,Z845⟩,⟨Z1459,(R Z4148 u53 53),Z1459,Z1459⟩,(R u44 Z2242 44),Z2855⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3204,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3926,Z1004,Z1004⟩,(R u96 Z1629 96),Z2437⟩,⟨⟨Z506,Z3352,Z506,Z506⟩,⟨(R u96 Z1191 96),Z4000,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1857,Z2637⟩,⟨⟨(R u7 Z697 7),Z3589,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1371,Z4075,Z1371,Z1371⟩,(R u100 Z2042 100),Z2780⟩,⟨⟨Z882,Z3787,Z882,Z882⟩,⟨Z1490,Z4164,Z1490,Z1490⟩,Z2313,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z3823,Z894,Z894⟩,(R Z1505 u32 32),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z310 71),(R Z3210 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3931,Z1032,Z1032⟩,(R u96 Z1634 96),Z2470⟩,⟨⟨(R Z525 u107 107),Z3376,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u96 Z1200 96),(R Z4006 u53 53),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1881,Z2643⟩,⟨⟨(R u7 Z706 7),Z3602,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1377,Z4082,Z1377,Z1377⟩,Z2051,Z2785⟩⟩,⟨⟨⟨Z35,(R u57 Z2925 57),Z35,Z35⟩,⟨Z929,Z3861,Z929,Z929⟩,Z1526,Z2346⟩,⟨⟨(R u1 Z376 1),(R Z3258 u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3948,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1675 65),(R u121 Z2516 121)⟩,⟨⟨Z590,Z3424,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4026,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u96 Z768 96),Z3661,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1406 96),(R Z4121 u106 106),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u44 Z2119 44),Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3038 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3884,Z956,Z956⟩,(R u96 Z1564 96),Z2383⟩,⟨⟨Z421,Z3302,Z421,Z421⟩,⟨Z1110,Z3968,Z1110,Z1110⟩,(R u100 Z1731 100),(R Z2563 u58 58)⟩,⟨⟨Z625,Z3509,Z625,Z625⟩,⟨(R Z1291 u58 58),Z4044,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2691⟩,⟨⟨(R u1 Z808 1),Z3722,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1425,Z4137,Z1425,Z1425⟩,Z2188,Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3112 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3911,Z986,Z986⟩,(R u96 Z1617 96),Z2412⟩,⟨⟨(R Z472 u106 106),Z3324,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1837 100),Z2594⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1328,Z4062,Z1328,Z1328⟩,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨Z858,Z3765,Z858,Z858⟩,⟨Z1468,(R Z4153 u53 53),Z1468,Z1468⟩,Z2280,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3829,Z898,Z898⟩,(R u96 Z1511 96),Z2329⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3233 u59 59) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3935,Z1039,Z1039⟩,(R u96 Z1638 96),(R Z2483 u108 108)⟩,⟨⟨(R u44 Z543 44),Z3384,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1212,Z4010,Z1212,Z1212⟩,Z1889,Z2647⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,Z4086,Z1384,Z1384⟩,(R u57 Z2067 57),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3868,Z937,Z937⟩,Z1546,Z2358⟩,⟨⟨(R u1 Z386 1),(R Z3263 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3952,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R u121 Z2525 121)⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,⟨(R u121 Z1257 121),Z4030,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1925 6),(R u100 Z2679 100)⟩,⟨⟨(R u96 Z775 96),Z3689,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1410,(R Z4125 u107 107),Z1410,Z1410⟩,Z2126,Z2813⟩⟩,⟨⟨⟨Z188,(R (R (R Z3074 u58 58) u59 59) u64 64),Z188,Z188⟩,⟨Z969,Z3897,Z969,Z969⟩,(R u96 Z1569 96),Z2390⟩,⟨⟨Z431,(R u96 Z3306 96),Z431,Z431⟩,⟨(R u7 Z1122 7),Z3972,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2568⟩,⟨⟨(R u6 Z635 6),Z3517,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4048,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),Z2729⟩,⟨⟨(R u65 Z826 65),Z3733,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1440,Z4141,Z1440,Z1440⟩,(R u44 Z2227 44),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,(R Z3919 u107 107),Z993,Z993⟩,(R u96 Z1622 96),Z2424⟩,⟨⟨Z484,Z3331,Z484,Z484⟩,⟨(R u71 Z1156 71),Z3988,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1847 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3572,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1348 u59 59),Z4068,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2011,Z2766⟩,⟨⟨Z870,Z3776,Z870,Z870⟩,⟨(R Z1478 u125 125),Z4157,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2301,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3837,Z907,Z907⟩,Z1516,Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3237 u59 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3939,Z1048,Z1048⟩,(R u1 Z1647 1),(R Z2487 u108 108)⟩,⟨⟨Z565,Z3390,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4016,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨(R u71 Z727 71),Z3633,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1391,(R (R Z4113 u106 106) u107 107),Z1391,Z1391⟩,(R u57 Z2076 57),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3876,Z947,Z947⟩,Z1552,Z2369⟩,⟨⟨(R u65 Z402 65),(R u96 Z3294 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),(R Z3960 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,(R u121 Z2532 121)⟩,⟨⟨Z609,Z3469,Z609,Z609⟩,⟨Z1263,Z4034,Z1263,Z1263⟩,(R u70 Z1941 70),(R u100 Z2683 100)⟩,⟨⟨(R u96 Z784 96),Z3708,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1414 96),(R Z4129 u107 107),(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R Z2142 u58 58),Z2824⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3099 u108 108) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3903,Z975,Z975⟩,Z1573,Z2395⟩,⟨⟨Z443,(R u96 Z3310 96),Z443,Z443⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1775 100),Z2580⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,Z1979,Z2738⟩,⟨⟨(R u65 Z834 65),Z3746,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1454,Z4145,Z1454,Z1454⟩,(R u44 Z2235 44),Z2850⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3183 u58 58),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3923,Z1001,Z1001⟩,(R u96 Z1626 96),(R Z2433 u107 107)⟩,⟨⟨Z496,Z3339,Z496,Z496⟩,⟨Z1176,(R Z3996 u107 107),Z1176,Z1176⟩,(R (R u100 Z1851 100) u108 108),Z2627⟩,⟨⟨Z686,Z3581,Z686,Z686⟩,⟨Z1368,(R Z4072 u53 53),Z1368,Z1368⟩,(R Z2034 u36 36),Z2771⟩,⟨⟨Z876,Z3783,Z876,Z876⟩,⟨Z1486,(R Z4161 u53 53),Z1486,Z1486⟩,Z2306,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3854,Z924,Z924⟩,(R u96 Z1520 96),Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3247,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3944,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1656 1),(R u57 Z2497 57)⟩,⟨⟨(R Z578 u108 108),Z3412,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),(R Z4022 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,⟨(R u96 Z1402 96),(R Z4117 u106 106),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2083 57),Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3026 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3880,Z951,Z951⟩,(R Z1558 u32 32),(R Z2378 u106 106)⟩,⟨⟨(R u65 Z409 65),Z3298,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z3964,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1716 u36 36),Z2548⟩,⟨⟨Z616,Z3495,Z616,Z616⟩,⟨Z1275,Z4040,Z1275,Z1275⟩,(R u70 Z1949 70),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1418 96),Z4133,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u44 Z2179 44),Z2836⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3103 u108 108),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3907,Z981,Z981⟩,Z1579,Z2401⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1826 100),(R Z2589 u122 122)⟩,⟨⟨Z656,Z3547,Z656,Z656⟩,⟨(R Z1320 u122 122),(R Z4058 u53 53),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨Z847,Z3756,Z847,Z847⟩,⟨Z1460,Z4149,Z1460,Z1460⟩,(R u44 (R Z2247 u36 36) 44),Z2856⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3205 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3927,Z1006,Z1006⟩,(R u96 Z1630 96),(R u44 Z2440 44)⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨Z1193,Z4001,Z1193,Z1193⟩,Z1863,Z2639⟩,⟨⟨(R u7 Z700 7),Z3591,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1372,Z4076,Z1372,Z1372⟩,(R u100 Z2043 100),Z2781⟩,⟨⟨Z884,Z3789,Z884,Z884⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,Z2315,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z3826,Z895,Z895⟩,(R u96 Z1508 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3932,Z1034,Z1034⟩,(R u96 Z1635 96),Z2471⟩,⟨⟨(R Z526 u107 107),Z3378,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1202,Z4007,Z1202,Z1202⟩,Z1883,Z2644⟩,⟨⟨Z709,Z3606,Z709,Z709⟩,⟨Z1378,Z4083,Z1378,Z1378⟩,(R u100 Z2054 100),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3862,Z931,Z931⟩,Z1532,Z2348⟩,⟨⟨(R u1 Z377 1),(R Z3259 u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3949,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1676 65),(R u121 Z2519 121)⟩,⟨⟨Z592,Z3427,Z592,Z592⟩,⟨(R u121 Z1251 121),(R Z4027 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1921 6),(R u100 Z2676 100)⟩,⟨⟨Z769,Z3663,Z769,Z769⟩,⟨(R u96 Z1407 96),(R Z4122 u106 106),(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u44 Z2121 44),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3040 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3885,Z962,Z962⟩,(R u96 Z1565 96),Z2385⟩,⟨⟨Z424,(R u96 Z3303 96),Z424,Z424⟩,⟨(R u7 Z1116 7),(R Z3969 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1744 u106 106),(R Z2565 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3510,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4045,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z811 1),Z3725,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,(R Z2196 u59 59),Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3117 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z3912,Z989,Z989⟩,(R u96 Z1619 96),Z2416⟩,⟨⟨Z474,Z3325,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3985,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1841 100),Z2610⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨Z860,Z3767,Z860,Z860⟩,⟨Z1471,Z4154,Z1471,Z1471⟩,Z2283,Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3830,Z902,Z902⟩,Z1512,Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3234 u59 59) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3936,Z1041,Z1041⟩,(R u96 Z1639 96),(R Z2484 u108 108)⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1216,Z4011,Z1216,Z1216⟩,Z1890,Z2648⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,Z4087,Z1385,Z1385⟩,(R u57 Z2070 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3873,Z939,Z939⟩,Z1547,Z2359⟩,⟨⟨Z391,Z3291,Z391,Z391⟩,⟨(R u70 Z1086 70),(R Z3957 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),(R u121 Z2528 121)⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1258 121),Z4031,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨(R u96 Z777 96),Z3690,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1411,(R Z4126 u107 107),Z1411,Z1411⟩,(R u44 Z2128 44),Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3083,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3900,Z972,Z972⟩,(R u96 Z1570 96),Z2392⟩,⟨⟨Z433,Z3307,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3973,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1768 u36 36),Z2570⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,Z4049,Z1301,Z1301⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨(R u65 Z828 65),Z3735,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1450,(R Z4142 u53 53),Z1450,Z1450⟩,(R u44 Z2229 44),Z2846⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3179 u58 58) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z995,(R Z3920 u107 107),Z995,Z995⟩,(R u96 Z1623 96),(R Z2429 u107 107)⟩,⟨⟨Z490,Z3333,Z490,Z490⟩,⟨Z1158,(R Z3993 u106 106),Z1158,Z1158⟩,(R u100 Z1848 100),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3574,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1358,Z4069,Z1358,Z1358⟩,Z2019,Z2767⟩,⟨⟨Z872,Z3778,Z872,Z872⟩,⟨(R Z1479 u125 125),(R Z4158 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2302,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3839,Z913,Z913⟩,Z1517,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3242,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2488⟩,⟨⟨(R Z575 u108 108),Z3401,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1226 57),Z4017,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2654⟩,⟨⟨(R u71 Z729 71),Z3635,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,(R Z4114 u106 106),Z1395,Z1395⟩,(R u57 Z2078 57),Z2796⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z88,Z88⟩,⟨Z948,Z3877,Z948,Z948⟩,Z1553,Z2371⟩,⟨⟨(R u65 Z403 65),Z3295,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z3961,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2537⟩,⟨⟨Z610,Z3470,Z610,Z610⟩,⟨Z1269,(R Z4037 u106 106),Z1269,Z1269⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z787,Z3710,Z787,Z787⟩,⟨Z1415,(R Z4130 u107 107),Z1415,Z1415⟩,(R u44 Z2174 44),Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3100 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3904,Z976,Z976⟩,Z1575,Z2396⟩,⟨⟨Z448,Z3311,Z448,Z448⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1778 100),Z2583⟩,⟨⟨(R u6 Z650 6),Z3540,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4055,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1988 71),Z2739⟩,⟨⟨(R u65 Z837 65),Z3749,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,Z4146,Z1456,Z1456⟩,(R u44 Z2236 44),Z2853⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3184 u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,(R u96 Z1627 96),(R Z2434 u107 107)⟩,⟨⟨Z501,Z3341,Z501,Z501⟩,⟨(R Z1184 u32 32),Z3997,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1852,Z2632⟩,⟨⟨(R u7 Z694 7),Z3583,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1369,Z4073,Z1369,Z1369⟩,(R u100 Z2038 100),(R Z2776 u53 53)⟩,⟨⟨Z878,Z3784,Z878,Z878⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,Z2307,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3858,Z925,Z925⟩,(R u96 Z1522 96),Z2342⟩,⟨⟨Z368,Z3255,Z368,Z368⟩,⟨Z1057,Z3945,Z1057,Z1057⟩,(R u1 Z1659 1),(R u57 Z2502 57)⟩,⟨⟨(R Z579 u108 108),Z3413,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),Z4023,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1914 6),Z2662⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,⟨Z1403,(R (R Z4118 u53 53) u106 106),Z1403,Z1403⟩,(R u121 Z2107 121),Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3027 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3881,Z952,Z952⟩,(R u96 Z1561 96),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z411 65),(R u96 Z3299 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3965,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1720 100),Z2551⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,⟨Z1277,Z4041,Z1277,Z1277⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R u1 Z800 1),Z3718,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1419 96),Z4134,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2181,Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3104 u108 108) u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3908,Z982,Z982⟩,Z1586,Z2404⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4059,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨Z849,Z3757,Z849,Z849⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,(R u44 (R Z2248 u36 36) 44),Z2857⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3206 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3928,Z1009,Z1009⟩,(R u96 Z1631 96),(R Z2459 u64 64)⟩,⟨⟨Z521,Z3372,Z521,Z521⟩,⟨(R u96 Z1194 96),Z4002,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R Z1875 u5 5) u53 53),Z2640⟩,⟨⟨(R u7 Z701 7),Z3593,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1373,(R Z4079 u106 106),Z1373,Z1373⟩,Z2045,Z2782⟩,⟨⟨Z886,Z3791,Z886,Z886⟩,⟨Z1499,Z4166,Z1499,Z1499⟩,Z2317,Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
