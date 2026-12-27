import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2437602 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107233392) (lf 155655) (lf 155655)) (lf 129205167038635) (lf 14966989007) (lf 140203907735783)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 4094074901) (lf 123709622509721) (lf 3195139)) (node (node (lf 2214797335) (lf 139652339056726) (lf 2214797335) (lf 2214797335)) (lf 17114325179) (lf 123710025195727) (lf 3162431)) (node (lf 12819095703) (lf 118211393151171) (lf 827433) (lf 3441021))) (node (node (node (lf 172037) (lf 13422960712) (lf 172037) (lf 172037)) (lf 11879686315) (lf 114912858317001) (lf 7584211025)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 450613) (lf 122610379350171) (lf 3260685)) (node (node (lf 10404368998033204142098) (lf 131956697071716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564833) (lf 1843297) (lf 3178833)) (node (lf 6644129827) (lf 972891882211819716) (lf 13355938164155175485482) (lf 11274616837))) (node (node (node (lf 79791760605864921497911300) (lf 16107315312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 5839151171) (lf 1876149)) (node (node (lf 99516071190675) (lf 125356808634426) (lf 99516071190675) (lf 99516071190675)) (lf 104466222637210) (lf 68725987057749) (lf 3277079)) (node (lf 4093878299) (lf 1613893) (lf 7181459523) (lf 3318163)) (node (lf 8412490009117514285188) (lf 129207314768067) (lf 68726792429645) (lf 15436128358))) (node (node (node (lf 1417373) (lf 128653061865496) (lf 1417373) (lf 1417373)) (lf 16174686377) (lf 52232641470535) (lf 1720444884026638398)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 16980091067) (lf 9298167940976408625308) (lf 3309861)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 13208364209366475784230) (lf 3162479)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 9298240007367613317292) (lf 12214255623)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 16040714443) (lf 140203773485287)) (node (node (lf 139273) (lf 109963242962996) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 119311307448473) (lf 3293443)) (node (node (lf 119307280507029) (lf 128657491050586) (lf 119307280507029) (lf 119307280507029)) (lf 17114325167) (lf 122610245099727) (lf 3547567)) (node (lf 1318945) (lf 7896134315035445444742) (lf 7583899689) (lf 3359103))) (node (node (node (lf 1220741) (lf 14362484822) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 132505178595529) (lf 16175194289)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 434201) (lf 999920078253801626) (lf 3211535)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 104466222547104) (lf 1585320401457250336) (lf 3375445)) (node (lf 11476983971) (lf 972891882211819656) (lf 1071986469458493610) (lf 12214255621))) (node (node (node (lf 7379454313395251101828) (lf 17046839422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 1744981) (lf 68726792364093)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 68725718556749) (lf 3195163)) (node (lf 6241394717) (lf 55531042054213) (lf 59930162520133) (lf 3490145)) (node (lf 88859811120685952419553286) (lf 7315497035) (lf 132507057873101) (lf 16912449541))) (node (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 3557187619) (lf 1540282755446259734) (lf 140203706269886)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 12685058205) (lf 69825498701915) (lf 3244331)) (node (lf 6375612447) (lf 1630279) (lf 130857387475110) (lf 3482023)) (node (lf 96768366002340) (lf 8707854109071898132676) (lf 69826572574799) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 11275477032) (lf 1204359) (lf 1204359)) (lf 1053944578930204834) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 1319057) (lf 123157382692916) (lf 1319057) (lf 1319057)) (lf 34638307680279) (lf 1008925627771322520) (lf 3514795)) (node (node (lf 720660063086346376) (lf 125359358771296) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200551866551) (lf 140202699612319) (lf 3342661)) (node (lf 10805829785) (lf 44535120453701) (lf 61030211084387) (lf 3473791))) (node (node (node (lf 188423) (lf 15033573472) (lf 188423) (lf 188423)) (lf 15906349229) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (lf 34638576115755) (lf 1810525) (lf 3326223)) (node (node (lf 120409073901723) (lf 138554169589866) (lf 120409073901723) (lf 120409073901723)) (lf 6644342851) (lf 8302034753247350751392) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 120410416455883) (lf 62129722712165) (lf 14227767301))) (node (node (node (lf 368669) (lf 102264782405656) (lf 368669) (lf 368669)) (lf 16040583343) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 7822230220957683957892) (lf 119860189937736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570860077) (lf 123709890977997) (lf 3211553)) (node (lf 10805813403) (lf 112713432342723) (lf 15906676901) (lf 3424615)) (node (lf 100617059377319) (lf 7315497029) (lf 130307900350637) (lf 1187847))) (node (node (node (lf 385055) (lf 116559507521576) (lf 385055) (lf 385055)) (lf 3691405331) (lf 122060287959238) (lf 2089185)) (node (node (lf 118209782210711) (lf 139652204838996) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705591) (lf 69825498701903) (lf 3424565)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 843877) (lf 3506547)) (node (lf 1400875) (lf 7449747535) (lf 69826438324271) (lf 14630838362)))) (node (node (node (node (lf 1597587) (lf 12215001142) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 12752183446) (lf 12765570287955625001034) (lf 3326217)) (node (node (lf 972865490711117960) (lf 138553498501216) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3342663)) (node (lf 1335331) (lf 119310502125765) (lf 61030076801099) (lf 1187845))) (node (node (node (lf 1237127) (lf 15436226662) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 6107603027) (lf 2072805)) (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (lf 11584825526706189451290) (lf 68725718605909) (lf 3277077)) (node (node (lf 981886983952629915) (lf 139654889193596) (lf 981886983952629915) (lf 981886983952629915)) (lf 13356277955) (lf 6778806307) (lf 3359067)) (node (lf 99517413531813) (lf 129207314784459) (lf 68726792478765) (lf 15033171973))) (node (node (node (lf 1417361) (lf 119856968712216) (lf 1417361) (lf 1417361)) (lf 16174686383) (lf 14564368533) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 128656283091016) (lf 47832446984211) (lf 47832446984211)) (lf 11658617006051033448476) (lf 121510733455517) (lf 3506467)) (node (lf 14832378013) (lf 125908377182403) (lf 1892455) (lf 3359083)) (node (lf 127005875298467) (lf 14832738507) (lf 9298240007368016167116) (lf 11274616839))) (node (node (node (lf 1695889) (lf 125355600674856) (lf 1695889) (lf 1695889)) (lf 4094074931) (lf 122060220711062) (lf 1974497)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11732412989545260630046) (lf 69825364451359) (lf 3391803)) (node (lf 12819112095) (lf 127007083520195) (lf 925797) (lf 3219847)) (node (lf 10994520702001000833058) (lf 7449731143) (lf 132507192090855) (lf 15435874311))))) (node (node (node (node (node (lf 286727) (lf 16912449543) (lf 286727) (lf 286727)) (lf 102816082649251) (lf 16040730831) (lf 132507192058063)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 11363464594523139899412) (lf 119311441666201) (lf 3219847)) (node (node (lf 2214797333) (lf 123159932829786) (lf 2214797333) (lf 2214797333)) (lf 12819292335) (lf 140202833862875) (lf 3277119)) (node (lf 14966579351) (lf 127007486173379) (lf 6778593321) (lf 3473789))) (node (node (node (lf 303109) (lf 14227767313) (lf 303109) (lf 303109)) (lf 11611234469) (lf 123709085573325) (lf 7584194641)) (node (node (lf 5570224147) (lf 116560447045686) (lf 5570224147) (lf 5570224147)) (lf 450601) (lf 121510733373595) (lf 3293453)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 1548465) (lf 1585320401457348688) (lf 3211601)) (node (lf 87650737709102135901454371) (lf 7969930299079227113608) (lf 131407411765419) (lf 11275378728))) (node (node (node (lf 110512261243017) (lf 16912449553) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 5839151123) (lf 1745077)) (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 855787295844155546) (lf 53332555767837) (lf 3293463)) (node (lf 6241361947) (lf 46734143692867) (lf 7181459491) (lf 3375457)) (node (lf 8412526040113556504708) (lf 1053955576194228418) (lf 68726792429613) (lf 15704342533))) (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 1540282755446358086) (lf 17114718431)) (node (node (lf 118207768879251) (lf 119860995244116) (lf 118207768879251) (lf 118207768879251)) (lf 103916399665325) (lf 1826911) (lf 3227943)) (node (lf 1302559) (lf 7822338331541218279556) (lf 131407143297191) (lf 3285391)) (node (lf 1384489) (lf 14832738501) (lf 1957999) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 10200743953) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 14966972615) (lf 131407411994831)) (node (node (lf 270353) (lf 116560312827956) (lf 270353) (lf 270353)) (lf 1499191) (lf 123709622395033) (lf 3326211)) (node (node (lf 119307817394327) (lf 131956025983066) (lf 119307817394327) (lf 119307817394327)) (lf 17114325151) (lf 140202699612375) (lf 3178821)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 598057) (lf 3383707))) (node (node (node (lf 1351813) (lf 14630469649) (lf 1351813) (lf 1351813)) (lf 15906250925) (lf 123709085556937) (lf 16175177937)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 335897) (lf 122060556427418) (lf 3244303)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 1597507) (lf 1585320401323032608) (lf 3391829)) (node (lf 93469629776035) (lf 972891882211803272) (lf 129758144315562) (lf 12214902838))) (node (node (node (lf 237585) (lf 92369177608216) (lf 237585) (lf 237585)) (lf 16040452267) (lf 51132995624981) (lf 208915598770268)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 33539064504365) (lf 68725718556701) (lf 3244315)) (node (lf 4093878293) (lf 55531042086981) (lf 59930162520101) (lf 3514795)) (node (lf 96218610196643) (lf 5436448837) (lf 132507057873069) (lf 16912523388))) (node (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 3557187603) (lf 12617996332616565440534) (lf 17114833137)) (node (node (lf 100615985488019) (lf 128657088397396) (lf 100615985488019) (lf 100615985488019)) (lf 16980091061) (lf 53332690001999) (lf 3309867)) (node (lf 2080595991) (lf 47833655337027) (lf 15503769766) (lf 3359091)) (node (lf 92919873962120) (lf 1695823) (lf 69826572574767) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 12080021521) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 1712209) (lf 140203773452495)) (node (node (lf 1450129) (lf 125356405981236) (lf 1450129) (lf 1450129)) (lf 11437260579116744491030) (lf 1794139) (lf 3547567)) (node (node (lf 972865490711134356) (lf 126458870415456) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866543) (lf 140202699579599) (lf 3162439)) (node (lf 10805813401) (lf 4899528773) (lf 61030211084331) (lf 3506559))) (node (node (node (lf 319495) (lf 15301640209) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 34638576115739) (lf 53332555817045) (lf 3178773)) (node (node (lf 120409073868947) (lf 139653681234026) (lf 120409073868947) (lf 120409073868947)) (lf 5033746499) (lf 6913040483) (lf 3408215)) (node (lf 95119098552483) (lf 129206509478091) (lf 68727060930667) (lf 14228168788))) (node (node (node (lf 630813) (lf 109961363914776) (lf 630813) (lf 630813)) (lf 8781505959783715651750) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 7822230220957885309060) (lf 123158724870216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723570860061) (lf 123709890977949) (lf 3277089)) (node (lf 10537361557) (lf 117111478853827) (lf 130307497435301) (lf 3457383)) (node (lf 127005338443943) (lf 7315628109) (lf 139104396091621) (lf 1187975))) (node (node (node (lf 9961593105864873607174) (lf 117659019165736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 122060287959190) (lf 16980517089)) (node (node (lf 6715326495144419672198) (lf 119861129461846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216705583) (lf 69825498701855) (lf 3522869)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 925799) (lf 3252619)) (node (lf 58827831877675) (lf 5302214727) (lf 69826438291535) (lf 15033171975)))) (node (node (node (node (lf 1597603) (lf 12482723857) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 12282282134) (lf 12765570287955625000986) (lf 3178765)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 9371954918371161194654) (lf 3424585)) (node (lf 2885984291) (lf 119311039013063) (lf 61030076801067) (lf 1187973))) (node (node (node (lf 1368199) (lf 15704342545) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 5704933443) (lf 2072789)) (node (node (lf 83417800140907063963435012) (lf 117660227125306) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399583387) (lf 68725718605901) (lf 3162391)) (node (lf 981886983818403986) (lf 13624713411) (lf 7181492323) (lf 3391835)) (node (lf 125905692598437) (lf 120410416439491) (lf 68727060930661) (lf 15301640197))) (node (node (node (lf 1679505) (lf 123155503644696) (lf 1679505) (lf 1679505)) (lf 11879686313) (lf 14832804037) (lf 210015244632158)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 12685107381) (lf 123709890928845) (lf 3178789)) (node (lf 12684861589) (lf 117111747322053) (lf 7449927779) (lf 3391851)) (node (lf 127005875364007) (lf 15906480331) (lf 9298240007368016167084) (lf 11275395112))) (node (node (node (lf 1302663) (lf 126455112319016) (lf 1302663) (lf 1302663)) (lf 3557187605) (lf 119311441764553) (lf 139654890127584)) (node (node (lf 1253401) (lf 128657222615126) (lf 1253401) (lf 1253401)) (lf 12819325111) (lf 69825364418639) (lf 3440955)) (node (lf 10671579287) (lf 118211393167559) (lf 7584129097) (lf 3375485)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 140203907735787) (lf 15436144742))))) (node (node (node (node (node (lf 286739) (lf 16912539772) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 13893198023) (lf 132507192058031)) (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 123709622493385) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 125358956118106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819292319) (lf 123710025162959) (lf 3309887)) (node (lf 14966841503) (lf 127008023044291) (lf 925769) (lf 3506557))) (node (node (node (lf 565253) (lf 14228267092) (lf 565253) (lf 565253)) (lf 12684992683) (lf 132505178595533) (lf 13577312605488510795824)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 450585) (lf 122610245001371) (lf 3326221)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 1548449) (lf 1585320401457348640) (lf 3244369)) (node (lf 11208532131) (lf 936859236700815496) (lf 130857723322570) (lf 12080021509))) (node (node (node (lf 6198790635083801870468) (lf 16912621692) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 6107586627) (lf 138553767657652)) (node (node (lf 99516339626131) (lf 128655343566906) (lf 99516339626131) (lf 99516339626131)) (lf 103366643761306) (lf 68725987057741) (lf 3424537)) (node (lf 2214830101) (lf 55531042021443) (lf 1876069) (lf 3408225)) (node (lf 8412526040113757855876) (lf 1679437) (lf 110016382146554406048989228) (lf 16107044869))) (node (node (node (lf 1679533) (lf 138548666662936) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 1540282755446358038) (lf 17114718399)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 103916399665309) (lf 53332690034775) (lf 3162411)) (node (lf 2214846487) (lf 8412634141899923931268) (lf 15973802182) (lf 3309935)) (node (lf 97318121824421) (lf 15906480325) (lf 69826572574827) (lf 13422362631)))) (node (node (node (node (lf 1335429) (lf 10201735192) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 16040714439) (lf 131407411994799)) (node (node (lf 663569) (lf 117659824472116) (lf 663569) (lf 663569)) (lf 3691405335) (lf 1008925627905638600) (lf 3350935)) (node (node (lf 88520954912905) (lf 138553095848026) (lf 88520954912905) (lf 88520954912905)) (lf 105015911309487) (lf 122610245099679) (lf 3195205)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 13282160192310947151912) (lf 3408255))) (node (node (node (lf 1613957) (lf 14630920282) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 132505178579145) (lf 16175177905)) (node (node (lf 84672462880915) (lf 126456051843126) (lf 84672462880915) (lf 84672462880915)) (lf 1531963) (lf 120960977551514) (lf 3260687)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 4765294659) (lf 15101321437) (lf 3424597)) (node (lf 1351717) (lf 1663051) (lf 130857655943338) (lf 12483338298))) (node (node (node (lf 368657) (lf 98966247473176) (lf 368657) (lf 368657)) (lf 12819226791) (lf 1531274456545771588) (lf 208915598770236)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 6241361941) (lf 97926681079912863791333380) (lf 7315693637) (lf 3359079)) (node (lf 100616656707747) (lf 7315529805) (lf 139104127639781) (lf 17046741118))) (node (node (node (lf 647185) (lf 102265856147496) (lf 647185) (lf 647185)) (lf 3959873587) (lf 122610110881991) (lf 2089213)) (node (node (lf 118208171532435) (lf 131955623329876) (lf 118208171532435) (lf 118208171532435)) (lf 9298010295745849426076) (lf 69825498701911) (lf 3375413)) (node (lf 4228112411) (lf 56630687883331) (lf 130857387475110) (lf 3391859)) (node (lf 96768366002312) (lf 5436465223) (lf 69826438324327) (lf 14362001415)))) (node (node (node (node (lf 1597575) (lf 12080783412) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 1712273) (lf 126455917625396) (lf 1712273) (lf 1712273)) (lf 105015642742935) (lf 52233044189211) (lf 3383707)) (node (node (lf 972861642219094152) (lf 128657893703776) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 140202699579551) (lf 3211591)) (node (lf 15100813465) (lf 5436416071) (lf 59930565173323) (lf 3539327))) (node (node (node (lf 581639) (lf 15302008932) (lf 581639) (lf 581639)) (lf 1433647) (lf 8855446076609906933904) (lf 679987)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 11584834534455804051498) (lf 68725987057755) (lf 3195157)) (node (node (lf 837756402579759250) (lf 138554572243056) (lf 837756402579759250) (lf 837756402579759250)) (lf 5570617411) (lf 7181475939) (lf 3424599)) (node (lf 99517145063587) (lf 120410282221763) (lf 68726792478821) (lf 14362001413))) (node (node (node (lf 9887797121271134814212) (lf 116558433779736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702697) (lf 14832836821) (lf 2072797)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 68723570810925) (lf 121510733455565) (lf 3293473)) (node (lf 12684861595) (lf 125907571876035) (lf 15369543845) (lf 3178857)) (node (lf 127005875314855) (lf 14027432139) (lf 132507057823949) (lf 10200743943))) (node (node (node (lf 1302673) (lf 119858042454056) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 118761685827734) (lf 2072817)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705567) (lf 69825364451415) (lf 3424567)) (node (lf 10805829787) (lf 113812943986883) (lf 843849) (lf 3449251)) (node (lf 58827026554915) (lf 7449731147) (lf 69826438291503) (lf 15301640199)))) (node (node (node (node (lf 873787397950718084) (lf 12483436602) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 104465886920854) (lf 12765561280206010400794) (lf 3195149)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 1564861) (lf 9371954918370892693662) (lf 3195211)) (node (lf 6644080675) (lf 114912455614601) (lf 13355938164705535475786) (lf 10200743941))) (node (node (node (lf 1630343) (lf 15704662122) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 5704933395) (lf 2072757)) (node (node (lf 83418980732527781374738436) (lf 119859250413626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015911211163) (lf 68725718605853) (lf 3211543)) (node (lf 1286173) (lf 13624729795) (lf 6913024067) (lf 3440987)) (node (lf 125906229469349) (lf 129206509461699) (lf 68727060930637) (lf 15301910628))) (node (node (node (lf 1286277) (lf 125354526933016) (lf 1286277) (lf 1286277)) (lf 132503030833321) (lf 990910679573102740) (lf 210015244632126)) (node (node (lf 84022336846697872777953286) (lf 138551887888456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685107373) (lf 9298167940976811278492) (lf 3195173)) (node (lf 14832345237) (lf 125907840344261) (lf 6913024071) (lf 3457387)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 9298240007368015970476) (lf 12080021511))) (node (node (node (lf 1433735) (lf 128654135607336) (lf 1433735) (lf 1433735)) (lf 33538661834773) (lf 119311441764505) (lf 3162371)) (node (node (lf 18143619768341) (lf 131955757547606) (lf 18143619768341) (lf 18143619768341)) (lf 12819325103) (lf 69825364418591) (lf 3522875)) (node (lf 12819095707) (lf 127007486189767) (lf 7584129065) (lf 3391869)) (node (lf 102816082665643) (lf 14027448523) (lf 132507192090831) (lf 15704342535))))) (node (node (node (node (node (lf 548883) (lf 17046683655) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 14966972619) (lf 140203907735759)) (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148056213) (lf 123709622493337) (lf 3260675)) (node (node (lf 88520954929301) (lf 126458467762266) (lf 88520954929301) (lf 88520954929301)) (lf 17114325175) (lf 123710025162911) (lf 3350935)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 925737) (lf 3539325))) (node (node (node (lf 1122437) (lf 14362001425) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 123709085573321) (lf 16175194321)) (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (lf 434217) (lf 122060556427466) (lf 3162383)) (node (node (lf 102814874558611) (lf 128658296356966) (lf 102814874558611) (lf 102814874558611)) (lf 1450145) (lf 12986944728738600452128) (lf 3342673)) (node (lf 11476967587) (lf 972888033719779464) (lf 130857723322538) (lf 12080685108))) (node (node (node (lf 7379382255801213173892) (lf 17046683665) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 6107586579) (lf 2072701)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 104466155389082) (lf 68725987057693) (lf 3162395)) (node (lf 4093911069) (lf 46734412161093) (lf 7315693667) (lf 3440993)) (node (lf 1368103) (lf 5167996997) (lf 132507057873125) (lf 16107217008))) (node (node (node (lf 918828892453732484) (lf 139648178307096) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 1540278906820018198) (lf 17114587327)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 12685058221) (lf 53332690034767) (lf 3195179)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 15973802150) (lf 3457393)) (node (lf 92919941079177) (lf 15906611405) (lf 69826572574823) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 11274616849) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 16040845519) (lf 140203773485263)) (node (node (lf 1187977) (lf 119858847760436) (lf 1187977) (lf 1187977)) (lf 4228309015) (lf 1008925627905638552) (lf 3449251)) (node (node (lf 119307280490633) (lf 139652607492186) (lf 119307280490633) (lf 119307280490633)) (lf 105015911309471) (lf 140202699612367) (lf 3227973)) (node (lf 10625473221738958618640) (lf 1646665) (lf 1925227) (lf 3441023))) (node (node (node (lf 73735) (lf 15033171985) (lf 73735) (lf 73735)) (lf 15906218149) (lf 132506252353737) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 33539064487979) (lf 122060489179290) (lf 3293455)) (node (node (lf 120407194820755) (lf 131957099724906) (lf 120407194820755) (lf 120407194820755)) (lf 5033730115) (lf 15101305049) (lf 3490133)) (node (lf 55528894275619) (lf 12175256455500821782594) (lf 1941613) (lf 13422862408))) (node (node (node (lf 630801) (lf 100065759117336) (lf 630801) (lf 630801)) (lf 16040452263) (lf 1531274456545771540) (lf 208915598639164)) (node (node (lf 7822122132367603810436) (lf 117661166649416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860085) (lf 123709890978005) (lf 3178785)) (node (lf 6241624093) (lf 97926681115943859833552900) (lf 7315693605) (lf 3408231)) (node (lf 127004935774371) (lf 6241755205) (lf 130307900350669) (lf 139271))) (node (node (node (lf 253959) (lf 109962437656616) (lf 253959) (lf 253959)) (lf 3691405347) (lf 122609976533143) (lf 2089201)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 53332690001951) (lf 3391797)) (node (lf 6375596059) (lf 56630687948871) (lf 7584145509) (lf 3424627)) (node (lf 96768365985928) (lf 6376005711) (lf 69826438324303) (lf 14630469639)))) (node (node (node (node (lf 1335443) (lf 12214255633) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 128654940913716) (lf 1204243) (lf 1204243)) (lf 12752183462) (lf 51133398278171) (lf 3227913)) (node (node (lf 972865490711134344) (lf 131956428636256) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3227975)) (node (lf 8264866511433774596240) (lf 12101424440460528091144) (lf 59930565173291) (lf 139269))) (node (node (node (lf 1122439) (lf 15435874321) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 5839167571) (lf 203416228479026)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 11584834534455804051482) (lf 53332555816989) (lf 3227925)) (node (node (lf 981871590655615122) (lf 139654083887216) (lf 981871590655615122) (lf 981871590655615122)) (lf 6644359235) (lf 6778806339) (lf 3473751)) (node (lf 125905424130211) (lf 129206375243971) (lf 68726792478797) (lf 14630821978))) (node (node (node (lf 1286289) (lf 117657945423896) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 121510599237781) (lf 2089087)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810909) (lf 139103053766869) (lf 3326241)) (node (lf 14832345243) (lf 117111747289283) (lf 129757741613220) (lf 3228009)) (node (lf 127005338427555) (lf 13758980293) (lf 132507057823917) (lf 10201653272))) (node (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 999917878962077846) (lf 2072801)) (node (node (lf 7896026205551489900678) (lf 125358687682646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216672799) (lf 69825364451407) (lf 3359035)) (node (lf 10805829783) (lf 118210990497987) (lf 843817) (lf 3187075)) (node (lf 58827831861283) (lf 6375989319) (lf 110620845065368920025317422) (lf 15301927012)))) (node (node (node (node (lf 73733) (lf 13422362641) (lf 73733) (lf 73733)) (lf 7315365933) (lf 101553901283135817486237712) (lf 7584211053)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 104465886920854) (lf 122610379350219) (lf 3244301)) (node (node (lf 50031738707987) (lf 128658162139236) (lf 50031738707987) (lf 50031738707987)) (lf 1564849) (lf 9371950412022486253726) (lf 3342667)) (node (lf 2886000675) (lf 119311039013061) (lf 13355938164705535475754) (lf 10201636888))) (node (node (node (lf 79790579942186610048679940) (lf 16107044881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702699) (lf 6107619411) (lf 1876181)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 104466222637226) (lf 53332555767885) (lf 3227927)) (node (lf 2214830107) (lf 111063963566275) (lf 6913024035) (lf 3277149)) (node (lf 6641602578041397330052) (lf 129207314800843) (lf 68727060930605) (lf 15435874309))) (node (node (node (lf 1417349) (lf 126454038577176) (lf 1417349) (lf 1417349)) (lf 16174686381) (lf 1761367) (lf 210015244501054)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 12685107357) (lf 9298154428528259072156) (lf 3227941)) (node (lf 14832607389) (lf 125908377215173) (lf 7449927751) (lf 3342701)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 9298226494919463764140) (lf 12080701492))) (node (node (node (lf 1695879) (lf 131952670539816) (lf 1695879) (lf 1695879)) (lf 4094074917) (lf 123709622509769) (lf 3187075)) (node (node (lf 1677910037) (lf 138552827412566) (lf 1677910037) (lf 1677910037)) (lf 12819325087) (lf 123710025195735) (lf 3277117)) (node (lf 14966579355) (lf 127008023060679) (lf 827465) (lf 3416479)) (node (lf 102815948431523) (lf 14027448519) (lf 132507192090799) (lf 16107044871))))))
set_option maxRecDepth 524288 in
private def p2437602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e3b9870e8e1b1c8c3bc870c94bf02a40a980d094bb069c0e14a5b8086044252cc1890651295e0d482be94ab12d43254a53937a1932528c6090cd1293e2f18564949b10ac2984a4b8bda196a524c209057d291e1608a43065129162858668948705d40a88196948319bc49e4a3f887e238a51ec2a910a926be14b81d511d207340e889ab0fd620943d9893d0ae215d447388cd0c82222c154885501c2010c517801d010e0dd41aa84290749256e16382bf02aa256a2edc2a111160b6c19445d78bae26ba2ecc5d900ca176a389c7770e2528ee0ea8296947309b417882b6946f076414f4a218f021d1c2638a210c9d28d617b84fd0cbd28ce206862e89d713ac29483ed08c528c618e8296945f0c14516c0e505311db63b686368e5f00ec397495f8872257a132c26704ca227a299c5330a6a249a353c7770d4d28ae19d83c293fb18dc4fe846294530c0433447618eee1d82513c369144d1b0603980dd0d5a1d8c3604a2781aa119a512c311053d28762da864a8e5b1dd439649ed889a25264a4872c8d8b1dd4362471b8c6a113a32ac7750e3514be414852d0126023c02b805b13da287429784e10caa20e44eb88110b16208433fc47b12a114be297867e943b287440c4a238c7e20d2510c1470a492876297884100ae016c508867909c127b6414852f13d9280e33788408cab15c42ba8835104211ec50e452f8a5e1154501452f8caa280c02b805b0a5d287e320883494071614501882089bb287c41a8a210cea287c41a805700b6137433c8a218af2210239ac64b0e6a1e0241ec095012616bc2da862f0bf220f250fc63900ae016c31f84de943b15d450e47358eea1cd42314a1d92ee2082501c095011e15cc50183a892ef025404789768ecf1da43b34a1b82322032355c6ab00e5285e1ca8522942b01cc35687630da6063a4efc2ef06511d2e15589df10211d263a58748942716cc3254a01803204cc4f5452d94022104296880d0126023c15282ab142914b650b8a01108214b4048808f019604642448a12942f285c40a4a19859e193a50bca011082024c04782a1054e285640c88110ae6275c41c4a018cde2804296807900ea1474267851e942716144104a018a5a280440c8a118122023c15082a5102a203423e80cb0231283e4de864e941b26f432d4a018a5a11543218a011029282e292864f14131df43a24a0781d2273a296c52d13da14b431c8579106928162f3865a94070dfc41c46f58eea1bd23a8c7750ea12806048808f055220344ffc0e9022d14b6296805b00ae138427f84de93fb1ccc3bf876c8a5b01e403a805b00ae14b428e866d09c125764ae89f281af035c23249fb8bc618ba4fcc437089927de2f2865a93eb0bbc32f49f3886e113a4efc093011e0a944ef49f183b215b24f7c1d90ad527b633a884093d70f0c25749e98126023c2c081ef1021279e2f289e589da196a4f1c4410cf92566260864a8d0316d4326459f8ef21a021e4c95900e50ebe2d0859f07920eba34dc69b00a92786049809105420ca417d881893bf07b40ea881893bb10dc4edc0b7089d276631f88248cff19e4420467d8cfe19f2297c52f09c11d9603985f70d5e1d043b2478986760f5c1b346958c9e1dec34a878912a5275e0ea81ec93ab18144e2c1d70acd16261c389c48b070e142c1856508f2181430180f1010d160e00d83850aca15ac30281dc8afb160c2c4886f0afa23522c4c5890af621e22c1c92111b6160c43f49d3832a045a4e8c37d0ac9273e23e847492d318144b449cd83da09142b349cb836a27260e581ea938f073414d49c58c0615924e1c2f1134d27063e185b50f7526fe32589bd92fa1dea4ddc9a7137325d423149b78eea1cd24aec95d08c51cc63c587308e0701cc17c86ad0ec61c0a1f8c3ef07e1263e0128021131d1ac613083288d1b01cc34686b0936b0b3c15b472b8e561dfc3a245f38be6196a4d9c4e308f126c609982c6935f175403349ad860e0a62347c68f0e5926ae17d8298935307542b349a789da197a4d2c37f0ac9268e32d89a192fa1d0a397c24d010d1a46397864f0d221e124cfc4f10a520fc61f8865a8ddf1dfc377499d89fe11ca4cdc5e70cb926662f685608d8f1ddc36343fb8cbe0fec32e46c98ef21b224cbc2e10581265623183f90cb5264e34a87890cbd26460128021086e11424c7c4c108a51df63bf877c931b075414d4971804a00844b8461f8c3e192a4c5c30112a92626274865e930f143423c46f3899e12aa349c6930de5261613081ec93071a4439749818efe1caa4bfc1bd03d125f63c5878892f7142c23c4979896a193a371c7730dc51bde34a86f692df0dfc4b7497786be0eaa4bac7350eea1e3a4b9c37f0ad51c5e3b9871692e310e4228496f88f611d23a6c78b0e992596206896492db1854206808692d708242d649698c06021a4b3c5350b6a16723acc78b0eb12596128808692c70f6c25647538ed21d4a4b0c1330955257e1a4844c92bb1cc434a872892b7169c2d6823107b6019a4acc6a90d070154341869c8cfb19f40044957877e143c253495585b60b024a9c2f10cb925461bf8470929f0dd44a6c3bb067d252e35480729293192c347c68f0f01251e0e7856a928b03a423a494386fe25060ea856a927f22542b98898927b23a42b988ec927724ec48e8573124124ee2b885791251) (ReplayFast.packedGroup 6 0x1e3c3a386d112960fc40c78528955f059c2924a9981720a0a36dc4f109e6130450c87810de21cb42498267059e0a9c40787d90d4e252c36d86c9087a1fec0908a9900a202e42a28283155b066c0d84aab8166048221ec43d0166113a4cac4fb13292aa627d89b90be52a562788a94954f22642f38894954b225c2f28898954714e429b859e954313b45484a9f8bda245221dc43b087a167a54ec1a90415265e17a8996953710dc4804a9990f20aa442584e309da21cc0748473090615fc4374a9789060dfc23a4a9587e2148a549c43b0a821ab2548c43708c92a3e00a801100752a362fc856495170d042284a89887610f433e4a8781d2044a223c4470d092a1641b87f907912a0e2c588d4950311f453fc0e908e5106620c852294fb03a414c4999886e1e3c3c9872d136e26643564a7b8e92148a4bac9750cb529e629d85ed0e121e3432d4a7187fe10c252fc2f505e60f2252ec0d5053120b6046808b0a511c1e41680150022004c38349998e92118c1c8852280130d34004871087230cdc1f6844f089a02cc1c883cb1331291e133870893330d3438587130cfa14fc1b9499785e61b02404c68b0da50fce01a83f306e6002438c434b897e0d2c2264805911e139444648018d9e063a3fdc7fb05460a9c44247fb90d20a8443547f78fee1fec48184f511e91fee27484ed11e51fde48d890109ca243a3f8c5130a2a00523f3c40108160ea23f1c20912b50e7e1cf862e8fbf1f7c43582ab109d1f7e15282a310951f6e45785b511551f5e0eb856c880f021420385ad0eea082a3e9c40b080e0cfa07bc18301ed10d620084348f97102c1c647b7926616d449247af82fe04d23cdc79b125e16d4490479f85e2197a28dc0810a39145e28d80830a2d011e04780468f3716cc2dd891e8a5b244425a8904893f14b426a849e8f1703bc14c477f86760d5c3bb4779807a00ec2b647778b4a1dd42f041bf834e06fa24fc49f09b2019c3bac5a5044e16b20dfc223037d00763e3801c8ee71eac3ba47718f961dca3b7c7cd0ee11db63d7876e8ed71e9c3b647638f3e1daa3abc7c10ec51d063de87568e771e8c3a047078f6e1cea044c2fb132d021e3cd8706806f009c01b40498056291a023c0270091011601380448083009c023401f8112007a017c0890081007e017801e808300bc0204015802a021a009c013010d00460088086803b200400e47758fc600723b9c80500391dc6404801c8edf1f9c00e476d8fbe00723b5c7d700391d8e3fd801c8eaf1fdc00e47418fb6007239dc7f100391c1e3e9801c80fb01f400e407b80f6007201ec03d003900ee01d801c806f00dc00e407f80fe007201cc03900390156383805480131c1c00446d78e0e1b5a34cc7070d3101ce3a080728d131d0434446d58e821b52361c7410d851a863b186a08d171d8c34546878ec61a1a342c7730d091ce63b987568dbf1dcc36f46bf8ee61afa35bc7730d6d1a5e3b986968e3b1de438e46e78ef21b9a36ec7790db91ad63bc86b48e031ddc38046e58eee1b9235dc7770d751ab63ba86ac8e131dfc3b646fd8efe1cea37cc77f0df11a963c586a48db31e2c39c46af8e121bf231bc7710c6d1ab63b786368d4b1dac31b41a38db2068a039c6af00e51a86356807280ab1a9402a469f8d3e0152345c6a100a9002634580088d131a2400446878d0e0022342c6850011160e00a858292db14ec4cc441d807a25b20c7c08b031d02f601080bc8363008c0d840dd806203720e4c03303910dc601a837086e700d41b9434d804a0d321a7c025069d00fe046841c803f007c01f441f811a107a020c01f008102ee01080ba948f088c52e4435812a10d21c6c03d07190e2601e8388871700f41c54049806e0122218c095086110ce04a8432819b00a406640cf8052033a068c02901a1098e0498262808b00dc0224047806e011a0cbc091032d259601e896481e700e407940f5807203d207bc03901ed077601d81dc81f300e407c4363805a0d8a069c02901a5071601581c483c300ec0f041df8076077a1b3c02d06cd0d960168364838700ac0e141c1805607020dfc02b037d290e0488a42945700a452f49af87ae28aa3c4c02d0f1125a602181168fd70e1c2b645db8bb61fac47345db8bb60bec53e47eb8bb6291c4d788250fd60bfc4b482fd010e15941be857f1199291e2ed82fb114629ec476857911cd26be2ed82fb14e11ece2b888e88ed313b43aec9e5134214a23adc7690eb9176e3ad8323135e176c451475b8eb619e441287eb14f21ecc4b4826106520644523475b91da26bc45185790eb5299e02181188f6729fc13088ed0f66161446647b38f661fac5408a7f0646299a540ca7f04c224f253fc9af114629fc466857f0eb529fe4d788a30bb629fa378c7750de129fe53c87b30fd6299e412856703a6299a53cc9af14e3228c47485710eb729ec47346a98efe1d6a2edc3250bb51a7653985ef00e61aa43bc869d14f229c253ec8a314f71904150888a94f316e42db805494ef0d5419f4a678ace159452b837d06f2299a53ac5c90b96019a353c6a700e529ce26382d70c9d29c6326864b05ae0b54262805494df0bdc536c4f30cbd299e533808694d719044734a6794ce0b02351c0550e821a8a534c15d0a61299e096801c94cb16cc3264a63896a238a530c9f7137a284a2cfc59f0011)) (q (ReplayFast.packedGroup 6 0xb54198c5c30c990b3629c82690e11086e28986130cd1085e02183a6842b004c00a8038834313dc2f940a1814200fa06ec5f90acd028633c83d6807f0f5c54c82a710fe00fc2a780dd0fb2203c1678267014206843c0877b0de21bdc4be82b5056e17ac32e83fb02de17944a586c90dce04743fd82a905060b3442580af01660654543812109ea21ca0d0c4e30fb21e8440782cf04ce28643268629092a1324265868b0d461a0c36686e103421bc43fd82a9109629fc43984fd09f6252c2f5878d0df20adc35a812083431bec3c782b70bd60fec0b7894a814303743d0880f059e099c32f878f0f1a26dc3be86f9143218a415b84b90992132c43a868b0d9a02843fd82a910962a44562411d8336085c0fd40dd90e21e8440782cf04ce148406e865f09c612ec3bd86f7056e046c3fd82a910962a0443984f50de621d206ec2cf04ce1e3c3c686f10efa1be450c864d0c520ad415b85bd0b76050c34586a3099a1ae437084970d5a06840d882830552047201fc87f01ba153c32c84e305e221ac17982f510fe1f643d0880f04ce1484154884b14fe21cc27d84f50d1a1c642f38871086e2b0c3c0872d136e1ab427c838f0ae600fc21e89f9132e0cc41b98466807f2b0c3bd86f70f061d9c3c086f105e60bd43468727156e1b2416782670992132c560803f0b7e189410d821505062aac15c45e7959a21fa06ec87f01ba153e154884b091613e206ec87f05521e5406e87810ef626dc4be84f90cb6178c2f3887b134a153a06ec7d9101e1e84349884b05e221ac17a82cf04ce28643268629158612e426484cb0b7617a443a86830d46196c35e86e10f1e0374562c87309fe29fa06ec9b7086e03743568283033b06740d8479590fe2b3443846af8af221e227cc58510dd12ee167864d0b762aea24ac4f909ee0b3c1338a190c52125425d84bd056e1a0c357894b0f2a17aa06ec43701660372561ca190c522b0626584c914bd260e3bd86d909311e1e3578786823b047c08e80bc8c6f260c31b4abf886e21c2551c94b15461a9254cc2a7110219dc1eb45eb85e617ac32e4a63832a12044ff49ef8a761c22404c0550e4d0b3613382cd15310b4e26382d30c9d0d3e1a7870f0d3d18a616885838b7e19321ebc3d70c8e2afc44e88910cf618a427184ed111a160c3fd46298c5221a432f878d0f261df43a4858b1112204c3d2889110d215dc44a89ef0c0a180c53188011116058c260864f0c960aac16882d3101127be4348577112a1fec155884d0ace15940ed837d145e2002314c89105e2221431484e309da22342c1c81510d2162c2bb8889112a0dfc2c189ef08f203bc3b5462990d2162c314888894b316e4326462985de22444348ac10bc618a432d8a630f1a1e4c445877d0e921304327852505922962560c2f1110a21a42bb889505de1e9c2b3856503b2076c1bc837d0ef22004075829881bb03742324ab5860a2ad21ebcabf113621a433a858711310cee19d83d706c92826504852a8c43188450c4abf80a22ace1538882955b10e4226436b86d61b72376c1a115651a4e16786ed0d2625f43c3865b143219342f484c9099616fc52f454f90e6153c2b246dd8882118a36dca81104d1a8650c8a090a45153e1b484eb886e118a19bc33706e5051620283c281472b2c253405195862b04323867b0c3a0b3c13382a70552203c3ec884b014621c42608a190f021dec3c286f10dee25f43a4805109d221d455f865d056e0ad411d86da81472b04323867b08920a9c3d0880f05420aa4167826701461e3c3c686f10efa1be450c8a730c9a13140a28abd056e0ad434f86b70dbe153a0a2c44905de0bd417984ea81470a9c35082a90fb2203c15087fb0c3a0b3c0518a190f021dec3c286f10dee1d24028c65f05e60bd41338a950a4614940a28ab70d4e0a0c36e86cf0e42063c0288053027e107c15c857f1559028e32f82f305ea0bbc32d844910961f6440784c5098e29f443984eb0f021e144db8749014502e626180b913e52b0656282a70cea21fc2bc8ac0896f12dc08e849a959b15e455d4acb82fe12b2564c15301520332563c67511612b16153888095870a9c43b4abf85e22afc4354ac18c7221e255fc4ed10e60bbc53e4abd85a2193410c82b4956f0bd4179894a90131494291818f079a202255ac30310012ac632f82f305ea193c3258523152a0b441e683c894c7160431f8892933f0f542184801902a004400a80130ed51cfe3698165031d1b462608a62828b20b454a85250d4e0514400416b896a13a450c89bd0cbd02860b580a102411aee3648120899b1334345873e8a9f0aa410c86b5017a0a0c0cd854e8d6b001404d82830a9f153c0d846a18ff60aa455b884a8c431e143a485248833131420c40a38146267c1fc818f08d2118c36784430d760372051c2f305e20bd4350868d0da61c9c0c785290c42107c1ca846908c6028c4cb44eb90e221ac4258ab70fb21e844078267059e2864539864d098a2ac432d878f0f261bc44db874914fa21cc27586b50d06087455a44eb8d7a1b444a5818f09d52ac6539886b10962adc3ec87a1101e29f44398ab10d06170c55dc63f10f12ac635e8ab1129626dc1fc8ab988d2118c05180dc956f138c2768a8110e52ad614180bd0132110c23244eb8a5213ac1f6844301ba11a220ac4150a512ace2cb81fa9563) (q (ReplayFast.packedGroup 6 0x4c3bc405b80ae1cba02cc01314e9015e02c883513b2016441a8a1f1022211404885af00b620c4260844900b22b4c410807900ee01d432988010fa20254049808f0f320a8415481ed103220340ea80571072120c2b98829108210dc317866f0bc621244f284ed0f1e2664396827b089d287e03c807700ea194c1538800908b18e44224a0385a6297a4f0c4e9096a148a412c98113f1207618882968ca7016450f45f3803204d2048c059106a190403c807700ea2004501882500b620c426080950122023c154880d00ae17cc3c0872d136e2b4c4108483105210dc4f989f9015e0d040888a27074917ce02d8831140620942608a190ca6207416489e089e313c42f949478712251a508c2cf0c99280e02c8a228383069c0e049e98412169a02cc059109215e4501483d839a0a5a3bfc01701a11cd624480cb14cd1c1e1838a3a8a3f0c1c14b44ff8e121cca26ec6010acd016627f854500b2160440884dd13d113fe27f864310490cc6168833089ff18f4422805b106213042bc884109fe1e343be85710c9620f441c44ff8126024427f82db0652016c41882ef0cba269c38344ff80b620c439a88190a3e178c4f284ff1051147e2b8851f10711cd602d8831103a254c4e187078bc620a456985711042269441c4559941e1972297c4ed086e130439a441589e2105228fc58115a1137626e81c289ff16042b8857f102220e44a1882089bb024c04781ef034a07b2267c1ef03da06940e1438b867a0e2a02dc091099e025402d882509ba20842428531011e01d403c8671159e147c31f8835142220645618a63158a20e226ec6790b0a21021acc3590efd133e02d8825099e137202dc05b0ab20254048807700ea01e421b8439105214bc383848109fe14c202dc55900b6122c569882095ab197c0b8846495a7024c047807700ea01e42ba857f0b1620e441a881113ae07bc40c81bd0542200202dc6711092156433b8845012a0244047807700ea01e433c884100b614bc2988acf09c61c1c25c861f089e02bc08c461f8e521cb44be87810c3e196a265c4cb0c9d0d1e26483470899015e048808f00ae046408b80a701a12656398897d13291d2e34786fa8ab320342ac88350ae21d2c41c4559901a0aa42ac4acf812a0244567853095a326a44084acf89fe016c4144acd8e46107a565c1030a4927b62d989ec943712e432549f58982284a40aca5703b915663208814810f27d414c405b80b620842ac883908be024c048808f00ea162c3a58811101a07b408c811703aa021a4bbc119022e021e05380f880b715644bb883908be0254047805b07520eac19c836701260244047807700ea01e43a5880d022e046405380f90196021c0ec880103da0a9c40849778ab220e404a8091011e25dc1d483ab104a0da41a0843715961ccc4c08451015e1d2c50d4acb886e156441c8091011e119c06a8117158b1d2c406455988be156404a808f00f215d44108225875208941d54ac38cf215bc42042e5841216aa171c2e305ca019a560c2df02560582557c50d025e12aa223c3e702be019a222c445088d2aae0a881369533074c2b34701859e0b5417c87010d352a3e1bc856a950f20640098011002a1dca3b1c0550ebe171236ec80d002600540088762892b0cb436e400b8016125210ac00b042912ee00584ba94eb002c54747e380161f8a03ec00b00f9127e005849e80f7002c03d4039801600e203fc00b00fd00ee005803a807b002c01e477980161de22ebc00b0bad256e005895a94db002c53a40678016019a4cec4f50cb5266e111820a82b305640cb499789da148a3e6c2fb1475153e306854e8f8f05ec07a47c1887e139423147bd81e20a7a3d6c9b715411ad60ef824f0d69017e21f805e8f4717b432e405f89ea1192016c18914b500ae27a865e805310fc2728464804f13044fc400f8bfa1692005c00b0f7a00a4013802b0ae21f0400787a303aa07aa007c00b0b021ef2006c43708cd002e014800f001a002c320876b00be007401682a70f4607542b987568f5714f429f86848f4f129c20785a48de3183c287866882d3059c0b4865e805b00b414b8028805b00ac01685570b5e0bbc007800d001618e43b8805f003a19043b58029004e0c1c17d87cd0f5a0b3c01f864d0ef607ac4be81d50de1017e007800d001619043b582a700bd1e5607489aa8ecf03a4240899c8e330c4433443ef8a560fbc20f46ff8972193a37dc4390972113a379c6df03611bc64cd87568d6b091c2d345e5840e0c4c163405d8bca1972014c05d005200ac35a87a705b60a2235ec5ef0d4d160e16a85828d2713a432f849b05de046c160453786fa0e9202ec7ab00ba003c006800b0ee218f4349405d8f56003c006800b0d26191c3d5805d0f8e19043de858100bf14dc3d1405d80ba003c006800b0d2600a4015828880bb017c02e86bd05d91b9e2778aae8d7b19042bc87bc85b31a2c37f82d88d6b0a843d5469385421daa314c2e1057d189616d82be8bd70bd453645e9829e052c4f945e783a6095412945d183a20c0c14e454f840e169a29cc77d0a72192a2a4c5f9134914e64c087090a92113229bc027005613ee13081ee89f314dc29c867c89ef1a943bd44bb8ba2173c033423780c601842ef422586720e320fcc2c1044a0b1a0cfc237033e07e224ac4ab095e057c1ec806687f7) (ReplayFast.packedGroup 6 0x15c536441d80ae1072022c0570089010602b804092cb015c4b2406780ae019a4a8c21f05b1206602b82bf0582080409580669013180c3b5c37d0ad11d9602b84d909aa019a171c05705c51ce6118822f051103ce2388479090603ca395c057053615ac40c85668dcb1024339c4af12f6129c330c1570429188e45685731161187e12781dc8b7b006400b836700ca070a2d0c5ab0b4a092c10544858492082a23fc01b077a0832217c0ef053d0abe30a8668842b05ec4cd419f82560b12087c5ed112d026602b8ae3113a0bbc04c888d055e224423f85e304a2043c44c893f0af2161c2c2889310d2222431f863906fe222c44d856b0cba13040ea878d110a1df41528a13109a225c54b860b0302038c10a410f80ae11fc12885e3055e224404c888d15c6227417788130f4a187408789651002103c2c485fd081211e42388895112e15c42ba87a3112622243c7878d0c7e18e4241877d0d52222c44d884d09820a940cf888508720bec0778a15111d043e0c2818102fa11cc23c8485109a120c44485750afe162c44a889310d20e142b1826103da07a408781b7085d12161528305110911fe15788910132223423f8895127e15d42bb8ae5111221a45708429090a21341528ab511091216241804304c20c840f681170302016a23fc057055e224404c888d15c622744d28ac30ace159444489bb049a0e1c1c285850afe22143fd88011132224c15281cf030205f431f8639109a1dac445889b015a02bc05f85d715c2104c21883df0956223c4f0872b0df50abe04c888d055e19e444c432d854a2212157c61d0b0a24fc44489a508fe094456e895081332b8c44e82ef10261e9430f85e304a20abc44a832d1122168444d865d0f1e1e34396877d013215e42c38585112621a431f87651116192c4f989f90c9e284c2d785bd0b7e02bc1a0814b112e1a7c2ab860b0e1e06dc400834d030205f4195842f815a1daa04ccae3113a0bbc2f18895065a22442d0889b0cba1e343be878f136e1cb412888130f4a226430185f91002225c0c28179085e224c31f87651116192c4f989f90c9e10dc2dc85b702961a7c35b870f0e7212141c98467013203fc05d4485869a163400382ab017510be44d85450afe2a1432288890962121421785308b4318e444985790ce62262196c5e315c6227417784ed0cc21e3c4db832d113618ec31c888b112610dc55085790b02118c44c886906d217e42b5889703aa14d4442828d0d590cb6571889d05de178c27686610f261d243c6877d0f1e26dc396825110261e94196888b0c7e224c2bc8a85113212c425a8603111e20040c2817d09550cb621b84c108c6192c227844d0a46193c1e883930c460fb420f821f02962022157c61f0bc62b8c44e82ef10261e942b885730aea224c31f86391116226c21b865d0f1e1e343be86a9033e13043b28890833f1d44396864b089e113432783d1043e052c34d869f00aa1b94387875f069a17142a08a93065a0cbc2d08561055e067a3b2c639113618fc4458251096212e44478765158a129a3b2c1850ec9187e30f899f15bf19e444849bb8ace0c1456f805a933f267c2d78ae3113a187c17784ed15ca225456185670aca0da4573889b0c76222c21b89ba95cf0da4571889d05de14bc4d3888b0f1a18fc3be88930c9629542bf84b1111e2224255837d02fa016a572c5af15c622741778571112618fc31c85c71116226c44b84c1137e1e8a4cfcae3113a187c1778ae1082619e444884ed133e22542b888930c7e18e4445889b0982148c4d089a6933f104c56185670aca09341ff8801060a05f4571889d09da221417f8675110e226c3cf87930e92265c4f084b1133d2b8618f862e8c3f2b8c44e8899127e15e42c385850ace1594570889310d222240e7805b0c7e18e44d483790ed606040be81791116226c44280ad086e0a94057884d0086045c245889109da130430f844e95c7199433788990ae62254185830910022b862c2856506fa222256fc56513520df4434858b11112b762828507100103b6076807a933f12ac44743fd87fa267a56dc2f104da0a4a56cc0df00f52836506864a95af0f5c4434ad38306061414c4ad1839e07aa567c1db0acd2b1620484ab02fa2002561c1850ace1594205805a8ecb140440043f592fa1b6432f865b093208f41fa8764953b075c0d54a858c9628742dd88970bf2226253ac88704da2212531c3d90785289e2728522944710dc50fc4f70c95285625784a702ae04d24ecc06109c1266e055813492b7015c00882148da31b4447284b91205212642284af094e055c1ef84e0908b0ff41ea843290831e2425784a702ae0f8c270483983a20a5a41ac057040e256a418c37b08e11dc602b8013002a00443b84829871a20861d383a907ba0d9a40cc18112c9204602181ee901b010c0f647d1849e01623e3c0f108e5016602b80588a2b015c28a87f1002600445438799807600e414f43918c620e42050c277014100fe32b803e80a309dc028475780ae054c033470185ae1c02050c1e3014100fe13b803e80a3195c028472f811628521f9c7bf15090cce19983f2880f103c20346ed8c0a2a62329c6090ad90e2e10c86ec834f091c54e4095880a0e2a049c1a7133502461d383ff0755023e02b8013002200543ab407993a201d203bc0ab0f8d01d602b8011002a)))) (q (q (ReplayFast.packedGroup 6 0x2862277c43713b6148c29584ef031d278e2768a4a801f171c00749dd813607ea347c44313c5132e50c868f13b9024e5aa80930b550f661b484130741054e0088015142a2f6403183d90995033e2f189e4815302a40a980ce8c6f18dc2264be7954221ca5b9cb73126d2f9612681e097c70f9c2f04bbb807a01fc5dd4b1f80262c7a5e3c011178d2f860d2803a957f2afc4394095812a11ca5a0cb411171025623880950cc12f7e589892497bb23ac2f688f08cc3129c33084ae97b70c243344a238982288a5ecc40907852f5e0aa806697ab228c44289db109d2f4e2ba88b68dcb10343724775877e1dd20bcc3070cd1045e0bc8181022d2d7658b8b5d11612f4612d8328979f0f9c2534bcd862a2e5c03d415182ea054459d4bcb825200441d8806697930f642574461877e11825e3c013002a1d025e2cb7f126127ae59d801513d51f8e18987e300f92e1e1e08b868ccf038c01c42bd8cce0af425746998d321c425e1c887055221425e0c899177f0aa44314bbd87620ed41c64bbb88660e8a230c77508c12a2617383288f7b2a243de867c85cb17241724bb988020fa25dbc2670d492a1621b88a28f33005c067478b907a1e2c3cc4a03919e13b44694819811a022c29543318662280a390c07f0785132e09a84aa85cb0ee41724233837208ca230c76515090fde536881885af1c8420f422385ae132a0e0c22303810cd61fb8461066a0dc25dac2fb057d2ece1bb803c97632bbc14c4baf854a21323c8c75b0f212eb607080389757230c2b988c69753222415088a0974f222c15088a2974b0b3c13382b497470a9c155884c974321b4151889e973f29b457b4b9d85ba089c15f4b9b8eca12aa466c8cd0982234a4dfc9bf0cb92e6625584a702560ed40334b97826625840fc82c1095e1d94509815f07b2138252cc131001707e400582c0929f253c03f4a1389a2284a007c3bf001d0b5616a8a58972b0eec00a49d980ca27625c9c1b905ce08ca5c8c015026212ba5c7c03d007211da250c4a103f21d925c6c8a90982228a5bfcb7f12292e2e03187af09592e262608a0c970f028c3d38b5500292e1625682bb0b551dce01c803b05420a743b94b8382620b1a5bccb7911d92e0610482c696ff1304475451b810a146a5bec1db052d2dee5ab88e896f324d4260891696af2d5c495476d8eda161400e4b7781ca256a5bac05912b60a725b9c8c7007e22625b8c0ab00712a6e54d88f08f4f0efc3d34b6f840a06aa5b6c8bf09da22ea5b5c3bf0a02129a5b4c2b516cf05b409041fb85720adc11c81fa96cb04940334b638aea22b25b0c82d105d2d7e47a84c111c12d76136870896b701d43eb877881af035c44f4b59814e00e25abc4c112252d562d2824b0b552d4e15082a9109d2d463c6879e969f22c45a6c2a111312d2e5a1807c969304bc03d456f915615bc4584b47881226ba5a2c2cf05712d0e10285a694eb129c59f84ac84cb099453a4b4185e2228a59fc17f16390a7e0ed829e967b04bc008436586760d941f184a69677004409a4b3987c6116c1b34b3791560a844494a1389a6019a2d9ca130b66192a59ac8ef086e23fa509ca191132284c44b4b2f81062cba599c57900392cc60dc82e705112cbe042831a965b055c0be8134965722ac152885c9653237c2ba892c9603099c5804aa5954a22722d9c8c50b66231a06bcb151176035c428410f821e2252593c8b505422272592c95b01de0e0401e4b2386720e22590c9310bda24aa58fc01100392c760548b1c84a31e6c12889228b630c4c18a801284a324c42d889348493094412485a6963b054c09a49b584ce26d258dc43716332294150888c962f23b421b88fc962b22ec21b88b896132c244734b13923e17b448e4b11927223fc276891896172c2c47b4b0f922613b447c45338a66247c29d891c961b24d42bc8922961713b44884b0989822442583c57511112c1644c858511112c0e150829b150d067e2d385c913360b8c0cf4af982f602ac07c42ed80c601941764af3837a0a22578c01315e51fc61a883a507aa0cfa3f5c1b515a11ef613a86a48adb06e414445158f120e92289c66f113110be21785130cce198c28a81db053e1ef423787d6885f15b400b8af1085e0c5c18c8ae6885f2bc43348563085d15b62b68669134628dc57c84788adb0c5c18c86650fd62b9c03a807f0fe20a542b64b01859e28443c382b6906311ec41847f1802a0e043f8476b8c261daa57fc31915fb039414e4af9870a00f24d1c0f113451ef63de829f085e268c57c80388f7b0c643de4afb8fa215aa57cc3850ad92bde17d82c095eb07543958a3a95e7004400a876e95e303bc23c4aef860a016c181895b05352bb6306860b12b52bae301860512b52ba636f869e95cf0e141c3801100791fae0ec80130c261faa572c58710f52b8e3be8a5495bb159c0ed8078958b0ffc1c44ac383b60c5c14b49a38c2618544ad47f18fe211e2293c9a30a4d27f621b89fc956b090413146bd8be21af224ec4b909390b9e17482e700cd2a1625584a702560ee40334205840a004a536c2df05ba019a4ddc2fb052d0af615e8484933f267c43c85771239267e2b8858110f5111e49185811101015e02b84468017015c00544bb80ae12ea3f1c0570fc5004e02b80128023015c008401580ae00523f8c0570fe1175e02b85d69337) (q (ReplayFast.packedGroup 6 0x1154331812f095e21140a984d50e420de41d0412f82a6198c1578151025e0044309807882a3054c09a84a3067e115426c81f9042a198c26a8a15165a2d540ba8a370ff625a45c941359276198c25584a703f20abc09a806102a2300c59d41518cc612ac09a806502a6129c422808302fa0f0c1bc8151147628bc5c54151894e21141d18459074104d633184ab055e129c09a812f179504d60a9866309560abc25381f90626006c09a8757078611744f881c4826b054c0fc8663094e12ac1578313041e211403183b1026a08540a8817d0cd228dc0d583a388ba07162448b92835711645648969038a06ac2b183a08627253c18980670e42049400a431380c60ed403d813483f318fc0a986630626135422a845b14521d940fc893b0c2610cc1d143138cc6129c2558961026228a45a3893b062610d21d1c313083a004c60c83a28cc718fc331436586ca230a5b3c2a11159198e33186430a1e14445b38c0f00212b0e5618c0896cf14442878c0f18362d9a607cc0f062e2df449d4c0f9276302654c87fa97b30cf43e543cf879e0f2c2914bc9867e27164e2807c867f0de419f4bc78f960e825c9cb53172322642bc8892971701141d24b6780262ccc5e34b318186122422e4b238afe247257dc68f0e112abe3088bda95132d9c15c4a598ae615d446d425d84ba06e40f749fb882627ea4f5c6610531054e3378152934715c42ba88d482a7054c31f893a928f09740f7822f0c5d115e150889486cb2254167892a867715cc2c288d682a7054c1b2850b0bb1054e31f866f0676054c1b289470a16184c26a876513d611e423889a308ae303c598857c93d70e14610845508e5054e4a386150c260cec1b2850b09562e440a98aaf02f6261c1c2803d146e304a4a3c365128e0e1c2b249478a16305c3c88a4486770d9428583130676135c3098965128e1d9421a81f9862a04c40fc44358c2610d420e8afa928f12ac60481310b61135e2858a2886cb18fc26b83650bb317643048a510eca1dd415787d7861601d22ecca510c12255c25582af02fa01d21b2c66f0a1e14443eb84d70c12127c1b28c05071218ec00c83c117162f2226bc63f1646116c59184d706ca13543b284d914b2305430986150c0227ac185857d0bb2096c4a38bd900360cf4109856b03aa2e4c60749478cc212bc0a8812f128e0cfc2b1829d1512303a60ec58511a9305652c8c14982f020c60e4c158cd20c1c609c643181d2c8e52c8b910cd21804591857c9723129c6018b909647296432182af1646184c5c88a3b181d251e4a3807a981f2ea42bf8b36972312ac0be87909647129c334830b180601d2157c309055d2966337863f0afa11844a6c61515311186288850f18250d961b286090bca140c2308a51062a01d2281c50f0a2201d221ac94d00290d9621a863f0a060cee18983650676303c5c84503886a143c2888b23180910d63378301086a28a4309896506262964281476d83220ca2281c5b1002a1db221ac63f0cde10d2250c57f0b0221ba21ac66d09420c0428184350a22176460b8c1b182a092c1f48a6d057d128618084a0984319841e18a6300c6085260bc50f0a22305a60fc1d30ad13076334817d14c612bc19e8564853f0c5c14f4c1b8a1e144400a4c198022005401b460d8c1a2a6260bc38918093056601833d18092e0e098831518191f5e00d8013071218543eb45b1802616c430a8b829827198c03a4c118c2a01f41bc856486270c4c1574c0f8c260e0e1c18564981b020434c49d593aa004a507ca0f0cb52a164528a8508c5302e205840f0ac91a6634c82c68497091c12585668b9708042e585a697931de41e0877692cb04cc4b289609403158c317496b877e182c4b549f1881210144f84965979228023c8cc0500b625942b3459d8b3a1e4432e4c09894e12ac0988c05067a00f24a6c38312992e5600a801317ed2d6e0428083172a129a57dcafb16b52e0e2b381d703522e0c03a4c0791ce23dc4928b0b09d530162b587d10ac9300e20484050ac92ce625584af167210141d04c01929e0d5403f4a5394a6197a5ffca131731080e4b0820303fa2e6403e4bfd80ee12aa542ca8511492fa62b788ac97bb2f740988b97170201ea5eec08101062fa241dc0b705051f0e5ee88e887931f0c3fe883b07912fee3dd87f510660f225fcc3e70bb92fde01e803908f1095e12b8bf583a207b25f9c5b5112d2fc6078895a978b193c3268bc50b6a2c225f7c25703d92fb6123824d057d2fae1d483a707ba10ca531c4af14c612aa5f1c30d1071271e0dd8556934314a44d08a4a85cb03a44e342e38abe27920cfc20917c6067c2fe801302620b1417282e292bb10dc4ae4be38bfe081c0cf4bcd8bca004c2d88bcc92c717845f18962950f018c03085dc944b17943788bcd011d1f8e02c895b144a2a1a15ec2bd0b591a660fc820c805f00bc34c834c8bcb1f8c09985e4979b04c45c080810a222f345f4c3c117211f8e30882070fc60f042d6424183de07ac12081e08f5b1eb43c743e187c210ca5ddc25b03762042581c35d00cd1a762f8869c9563256c581449d88721272416c82d15610e4601a839096ab00dc5dd4b0380b22c0a050c65701412aa61b78aa8944f12cc51346738a1619ca3f1c6110fc52d161338b4488ff021423f4aab82ea2aaa02bc23100ad276e13384c109ee) (ReplayFast.packedGroup 6 0x7ce40881a503c10036005800d0cde1162006c00b001a190430e81dd886a188a006c61d1275002e12280fd0cde002c18381790c26003451d8b75145a02e643f82ab10c50036122800b01fa05e430982050596077420e81d70172003444682a70e0e21ca05cc3071476190422d400d886e058c260866f092616cc3c0877b0f0a1cb44db86f70e92263c4f9800d0b0e1c1c436886904f6276c05c887d0e5a10f440c8a930a8607cc33e841b0d9e13ba20ec4a5083911762bc8910883b224415482a710b6107443b4205851611743f1400b85960774337866d0016127c10288b111fa245c463826d0c8224bc12889210a6a288a102c66d03ba0b2c005849f0af2081433681dd0596002c24f84a50c8210dc260857901fa19bc12280a704a222ac48f864b0b0a27b43c088d505460a941a0872d10f221744f98043015e128c3f5861303ae21240c883a514b60de456c44a58af21904488449f8cde127c26085b30f021cb44db8b19169e091407e858517521294251861303ad12963fd84c1014e10dc01389f3068202bc2528bd516a62eba252c66f014e06440218a5b01aa119c1b488490749128e60b8078893f22a41508890801703f4514861301fa0c04122800b0262075e00a81d6859703f433780a70cda091449a82cb060e05e43098771093e226c51d8a2d052e123c022856317d6190446e857b1245127e15482a710ca1074440445d860e04c422e869903b228c2165c66d0cde0b2c3208b0c859722cc150889a83e719f4342869b0d9607cc165825382420ae20eec66f014e23b40ee83071476094a0eec0a7174e029c33781dc88c3244c2b8891088bb04c418a82c0883b25040ea89a915fe1072006c035006200343f641c588b60714490445b8b0e1aba22bc45b124215fc46d42458cde09121e1c8b7055f15fc460424581fa02140408bdb0fa2147c07e82af17b6091404280810fa2115c49488b112760a841e1445781fa0abc5ed8245010a02043e88573115a115c2bc891d12fe0a8c43d445b8af2307222cc8b1127611563208b4c886b0a8449f43c38aee22644bf887e876315cc49a431384da14e2184c8450a2903f6288850f01fa306c184808f002600442b9866f00390c2607e846083af0044009803d00b215aa07ec50b03ae19bc11a80fd0cde0c242f281d709c610dc18983b1098224ec2a28641127e2eac50c89db0d421e0439689b713220e4427543b18cda075c337832c8747244c2b9891686bf190449f432d926a15cc4954313922615cc33789168613029c52081d781fa184456780fd0cde19b430885110a1e3014306824b0ace1fec3ef85a70b5a075c1e084a5007a1904060873912c5076e0b286c081fb19bc28580fd03b608d647c857311f903f633781db014e08d42718309071e0c4c33680fd107e1ffc48b892f16f224d4494893b0aee21fc19687330e8a2a4427585250a460dbc0b281010d1a1cbc3938053083d0cb621b89810efa27bc4f9864f015e0b2413e8af3127d03f607e8573124d03f62b98587122624ac5ab887b13ea1e043c2872d136e1d244f98a910a4a02bc07e80d50312296c42f4313814e24f2184c1db053f0cec0fcc8db0aea24a20edc50b0cde18540ed88fd0b0e159c0e9887283b7076c30a866f03f22b0a0edc3090c2a19bc288850f0b62076c60889b1048e159a0edc615129a15f42b381db0c821fea129c58710e108ae474857111cd089e489857511a5083e4d18b2311ad081632088f683f307e428584e3014e083c49788c7040a190449042058c2a14d42c0887f183e0da42758733040a2d72107c5870af2190430a8a9910f1081618b8a3a83f3029c0eec8ed0af229aa053c66f014d06ae214862e82eb07543b54135826a12ba0a9c57105522172097c04304ad029e3388643014e04bc0ba815308b62abc4ab8b3d0955054e0ba8153014e0d6c1af812f0a1e144400886110c7606ac1af893a83571e440d585e10456089c12981d303b61fea0e2c58110fd06ae12585a682eb054c053835f02ea06ac49d41b396ca2e6a0d5c5d9025d05d609780a702a60d7c1a9893b0c12271428140f781060efc50a40a7814e04bc31f85d91275029e321850f014e1354219850b025e054c07b8489093e18243088c1b178d03de053812f01ee184424f40f78a22143c40082a90db9029e32185110a1e029c5588800814f054c097850b02ea029c31f80f70c76144428786110356005c00c87cb172606cc5c5851f07c21ad20d9c1d10a3d06ae0d987af035612b4022884517b20e920d9c06300c21ddc2f083c1169506ae3d784ad07820ee403e80670366072c5b740f78912117453a83c1108a2f1a066cb53065a2132053c64302a604bc3048503038a18ec288850f0a1618fc0d581dd094a03dc22e80cd014e0a7c5c940cd819a1de40308963168503de22c89c5015a2b3c07b41dd849616b20e2c3c1067d06ae2448b3108ba2f2406483c107721de40338205168608bc54e41758c761444287812f0bca2f3460d8059002200f400e8653025e17942b9808e825f19c4097415183ce0772097c643025e116c0a9812f06be24ec33184a7025e26bc2028b470ac904be31f812e826b101419e8a62825f24ec09a84d50cc6054c09784af108a11540a8801902e9054609a84550cc604bc257884502a613540a8801b02eb2ce41e14151826a))) (q (ReplayFast.packedGroup 6 0xa1c193803d044a00f415e80ab12d206440218115019619040bc80151041089611283a717d60f7412e8066807b02ac4b48043022a03040de8245057a06441438327007a0de400a85d1044a090432081b900ce10b449d432788ee0ddc5c742bd857a06f4021837d0752108403383158372096c40842bd8156010c08a80c10596010c130842903da20441d481a506ea00ea122c0430fce02ac4b481910086045406089d303a20a1c5d98043015625a40c889d304890a1e0da89c90025091623a81d18a32002c28e41bd818e042e0c98a66820f03e41c4844e81f310e421b88f281bf117448b40ab81be02ac02180f90106039c0c886410e6a041c00d8828820f02ac07c819114ce037c0728043050e090207cc0df0156010c07c8a67069e041c4ad837b06ea0af400b80e103c20c9c0f6410781560d3c06f804304aa20440f681b503a20914071837708de2fda07cc0df0156010c06580c1018e041c0de8b5902160e9c1ba837712b603e414ac25517e906f600d81b50c82272400982bd06f62082085cb5906a20b9c033825b0529037e055804302f2037c4ad837d069e0ea406084031352269407c40df80861fac05580df0302064403d8a6706f2031c1d483a707ba04261738bd100cd02ae02183150fd602ac041810b086a0b9a055c043062a05e40de810909061224245895b06fa02ac173845908360a2222cc17912b60df432089d701f2006431e8367074a10a433d40ab862a010c055839e886b037c03d83790fe1042e084831500861fac085828906be256c06f818100f60ca41bc841b83ca15aa1cfc37d073310841d240ab82120c5432081bd00861fac08584830912122c1a8839907ca0f8c01c8151015618f41cf835f12b61594301867a873f1e24164841b0cf62bac1cf441b81aa0984256841a837b04240de83b187620a220dec4830912122c0de843505920bac00580d50cde106e586841b0f0226dc22c85791216245c01488fc88b32414488802911ed10d618a80430fd6042c1af843503ca0ca4332830b861601e221ac76b12b6037c547807a885f24ac20ec5711245106e368864e87630c8c40843158c8224ec085804304c2203440881a5052a0b9c0da81bd076200e41a8893b008610b418a83a4876306f402180e1127610b418a81b5037a0e941f2893b04c218bc0f6824f03c10e2636884b312190a561af81ed06520a540f0435f810a020412a81ed00b60ca21a7c04314ce0ea41d3819307ba0cee173856d00cd0c56021831501c60dec1bb80e70072272c4ad431580860c540f68811034a091451780e103a2256c1ba82bc848b0784042808104890c5613082cb8c8224ea15ec03901f206d40e681ea848b0e3410dc01901f1081602187eb040a0df41bc876f02a205e457842058c82249402187eb0ad615940ea82050ede054460286030af224da102c04300321fc417382890372079403381930222299c1948483030203e20eec181063505e60e989cc82a3037c0c88a5a81fb075439540f3913e284444240a7879e0d3a04ac015163d01d609081fa801719c400540478b6e16e434f401d83ee0ad2006c33d0711002e00580fd001a02543728179003a19bc0a8800b01fa011c04a800d0dca1592023c095003a03f4005800d0dca19bc522831f0642020c122837b080a0e1c03a8a15095e198400b8b1d03c20444023897f03b90076337893b001a002c04a80fd0dca19bc2b2800d003a002a04ac0a70cda003400580fd012a0c4438c8b970436181c204840d094e12bc4bd8471025603a4270849107c624ec320894f17820c442b98ba3107a21ea04ac095001a002c1808a450436181c0a840958cda0034041800b01fa02541808a45172e181c0798456812b0034005840d09ad00761c3893a801b002c12280fd003a003418c80f10531003600683150129054632081dc826b24ac50c8894812b00341654075814e124404a400d840a03f40058245003a01d4522800d0cde185a006c00b001a0a2c217400d801603f40538245003a01d4336866f109229140068135057a19cc4c38471168e039c0bd8c21092212ac00d89d917f215ac1d281510aad0af609a800b0cde0dfc320815f960a057c15088b082bf0a842c288a0826b003407e800b048a007403a866d014e19bc22b837f0ce6261c0bb80e702f6308425583b509c2057c0ae8b930fbe0a2419481e512e503de2bc88c080eb06040be813512f500760088b94801b002c12280fd12ca2e540988b830036298a005c0fd0016003400e860f0de20efc3ba85ad090a005c07b401d814e19b4006800b048a03f415e8075003a0c1c3378235127a0cec1d883a317562dd432084c10ae624fc2658a2d10c50cee21b892b16f6230c04789290b0a161c46b887b0c820d9444a864f09961e0442f872d01ca064422780af14b501d600582bd01fa091403a83158cde188c33782a106bd0af615e82cb8cde24ea15ec00b040b091407e807594a218243eb401d94a2182418c8074801b0c0410280fd172e002c5ee8245001a28943788669002a004c2fd85730039081631c800b01fa19ac122893b001b2944304831500ea0efc4b587750579002e12280fd0016003418386690cde185c20489eb001a002c07e866f060e19a43368b97103a091430b893b040a15cc52c85771802073443f420592520cec60081cd15c9) (q (ReplayFast.packedGroup 6 0x23c0ed852480af00fc00583d710da1fec17d8057011219d415f81bf07ee0f8c26a85570c890fde3fd803f10d2002c1eb886d05f62bdc09580890cea2204258887711060aa44258a7d10e613b4270806707ee097c43e8329031214943a2877d143a2aea02bc3e700ae1172070ca49170e1dca044c03f0ff621a4154884b0112002c25183d710da21fc2b9887b16fa28bc4d58297002203840ec85850af221bc6008878811321a42518a7d10ee21d443984e510d2128c26584d7110219b41eb886d05c202241108aab09b3038414c44d78f021d1c25a85250c9e28640c482c9044221b2265c9b7094b2974014403f90d21fec1548677110219e443f8671110600fc43684a31096065411082c905ba0b7c51789ab052e03842528137099621f4532877b12fa27dc2718bff00f607642b9887a8997284c5b5829700221f4441a44a5858e06a412381df0d321dcc0088aed0705088619484a504420afa252cab5052d128e18382fb110600fc43643098612159224fc88d100a13b4005889c893b1eb44f340c5818a01ea242c40f03a111de27489a0868f102c0c18010840b17f42ff8010828310e43a387450e5a1df437e820512be25c41a3864b0dfe126c419814088df13a4506445d85822e740ab806688b71d2c50d44598bea0bcc32e4435896a260c52a442f88ea0c54238441d82ee14c220dcc0b18090f9646984e911bd0f76492891109d224121eac2ff00210f4643382a511690ec6595839b8af222c41528862871311e4239837f0921075e21f81d680ff09840f4407d95de28ea03dc07b00fe01f4008434f8712171c492834f073315fc46f434f8bf20cc445a89d1069d0e2613083490cf20cc445a85f90c5e15941ff8431069f02ac1528866869317e42e4862f07aa16921a1c195091625a2198c1d501b90c66302860300210c5e60f801084c70884131423d8872287a0ebc4f5137200aa0bac317063205d400840958db21dea047c65b047a197a02cc97d0db21a4a01bc5b70c9500561e7844c8027017c27a8974802300540098011006e01640eb808f0ae615dc04a89850e750c9e26d8a4c864323c42608938840b0814556890c81c7039c07189d500710c56237818318090c2630f856a85c72a5c4d280e715d509f621c84b31596113a0ddc40116b50546005866f12150276415800b108d001e3be898108721bfc325844d043e052c1e8869b0d16015435c87110ebe0b8c00380bb04fa05440dd8708800f001c04e853906990b8e4c08439089a0f4437e8349068617140a880bb013a026c3848595093905464c0844d07a210f40a8867c859713b427288b50016229a15ec8250e650a1e5c688b2849b23d421b88e483872a6c00580f9838603e447042458fb622ca120c7b7127108b6482890d0b6a2422112c6fb08a2081646e83491245070e07c8a3e828305044a841bd8da2243448c84b311dd06ee27c85410b89054616682690b8a150c38441178306074206fcbbb1605032e1bc8355074902ae0218179007a09844c2881100b206440558061045a06ec5e881170302122408880d10b7a037c2b1839b128d02ae021803d04c2261440881cf0156019c0e180cb17c20de41aa80df874a189c2b240cb817e0542055c06300ca10b40e1835d0bae28041d2403d808602ac12281bd02f21fac18a8067007a09844c2881101be01640c881110182032c1bc8be081bf10b41cf860307ca18ba01ec245062a019c02181bd02f20894060815100220e7c1f180ab007a1224245837d0c820c2431e84831816159405684a70bc6184c305813901be08143fb82510bb62e245864225848a0c5403381bd00861fac126864104820de4112424d86ba0d441124241837a010c3f58641044a00f402181bd0912122c3208309067d06f631e803b807a120c1228489091602ac02181bd004202bc320833b14b606240c8803b059609844068241049a02b42178287027226ac5f681f2850f10b400c83c502660a1c2718841074a0e345de840d179e18ba143c2bd0ae220dc3fc88e9122623e449688c3050e10dc3a287430efa25f44ca8331134d0af648888f7123a249458485250e8e1d0c4db897d05c6301a143cb7b0a4a244a112cb330e8100ee0de80af008619041d881b5007608940f641e586a20a1c00a403b815606f40578a5b0322091419d804300760d440f2805b050f0dd41cc41e5807600f424580ab037a02bc52d8191076207941268189048a0cec320848909060a640f9867b049e146c065842d0c5e0cf42d783e7094e1fdc21786d10c961e143a4852508c1093601e8483091602ac4d681f3010a093c12681d10cd109060de80af01560c9452d41bd807a120c244848b037a0da4320893b0cde0904142c8f90ae223da120c22b08c210dc12087331302113c5bd84c10839090660384eb0ae213b449641bd8c8200f414280c1048a09040de8085091602ac021822503da07cc40881a5135a032c33d4285848a09040de80850156190452d822503e60c8414c42458156031c0c98a5a848319040558043032204440408225102207cc14283050ed90896130893a83e7010c0f981ec837b010c0de80c10022190419d825503da1f4449d842d0c5e0f941d241bd80860a1c16580cb80860974033804304c210b440683a506a200ea01ec0ab008604544e981bd12d203040c88245057a) (ReplayFast.packedGroup 6 0x3a44c64055871e268c48e858b10f2247c2db85b910661eec3fa83f70c8e0944080801f098e197c32d869b05de1af451a8a3b0489007e1fb878f0afe1eec08084c704a21e4c3a48b61123e011c34b85b9136e0dac26080a7071e191c4d1891d0fea1e3435486550dea12d41e981ab03c61e6c2d78261034603ec00f805502c60c6431784130a520e5c0b3816506d211942b48635038e0754149824480ab16e434586d300aa1c7c34d836b0d7a063c2948415072a0f2423186310d1e07d41d741a38082275c595410184a20fdc0d1878f0f1a1e4c4db877d0e9215fc3278b610832148c29283950f76087c0a384690d16040439f41a38c8e06ac12883f70f3616bc32d85e30346148c20981c984c218ba0d1c3f704a2196c237865f011e191c0d5838f0e8e1d143a4872d136e1df42bf864f1346247c3fa87bb1066164c2c881a305a629cc2f488c107f2190c2ed41a38b6e087c32381ab03c60f24023869b14be0b6417b845d0dc61a3c13f82790392068a237c5ef0afe247a1fbc46f12210f261fb891f0b860f221fbc5b90b6a2fea128c45f09da128a0d5c25107ee111c0cc82a3048a267c517831903560a645be829700220e0e0ec83831759128e2378b0a8357111c0cc82a3048a267c577825107ee28bc18c85af063e06ac0cc858b085d11be2da891488bb13f456a445591f616d447b443d91d616d4473442f91b216d446a440195de29f21fbc3f707da0aac0cc43f997e6224a1fbc881055621921f6c8610b6a21720bdc3ed02f6005a1f6cb7102f604da1bac72b052d0abe1ba88b707da221c32082ae87db0dd445b85750b16230c43682a115ea227a1f4c2610c5e19e41fe437586ea0a2c15082a51742221c01e885081eb060407a414b82960a044a843c5869a1c3420f43b5815e015a1bac375117218fc4608643110e227c2b888c315ea0a9c436438d82d214921bac0f7113e0dd41c68af511860ed4320857111810ed61548886871b0e3442884490c8e09dc3228a2f15ea230c5d5857504c222dc408812f008615442aa8ab1085228cc1d2438d910e1904460857115ea230a1bac86d054e221c32085811181001e4c080070df503de07b88c90cea231a07bc8c90c7203da1b9c8ab0af222c2099ca110f0e2e92093c12d181901ee093807a825b04b403d40ef81de01ea05fc0bf00f5030e061807a8183030403d40d1826601ea04bc09700f5006600c80d08277006409d4137803204da00bc017026d03d600b80f486c306dc0f4432d8b9a171c1964357831e1b5c388401b80360e32191c0af12b90b86190891a853b183414e4129825201ea165c4371329041e2458483122e041c47e42c3832a122c298429d8022182c03c414f89d627e42928523092a063c1f686cf0e260dca083c14f091223b4290845f01f60b0c005890b020e13943998a9101aa0a744d688b08587148433d429d85460a8443f803d1131053e0a788db0b1621fa0a7c1f9053a2bd44584147828e053c292429d88aa115a12fc4b508dd07fe27684c1004e1ca44c0872d12fa1d143c0865f011e106432786e70e01041e476890b126a245c25a883f0ffe1f144c08007020d077e1c2842e83b70ba419441bf92262a7c48d41bb863215a2075c8a905962292070c3850ac9025604a849a815b183c308801081132d0447840738106020430d4057815a01ea01cc0eb007100fe01f808900ae21b433783d680af015c43a803f10ee21a4154884b0ff60bec53e887309ca10fc0398629110212d40708733094903863be86fd0c9e126c164811b058501ce3fd82fb10d20aa4425808909b201cc5be8a2f052e004418c81d907061dca039c7fb10d20aa442582fb09b229f4439805710ea21ec0dd8073041206a407040738ff60bec02b8089007e21a4154884b00e61dca0ddc247040e038614e881d10fa035444185ed002501ce43d887514fa21cc0ef829d103a035407288830a2e15d4008886f08520dd400985e30bda10441de887c80af00fc43482a910961fec00583d710da0bec26c803f00161fec43483d710da0bec044805700e62bdc15f812b026206fc17080e106462df40ed825f03fe004418c8773037618ba191c87b133e15d42ab886f06aa0a5c52b807a85c30bec5ce899b0bae21e40ed82bb8ae221ea0edcb7d052e0764106407380ae00fc43b800b11061fec43483d710da0bec154884b14fa21cc276808905420b2416f8a6d05c222040ed8073057619343bd878512fa1d244f285290bc6104c16e83db0bae129c051899f03a2102c2b242dd864618ba15dc2bb077221f42da8aba857716bc00584a7095a028c28e8401081e0aec1f485a906c2066643e85b510f101ce43482a9054200fc43b800b11061fec1eb886d05f6212c53e887305920b8444081db14da0f1416e805709da1e8440787d900e61e3c3c689b70efa193453985af07ee1a6c34586d3031e058c0b284650d1e06643b983b517320d5c5dc851c87ef0b2432685af05aa21f41dc8b8480e713b44f289a7011e05a417c87050d861b54039818f07f228844db8ab883b721cc276880f0fb221c455f84c10c9e1e043bd81db0f09015e01f88770016220c3fd886907ae21b417d82a9109629f443984ed01120a8440787d9096219d44408057059229b432784d50f021dec3c28871157e076e39689b712fa26543a4843d1522))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc13082cf04ee028c1dc81b3104e07f42f185a70c5e012421882a91022202a0d9c081055a10540d984ab00c2046c10a8a3902ea205a0fec08b011a1da20fac1ab0c7e208a0d5c77d143212e441584c1105e0aa440581ab086e209c3b382a1102d06ae0d58267059e12e43be8a110b5e1bbc4c0870903ea02cc14181ad0a9620cc545855683eb099c384877d142201ac034804b0df207d436586e902420e2c5a241f584ce1c2440787cf0f2e0a8440b81f50d0a14fc0e441f58a7a072657a8836833b152c0ce41ab8972028404e40d381a600645d68298834718e433d4199882e139c291419784e61a920c6c1d503d1062e5be8b77053105d62e88299082a2bbc1e4847882b326f450d414788560d741d5414193f20d0429183d909d5041615f830f061a0042080c1751475030e15e84ea816b26ac03b8af680e7281c540840b0801007624388fd01d2007454085d10a0a0042023c0bd000a277201dca97090609fa00fc4bd0d3d007628387c6800f007c4d18007003e15c44cf8647003a00ea017c0c302290076003899f003a115400f879b00aa054c0178aef176220e45f8402f87da007c2b8891f0b7220cc3cd8007133e09842bb801d08aa12943238241071e0bdc1fb89c1080a18742d78083010a0fac214862f081e1024418843d161201cc023818d016a040439686c50df61c6c229822d152600bc1ee80d50209040600f879b0c8e1e043c78bc50f460b2417786b0808f0bdc00f8571161210f448f85b910661fd4252864704820e3c1fb89c1080a011c34d870f0282040c0c586a7028e1e043c78100828f1cb438d845315260d320a0c38f080a1e6c30e89c1003e15c448f85b910661a0c391841f0d360bdc58484a5000e2f7c3fa864704820fdc293852b09e61d143a186a70efa25f4080cbc508b22542039c189148605640cb84a9027a08b43418acd08ed01562418043025e27fc0c88a7f0fce004200ec2f70c8e1294120825107ee0e3c00f8007138210143cd861d133e15c4130891f106616e452587930e9200ec00e82c90c92051c4cb85250d0606243918329083e0fac577401d8c8e001c17b899f003e15c4252824107ee094448f8a4b00761e343be879b04c2117c2d7864f096212d4116801d0c5e01cc24280550c3610242534055825e2ff42e8401d9382007c2b8891f0b72101441982f707ee1294323824104a2292c3c6877d0c9e131c341869b096a08b4003899f0f1e00ec3c987490df226dc3fa879b082610a421685290312189c20c8aef0d620354536846508d2120431a868f06de2adc00e403b965600ec59b401f872e001e323879b003e020c1218245000e06ac152842f01560fb2003c6470f36001c3008241003e090c122857f166e01540d582a508aa068c10f85630369001e3cd84a30f36191c0fa8647000e08b4290801f0106191c12182450f3616bc0d582a504c20fb431780ab07fa10c41ef80a2800f007c0418647048609143cd861d0b5e12d40d582a5054209841f683f90c5e02ac209842f13c215fc3a287f50f7620cc32180070879007e121879b0b5e191c18c867907ee007c11684b50cde09040cc8481028200440e4845503fa04041fc842f05b610a4404862f08360c7c40a41c9828200442c4879a82831e6c18c85af0cf20fdc323866f0482066400f822d09d212d4121824504b218bc20989e103560a9415081d307da0fe44068643085e050421e41998c8e090c122879b0cf20fdc00f822d063213a43cf87930e920fdc3cd85af0c8e06ac130862f0826278200fc79b0cf2090c00581c90902007c22a8203085e06643cd83190aca0e1c182c6ed0021080e121879b0cf2002c0e48481003e115418c89a4803f191c12083f7048a270c0fe801f07f210bc0d582a5007a0fb20e4c00b0b5e1e6c33c83190c8e090c12281c905fa00441f5858908aa080c217842915c1072612181c907f207f632382a10489072600585af0f3619e418c86470486091416d8955057e04ac265845503fa02141f58203085e202421481c91029080e323824104a20fdc080801f098e0c120fec01103a209640fe82030c5e0f7c03344cb86320384068858913a90c162028a6f06091296337879a894719e41fb4481918a16d446042438c8e090c4d481aa880b17042db891e8793102c20284a6860b023c1e441998b160662121c79b06320c14121446f8c062742121c42f0c8e06ac2d7879b03aa202451d898d0302004418c824304ae307c1ce862e860b191c1c781ab03aa11bc1828afc88df191c0d5879b0082261202ac79b0cf2015220dc79b04c216bc31744198ba21e6c130800b0b5e18bc33c8419082a11e41ff8bb088331e6c20c842f08522ec220cc45507ee191c120801f13ca15fc58944158a1a142400843dd8016186c206850908f10e5e48e85b5124d0dae25c800685ef19e43cd41b5836a01fa16cc47504ff11c4073841a843f1e6c1f680e3070a20cc3dd87f50c3a191c0538245166e03040c8805702262d24096847d090208b40de866f118210f4003824107ba2d42071c385070e038a0d1c3ed0f36068c073831901c215a40e786668347191c3cd81a303eb19bc12041a38f3619e44d9879b04c2068c527865a83470fb44e78b0907ee10f441987bb0fea1e6c30e86470b5e1e343c980070e9208b429189870826059e18c862e814f) (ReplayFast.packedGroup 6 0x1b0c2af8ab8812f138c27686da80eb022c0468a090c9d01c6023880f04c201c440582a5102e01d441b81d500fa275c404804080eb15c40114071808e203c01e881f0afe008a037c06f102e0a841528813101619e4023880f007a207c2c2883e80df19e441f8051808e203c2b981c8809319d44214047808e0a9c4094047809a01b4027806b009601a4320858117f5008e3208832803f17e42d3401d925a15c4492400587de1492001c1f500022acc028801f03c607d400080470046012437c877d059e099c48d89791422193c10e83d30d1606ac3668709003a000c002819b151101460fa819d000219e449b401f83ea067400089370efa0b4c33c891a803b1df4167864f008e1be45d289b50336125c0014001812e011c0d6877d059e09dc327801d0002131c050803f04c207c433c8811031a089a000c77d14220b3c32783d3008e087401180490df2099c345869f0d461b3436f86eb013601440f181ab0e12000400f8003000a066c15a82b905ea0482001c0470efa284410e82cf0c9e0f4c02480230d461bac34f86df0d161b3437c826703621a040fd80a5024201c40b6811c8003000403780030fe606c44bc868100e9026e33c801d8efa2844167864f07a6025c0238023033a012413382770ffe0a9c00f890b013a245c00e8449044606ac3848b4f0ece2c5a00ec19d122e1ffc15681f504ee2dcc3be8a11059e193c1e98047043a008c02486f904ce23b42668143169e2d1400e819b0136087401186f90efa1a042a581fb0e121bac22184410d1102760ce82a70ffe007c4858647055a07d413b8b730efa2844167864f07a612c4023821d012e008c02482670a4229cc5bc869f0d361b7c04d81af013a2d3c0748174813718fc4904097833a2efc3be82cf0cf201440f18097013625e43f9801e81370aa442c40978cf21df4167864f012e026c31f8a3c81371304154885a812f2d4c3be8679142216bc167864f0962001c5c3805104c20f4c023821d004606b4024826703d2073404b82a90faa216c42e8a73035e152c34f86850e12110442b80ef02e9007e023877d14220874167864f07a6008c02481fd003d011e3778267059e0a0c010819d00921be43be8a110c9e0f4c0a680470a8a027c059868b0ec61b3435c82a90e12165c15a82b902da026c051812081671bbc13382cf05061df4327814d0df2284410c82b901362af40b680bd09720484364883b098216e404f80b303ea012413b82a7007e07c40d98679098211241778647123624543f98331156e2d5c53e8aa916bd07c615081f8817b1bbc13382cf05061be43be8a1104320ae404d8abd02da011c327814d0166191c15480bd0d661b1c090849303e107e633c88a883e318fc33c81bc836719e442d41078072004204fc6ef04ce0b3c141877d0c9e053450880490df2112c04f810704322af415c816d092e048436586b70365041e04f844b029a0f4c010868b0d7206ca023c6ef04ce0b3c141877d0c9e053401080470896027c08381b3855202f2083c77d059e193c50883d303ea012437c82670d661ae4363868b07f6086455e892505720bd424b8120808f0aa413387090efa2844003858f0dde0b3c141864f029a0f4c0598021033a07d402486f904ee011c3fa89250ec60a9c59b8219157a00fc19882b9123a026c29f853d0d0e1a2436686b90dd608b4051c6ff0179011e3be82cf0c9e053450883d30042012437c826707f60b3434586a30d9a1ae4375804703f612e405140b38dde099c16782830042067402486f90efa1ffc508864f05520f4c0a68107000e24840d9858f0d161a8c34d86b90dd6011c22580b303e1041e0ce82cf0dde0aa443182a11162099c141877d03ea191c32782ad04ee2dcc057863f16f206540838af503f1041e0838a66833b012437c86ef0efa0b3c1338a110c9e29942c183d3043e112411c84bd033a0a0c010868b0d461ae43758202833b08e437c877d059e29942c1864f14220f4c02484bd00461a8c3758215092e1b841338709054e067210fc21f04731df450885bb0b060b3c532864f0df208e4153824102862d1410a819b0de61ba2120c0230efa28442dd82cf0c9e0f4c2c18a6500921be4133868b0d4606ac36686e10dd61c240d88215014a066c5b440a38efa088c167864f14221be4133844b01661c24090816d014508e63be82cf03ea193c50883d30b06299402486f90dde099c13b8283054e0aa4010814d007e1a2c351869f0d9a1ae43758047089602cc38480a305de08b44038b2714761eac496422d85e60bd41c5825281472e944da80a30715087e3be82cf0c9e28441e9858314ca012437c86ef04ce1bfc25e87b10fd21a2c351869f0d721bac15381fd0506080e154804683fb1df4167864f097a28441e980490df2099c0fe8202823b04745d24215859e099c15b8b4504720472101c1ab0e1107d633881f483fb125c222819b168907d63be800b0c8e0b3c32781bd03ea18fc29641f5801619bc3be82cf142216ec48b8979121507c627c870883670fec2df892083570874574819c814701c4090409d836206742dd87ff15f623f2024c04f009601ac036804d00d207d45fd877d04ce06ac4118a110b7620fc167864f0962001c2d782a7101e1be433c882f096a20ac04e87a70092004410282490b4e07c412382b5052e0bc440b40498f4e)) (q (ReplayFast.packedGroup 6 0xff431740518c7a0142085c17102e62a42082c10501f3078c163405180f62432023c2070402014400883b308fe011a053c2fd07a901ee053887500f61604482407b8c8201ea053c07b014e190448240a780f615fc2b888d1120e029c57a88a6814f0a9401e88588123290c358407b911e0a9c15082a910ea216405388a700f600be244810b005e0644048407b914e234407c807b120d03e62ba88d080f7161403d890a819f121c0ca804302160c9c0f48066814f0aa442c82a1114e0a9c43a80cf014e241c2b985751216015446840cf8542229c153887511e6054448180f9120e1f3445e80030f1a1c1c4d480cf121d054615088a7054e21d433c890b0ae62bd44834033806627ca07cc0f911c6191c0de890311e605444db82410ae6157448584630cde1fda0a8c7810f1e193c140827913e61ca435285730ab605444f2890e84831cb4356827b13e508fe0f182be847329b45dd8047058908b605f81108453199454c830a84430c642b3421f8496083210ec1b715a108662fc862e842b060c20e40c98b5e175c3258a5501e603240c984b11582229a0a1c8ad0c8206aa069c7470f021e3c51085230c96193c06983cd0285082645982a510c9080e0ca82db05f619e411041ff8c5a0ca20fec73d0dfa1cb43a2827c806f131401b400d980600320fdc1590055006600c866683f313ac4c88391144d05b6274897d0db2197c04784f1093605b40cd406b8f1e01ac3c9412d825a0b020fac3f1013a0b5a0f1c15502f5042e064810a81cb0df421483a8805f010c0178295002102460728968805f010c0f1806701220d4c0f481cd175a00ba0f4c1eb045207b20f1c35b08420eaa035c72d136e01aa0eacad30909072637e87328367269433f896f0c060c520d8c4e309521fda0d7c16d093506b62c48319159e00420b0c0c902c106ae2b88b2a833f225c15088ae833b001c325406b8e920502007c00f00d50006007800106d5052e000814a8337003c0008702831b00040ff4009801e00220bac00f0f79053600780010d79050e00089508247003c00083f48243003c21d411d801e000455b40fd8002003c52f40f5801e1cba069c00f105902f6007859e8167003c34240a3801e19f2050c00f0002252a04fc00f00021aaa04ec001001e1a9a04dc0010d3d025e000869a811b003c4cc408b8002003c34e407d89422a0c43c4075853603d414b406d847e098a018c0310546160432088aa806b14142838010806300f4018863d110100c6045803d0c8221e4018886b0c86025c03687330f1a15e443f803500ea21d201ac03d10e221e42bc887f00fa00d203ac03d007621cc03a81a509ba220c02f828f005501d601e864310e20a24057866f0df6220c03a8728806b00f443c857910fe025c0058883006a192c3bd82e300eb003c43887a110e62afc22e806b09da01d201ac8790af221fc43880070a9a151c01a819f157e21b4136863680db025c01e887910e221ac07d877d011a01b42bc864b10fe001c2a4819f157e0c4c436406d90f221c4260806d10ed025e01e82bb10f10236000800f10e21e8443a857906d5022e01e864110f20aec01e86430c8218f4440808b0016220c43c803d10e215e4184887f06d20dfc33c887310ee13b4260852f0a9a030a045c001001e00f443c88710f4203ec43a857910fe0dac33c873310ee267c18482e306d21f04439406d8cf215e443f4031807a21ac32182db10da09b4320803d05d6220417382c9006201b443e407d898201d633c887680db21e42bc899f10fe17e421685c905b900d643c8579133e152443f403190f21a0429a87810af2267c356887f05c62afa007c00f006a1fd2007c00f0af21ffa007c0310faa01b43ec800f0ff200d43fa857f054a1f943f081d5101201f201ac0310faa0aa401a403180da1f6400787f900621ffc2bc87f515ea01d2018c06d0fb200c43f2857f0fea003c3fc807b00eb01d43f0407b83aa26a407e8afd063101d615080348063003c3fc806d0fb2010c01e82610fba275c018406d8b0201b43fa4071945e01be18c8adc80db0a9c01a400f801e15c43fa400f801e00d632087dc801f003c3f685730aea15dc3ff87e50fb20aa43ea805500630a843f0400f801e201c2b9866f0ffd003e00787ef087e00c401a84f508d61ccc4c0877d0ae615c43ff87f50c8218fc3ee87e900da19d4401406d89721bec019c2810c9d003e03687f30016201c01a803109da11a42b887f500661cdc3a9896d0ffa26dc3c78a050ffe003c2ba85770fca1f6431f86410fba0aa415087d50fc2010c130804915de13ec09781a500220644072876d14b6056c069406d8ae619e43ff406b80021cc454880d912fa0b2c32f808f05222a8a034c49f112101461048201025a048c1db8066809f064456c8968809b254c075865a809703ac542403b86fe00ea024c2611019011e03d80668047065424583430086299c5dd80e5028e019c0ad815d06be004421387e705850006000883f0046204c1508051102d008e000883f0af2008a000c04900e2204c15088170552202c037882f0cde211c00084ed012e209c41187950982206c1678074800301bc4178071102619bc423808b011a14a415088170552202c023880f00da01ac034804f009601343a387450e8626dc000897d1036197c32d87cd0f2a0be41f988270e0a) (q (ReplayFast.packedGroup 6 0x5cc2c485651532038c008811308da061a0b9c01b1752059c290888505522c640758529072a2ae20b3c0cf116207c44424111819e2b1a06fc66f1169033e00d826281872cdc00d804f8afe2ea2019c0d9048500663bf80188037013c01980cd0036068c02780bf84722d3a027c0cd00361fec021888504c201240f781a5009e02fc2eb85530326030c0ff8be50c5614dc05540c3819a006c3fd804f0c7e221405f85d30b5e078c3c089b70bae064c5d3815b14ce296c24180d516362c640758464817f18fc5dd80bb0092010c13081ef034a22a43178675082610a421688b3050e02ac0338be503260ca40ad82df14ce227c24180eb0d41013e3fd80cd0176010c1308b37009e133a05dc04904c2093c0f986030155013e0218947085202ac2b888ac806b0984042842902ce07ca019c66f019a00cc0c98191169e1fec0218579166e2eec06f80670ae622b40bc80ba806719b40de801b00662d3c01a863f047100d645481bd116612d40578b4f110a1fec5d38a2b0872113c39687810ae6286432788ad113e0b2411482c08067006c45488850ff6299c52d8489090603545d38b1901d612cc01480c30e6622cc4c0877d0065006e01a84270ff6010c24589d30036013c073801104aa07b2027c01b0cf21fec2458043032a04644e9804f0ad62fa410b81eb036e2d62027c7fb0086122c0ca89770cf22d3c0f583730ae606dc4568379009d006e3fd8679006a109c021848b13a6065405f801101ce0444067801b03c104463fd80430916274c01a8427032a19e405f80110222073c1d3804f06aa0dca088c679169e15cc45640bf8086044201ac0cd0cf21fec021848b13a6065405f8035022302040e981cb12ee22b4333856f06ee085a01ac0430916274c0ca8111030600d44bb41118916010c0ca811902220b0c0ae80cf03c22fa431f877e819f122c0ca80430076073c1bc804f12ed02fe2458043032a04644e980bf115a00ec0bc81e907520eac4bb8677068e0854067815d07c60a8c0b940bf8916010c0ca811903da096c2b78147075207ac1d58067036e0ce405f41118916010c1d440c3818619d408840c381860d040668ba70ff619d45a785851752010c1d2836909d625744db80af0e8e14942b9818906e622b452d837d02f2087406582b8818703345d387fb13f2030c394898106d21cc43a28a910a46035420983951752010c1d28675019a1fec0218b4f06e615cc0b2821d115904465a7811104c716145d44111974e2d3c2b98579166e04445b38894847315e459b41118a42211420987fb019a010c10e823902ca044211cc45f0a42035457c8263054203ac11c426388be2be406a849f04732a444db8747144e148c258805082cb010c1aa813701bd0446021821d02f214844228413177610dc19f813700ce0f7c2108011047206444c081110e8a28ac513805080f3010c0bc843701f60d043208545071e125454884eb01aa0da41d2841302ca1d1c39682390106100c03c42398a422114008843303220f7c08880af1456113c259805082cb0f3c2918529069a130c0b28356845b09dc153803e843f24fc0e4c2a910be0aa42b98862816702cc392419796fa2fc414c4175832e05d20ccc125030d05ce131827d00cd051619e8144829f0c2460280f1176105364be86a50b22196a09bc1930459049e0688056802f04dc00b80c0823f053432e40db82620b0206cc28304a6004205ec243167e0142051c671112219bc44c858511120adc0de8573019a1fec44a8b910086087401d863f111a01a444584b301b2028c14e860903222b642b28a5b06d20c8a051c671056e19bc44888990b0a22242b98895172203343fd804301b2195c01d863f0386222c034888d02f208a410e8bbb110a0a940de8897043e028c05e888681b30d540658845067d02f60218239024e0d7405dc39f0021028e25980db0a82150c051811f01b2126c0e48028814712cc3d280a3017a1acc38a814f13021bf44f984b70175053e39987450f82066419b40db84da12cc38486a502e61ab439987450e52036c39e84b7029d0ade15b851285732b6400842b78c3a161c49f8af510d1088621c84f70dfd016e02d822083b307641ba41f989ca07e2112c4390449011e4f480468547124c26f413b892604ea00bc493002d04de24981368273124c09c4051895a014214dc4ab00a10a565a4805081a30344028412982520142148c3bb00a104960928050825704ac028413182620142141c50d00a109fe280805084fb134c028426389a2014212cc3bf00a1094e284805084a30f04028424b877201420fcc4b303f1052e3238bc4804b0f2c1e240218042052a004c02500110926181883883172bbc0c542478966257a122c66f069d085e1aa82168487129c028423f89520142100c4af00a1078e4598b8d0c9506ae33381e2828706ac0a182a510bd05ee1818298820b1eec2b887be81f3226c25a889080c315fc450400d801a1592005c00b062205ec082806101f22072082c00b02f60c440428105048e20720bdc3110531018634c823f0d320834030817a808f169c02385a483c702fc02b41bd801601420d4cae30f1905ce21f84ff08c903e60d480f914ad05c61bd801080f709ac059405180f6241c028888f02e20a9c57a887482e3229c02882a1111d01ee03d890d0cea15cc48541518b4a) (ReplayFast.packedGroup 6 0x6431f801b054203343fd8b37172215fc2b88ba9112a010c24480e5015500ce0988205008d006600d82a1003200cc44d803580360a8431c8b908067006c15080331122006406681950ff6006c1508b4f0b0a2ea4245893f00ba2e42019c7fb00360a8400c8b4f174e033429084c10af2193c59b87810e5a26dc2c28ba9127e00ec446806900f2009a00ccba70ff6006c15080a3113a004c06680fb04c2006433c88910cea226c260864f0ef61e144be8749152a012c443803506521db40c4852b082618bc05d8319006500d63fd801b0542028c44e82610026033417780a705fe156401a85e3175218bc2ba83ff0aca2252025c64f0ef625f453787850e921bdc178826d0d2a28e415a85e3047618bc04e84130d9e14ac09f818e8033006c15080190cea226a00ccba700360a8433c88910ff6028c44e826100260334260864f0ef61e144be8749009e01a40258ba905c607cc04283250031012e3fd801b0542028c44e8647002603341c7857f0aea2cdc44a8325063a1624025404f8cb627ec291404b89c613a405240138ff603340258013166e09840278043099e08bc0f7404b817e004e3fd801b0542028c44e801300b6171c5538b4f019a12ec025808104c6010c2458179043a0f8400880cb15b204da040c7fb019a064c0af805d8086299c4b4821d16b20de410b405b80261fec00d82a101462274066804b0b5e2a9408782610ba6175c44d81930c7e2e9c02e805b065219e406f82c902b6221c08982f114a601a407182d880b7064c02d818102fa061408980af02ba116c14d405d8ff6006c02580cd0542028c0098aa5113a043c2e9889b0c7e175c0c9813d015617540cf85f10bde0a9402e801102c603d404c8ba70ff6006c1508261019a0ca433c82c911221234260808109c6282a02ec7fb00360a840518013113a043c2f18a988027004c31f8ba68027006c15087fb01462274066804b0b5e112402e85c70b9e12ec2e68b4f0326226c2c28ba900860064446808b05de0a3c1788013110e29b41af80db0021022e4468043014622744df81fb09621304448848b068625dc57c81830535017600d82a10f4a028c44e80cd0b5e067c06480c301162d3c3198635051a09bc138805d0b3a1e3c4db85730b0a22545d483330076119c44640c981d603245d440eb80360a84051889d019a0bbc1788887019e037e2eb819305be07fa067c585169d032600d82a10ff6028c44e82f1110e033402580cf169e032458c803b0ae62252067c04304c2175c05581f303260b7c1af40c98ff603345dd804300360a84051889d051e067c5a7849d1122122c0a386770bb9022e3fd801b0542028c0cf889d019a012c0618b4f00ba1e3c39686f5136e16145d48043011618c429d889502f2087400886190322032406a8ad905260de40e38568819300ec44684490686296c4488069015e01e4228408b969e006c1508585175203343568437163200ec49f40198906010c04580a10232004400c815b06bd030e051889d0b5e174c44d89bf09822b7a050c0e70117120c4b4408183221db4073823117ae061a025c04b00360a84051404b8102012c29081a2810318fc3fd801b05422244066819500962d3c040819f0976098c02184270916299c3f38a6881032e9c00d82a1112219dc44d80cd164e012c5a7858f150e0204045806717f2108c1618262811703343fd8bbb04c50206271827f09722982025c5af0ba6175c2ea866f0096006c1508ade80971fec130808500360334150889b009616240f9803380662ea2025c193164e0214041801b111a012c3c6877d0c9619344ac84b105922e9c0b0832906362b8c095404b934e270c177888714da0ca2019c5751129006e06788b101be1fec06180cf1162098400d87a9110a044445981670a42028406485e30c5e104c1fe8125115a03ac18284310102058c1a483df0c7e067c2b2808b06d21e043c289b70e92012c4f08032824b059c290801b01421fec06788b104c203242f1862f07fa17b42d2819e81d702843fd80cf1162098406485e301e50326050801b1752059c08888b30ff6030c06788b104c2221406680eb01920bbc32e878d000615d444f88ad014e0bfc18c80f38c5e0ffc2b240eb819a06440c4801b1752033c45887fb01d60c145b140eb8142059c29087fb019e22c413080f3115a180c2c4862f163203ac209875c81e7006c2ba8ba88193148445982610652032407580f30b122d8a064c2c90a42032450740f38a42138c07584e9014a2d8a064c63f17190296376801101ce061c23984790262049423e838505da019c1b189c68143059c08888b30ff6030c06788b100362ea406685af0bae064c052877b12fa15d445680c916321624376801101ce028432e825f05de03640cc40a1819e22c406181111166006c5d48167019a15d445687fb01922c642c485c7033e175c0c9813d0b5e09840aa832905de029c05040c9819a030c06788b10222059c052877b12fa175c0c987fb04c227944d3815513bd02962d78521116603240f140a18be217bc4428265113e03cc167816b02662c043bd8a530b3605bc35280a1014a1aea0aac7fb019a033c45880c30222059c2eb85e30b8e067c2f688ad0be217bc0c9813d0b5e22cc44282a905920c740ad815505be193444f87810ef61e144db897d0e9217ac07a809f0d7e)))) (q (q (ReplayFast.packedGroup 6 0xe3c31f82610c3a00ec17d85db01be017400087450f1a024c0df80aa80bb0afc34c8a6d02620794068403b805e151415480530c3a00ec3df891311f223a458788c3033204ac046808f02d100ee154861d00761d3c3c6805d0f7223d445f8915049a239455482cf0a761e8c5db877b04460b540b680fc80bb13c402e84590bd6027c38b807909da278c5bf816880f323ec470853b12da292c19a89da80bb22ec4f188c4807702dc00188bf16da231458a812b14f100ae1168049039a09844088043177618fc30e85c70056057c496891b11e2078c48081c300ba00ec00080a10e661d1454884eb014a03541b4841302ca0e9202ec90102be07340d388cb00f2000c4ed80a10e661574275402b8b8e08b41308811008601245dd863f0a8a00ac0c381a302b605840b1816f03c203ac156803b096601743c7808d0c660902075c16f030e073413081a701ee01e413384b3011a2674027855b148e1d12015c5c70b1e0e3c116863f0a8a0984153861d00561efc48988f911d22c3c09584c1011a16344f2804f011e1d543a18761059617da015c22d0516187407582ad0bb600ec25c80010e661e3402e81a1015600ac47a85f50216066a000c9810192000201dc2fb0b8e00ec077ca2f040903ae2e3822d00920734130881100862eec0d382af04ce000c3a2878d00f202ac049802b0ab6157c47a88e50cb227f2049c0a1096a013a03cc0790126019c1288bad026d03a6096822703d6000c39987450f1a17ac05888f911ae2c3c49389e5011e17bc04f86bf15720e544cb81250a5102c62ba88cf13c62362017c22d0552004c099820f005e054a029c67900a50156039847b08e2092406c405380260a2c0f8854500aa03a402987a5113a05cc4488895109a03e427480d30aea1cb431f810f03fa10e437d8499089a040c05883c7065e0024292834d0a7e1d0c3858175027d014e074805503e21874154886710b605c442f879d09d212d431f810f000215d43a2878d0a4a023c02940e9802607c402a80cf04c203ac31f80e90082124412b80d908e211cc0788b2481d3004c067826101d601cc07480f101de07b41488249002103ae0e6836081d305ec06c847880e70ddc1bd8aef0f150156009879500e6225456b8055160d01ce009879501d205ec03980fb03e208b402a8129044e03ac096c1630aea0572075c61d096a06ac49688c3036e23a409a816b09d2283c133843904421dec075814d025906ae25a8bd300061e342ba88df08b20f940b4c0030f1a1d14310805382d2014a094c2e504c203a406c847914fa2bbc206838107fe18bc2eb8129035507ce42e857110bd07c60f888930ae222520f8c13300e60aa40a9c15310bd01ce039801282f705ec00941ef896a23920f6c37714ed02de05b888a82b3056432d40019302000437d41eb97a6230a0d7c1d317dd05b626485b70ca104b62cc843480bb13c4145805d087213a40b6865f011e1d0c1c6819a80670a2c1568033009e04fc3a140b782de000c45c405d8b8e00ce17d803300760b1c2f185a3025a196a01dc0331702169c2d2803b00ba081c12c82df016d024617d87950121063e0b181a3149605e2091c18f0fa503ae36c81af02450206075808081f303ac07c41e981d608220f1c0eb05c107860758b34839703ac19041b781d60d9209ac0eb0269069607589d8834703ac588419f81d62c820ccc0eb16ad065e0758446832b03ac11b418f81d60d620c3c0eb0f9105e6075893082e703ac44d417181d621920b7c0eb11dd059e075893482c703ac495416181d624620afc0eb1271057607588dc82b703ac47f415581d613820a4c0eb0bbd051e0758922827f12d40b6412d89c6080203dc36d00f5006e2d7801b000d011e2d78047000d02de0968010800302dc000413d81d619ea09ccaf5045902460488af68257130413d82790d221c6a00dc5f9003500ce095899b006504ce32280eb8cea03aa088c8fb115e13b400740f58222225a075c66d0c7203aa029ca950a4614940fa805301e904960a480f482332bbc0cb40eb8c7a046444c822d024a03aa08cc63d01d619dc2bc811911820f5c092caf512750466075893b0f9a071201ac0e9023200d42e881708233120c4a2411185522182087c8550552222a080c03108ad03ce21c84b300b1003e21b897d14de003a075c63d0025036e45f88c11172091c45b40d796da035a067cba3007d03362c2857311ae008c10f40cb911610dc44640bb8176115a00ac4bf002903264c887b480f709a403d40c3922215fc46940bf8732249205dc1c5020224ea055c99d0cb613a447a40a58a46028627284e9120100ae4c4802b11e901d60e68074813b04e402b409980c222aa045c6350566126a040c4b91292089203cc24b0b5501a625c823c80bb09442d2405b85fe1db2025c2610cf2011e546834914e2086201ac1910141006e2a789e90b4a0964128824b014e0044536812c80330c642b2401380262d3c3fd801b0542028c01a8047019a00645d48579166e19ec0ca848b00b900660678013808e006c06682a10ff6006416482610026012c18280990ed9012e30180f2806b006c15080350cea226201ac61d0069011e00d82a1127e006c150889500320b2400980cd0ff609842ba857117522cdc02180bb177607cc1af862f032610b4033403b8b4a172c12580668033) (q (ReplayFast.packedGroup 6 0x11c0d78013092200742c48011008a077c076404589220e2423a80d9070a2b9c040817f076900fe30184250c5d00e6011802500060f440d98001003a15241bf81e9004e2cac017826100720354237803f030203b40bb80e103b61ac44b985e302120b240e3835102960cfc3c08783075a1bd43ad8967055e2b6c45740398712138c2a4837f000e00e401f828302b2178c4d2403f86320c5a01cc549000e020c301842904a60384317845b032a02bc04e40258002000c0138023007a19e400980bf004a006607380e300310096000803d005e009c0128035828e15fc0ae402f8002073c0da40258002009c130803d008e16241828025070a038423c85e309c60a0c12f815911c90096000803d0182015c08d817d052a1db400582c90f021dec39686f701b628e404c40238cf2000c57a8025004601c401c4025800219040018af5032e004c001803f15ea009401a803b091e011403e8af5005e03943c08bb1136e03542c08be710e100960018af5004900fe0018119010606b2012c07100f9000e000800302c61904012403b90f20aac42e40038cf2000a011c8830556219a00ec8a3054a2152001c0010006190401d80488007000c013899e80070004320801d0002000c011804f0c8200fc23080a1096a004c08280d3050a07cc39689b700be03fc37d822a809f0004320899f0002190423080010c8200740008641041e00040118641007e004c247804f050a0154125805280ab13b403487810ef61e1439689b712fa1d244f287c309820502029c0650b9201d42d0404f8002008c320803f0026123c13082e700aa01a43bd878512fa1d2402781450f120e84209842915de014c194404f8026098402e84b1034a05540ab81490402138c0274069800e06744ac87b316110176028824300ee138c0434055802601541288259049201d40838bb080ab01d402a8051048601dc2038bb080ab09240d2815502ae082c10081d50b59014e0c485290a5613b45af403f800200f410740238002008c320803f0093050c000404391520a9442d403f80021904011803b8062083a011c001004619044cf403590ee0aac42d402380020abc320820f0002092401f864104c2008c009803308c200d42998007033a1dec4be86d9003a262412f84e9011601a43e14035807616bc0d48034807f2fc45d8403b885217f43174035800216bc4cd8a5505d21e143a4801d131213a41778525031207fa011c001006a01cc1c786410492015406c847901e200441f58429004600fc2f1840900761dec0ce84b1048500ee230897d0a6600ec3c0872d003a00243ac874d12fa117c2f5865d05de0bcc08e878b052e027c38e832b038e1c5c1b88561124e23a41d782b103ee0484352403f8002008c130862f082206541ed829106761e645ac40058c6a09d4139871b0696113408183450166001201dc00705a6067432681cb09822dfc26282d10bd61ec401d40238bfa008a01dc09701fa047a01cc8830b16237a01bcb090afe2332019c4b903dd00be0198071005e123c0ce80070962002c57a804501ca2ec403b8117053500ce0ec8a8d08de01bc1bc8039176100be0ec837f128616240a7402d90ce216c42789c310ad00ae06487b0804f190400040258ae2051a011c2590821004e3218000800709dc000c0130002008c44c80030b0e00fa001caf50005008e00981390005002e52a864b09722392004c98f0f61000e011800300262254116800b0002033400440238ae6002e0008899045a000444c800300260aa4431800900460a7a004c0011275000e00480a3000600040e440038006002411680a28007004c00080090cae06f40518307107a0094001800b17c626ac5178bad015a004433483bd09c616942d781230266176c0e185cf173e046c19684b9012a192a001c0010006058c2b981668007000449d83a3096a1514000863f038624f45d580031432276c39987450f021cb40fc8234804b0c1c53e4009827a000633c800100262bd411680a30002004c57a822d019e0f5c443818b137626ac3018382800319bc33c8001112a2c1c0298001112a002444e8571112618fc4468891093e05cc3d280cb091e043c26080d300d626dc4f2855f08c50026583889d0ae2224c448863f071e223424f81730f4a1874065888b1552130406985770e5a26dc434802713e611942318495004a02bc06a855f005a149a000c053055200bc000885710b6219c42f80090aea214a004c4ed05521e740b8800901ea278c3c7878d136e1df453982d5006e026c015863f086e043a015ca7900f6118a004c38f09da0aa43ce8171045a151413080130c3a171c31f810f086e04ac260808d011e00cc0b48bc2800300bc2a28053002618fc0008009165208b4154828b01d2176c113812d0256130401587bf11f2235c5878927031a02341c989e50a5e16444fe402b80561e34058402b898226043be864f050227cc2ba88ce801300bc2e38001002608b413080ef02a100060098053005e18fc015800102be24b448d88f103c6070c499812b0a761ab435287810e52193c140844e8003004c029802f005608b402481c7071e18fc2a280010346056c0b0816302de063c0cf817903c21e3c3c9853b14f21cb43a887490ac209a413d826b002a0db40048450800308b4009812f009207340178bbb00a600ac10681c70086) (ReplayFast.packedGroup 5 0x286a003c00100060b6c130805b007a190c33c866f041e0c643e6802f018600dc2ed801b0c961e043bd87850e5a26dc3a48009017e001c0058b0b11aa285c603400b8afe2284501800f119d001e00080e10032030409340038002190400580070076000c33785790171001e01380010016001c01c400b804e0034005801c801b00043208001007a003422b401d9656000c337839a801b19bc001400b80021904003c0030cde02ea001c0010c82001c00181c4800f000c003800b004e0ec2005c0010c8200040018004800f2bd40008641000624ea002c03d08ad000e000800300461f7c018864100f9000e33c8003004e00940118005006a001c595804300260074260800b033a192c2d7804a80170f443c0877b136e25f406b857f005a0a944504007804600940018027000a00d41308013091a007c00380bf0016178c18c800d05de1db4164814b0ef625f402683c2801b00dc4df400b8006009c002801300460094246801f006a001c05f802f04c20034031802b07b60f9c01481910082011408980d515f206040c181b10eda08fc164800b14a61e0406183c301120bc44db8aa1114900a60068003004e00140098023004a123400f80bf00560f9c1ed80630052086c0228032805300040068003004e00140098023004a123400f8035000e02fc01583e707b600bc060803301aa2be40d8805100161e043bd80c3078626dc4be80290f3e2292019c00102260454192828903ce159a015c00d04c2000c31783df082600fc00283e9005e008c0128013091a007c032821100c6009c01a800700560644020804502262be408b81b1047e00cc005878514f6030a022c035000e02bc05e800b027602043bd81b10112264a020c00101822b64089402b802207440e985e703760bbc56285f3036208fc32f89bd001500360008003004e008c0128005006a004c246801f000e00bc173802b032a052419d815503720974057807f021a074c2b281ff063600341b482ef030a05f411f808111c2075c05f402b80020b9c130862f0862021459782130d62064c1198066803f0004130804b1336031c0c981db022618340ee40058002000c013802500460e3c0188013091e00142fc801e800b008c02181e9003a130459583d10c3a001c0ce87810ef61e1439689b712fa1d2401580d7022200b429a82a5000a288c452401f803e01041bc8a8c80830004130834905ce00bc2b280dd073a079c3178289018a266a00fc00104c20d24013898504ba069c00f83790b4e0d9c31583aa803f0ea4315801e804b00043208001004600943ef8039806201f2012c679004600940f48003004e00bc13080390082))) (q (ReplayFast.packedGroup 3 0x1d0c00a86fb0dfe008432540018006002c23786ed014e00440988000801b001442e857f10a5002e0138005001a002c024400d800a000c4cf893b0cf2001c0488048801300140018af7176a02a40e080088017000c0038005016900064aa800080130a24000400785b60002002c0010c8200040018007000a002410181008013000c0038005027a000416d81bd13160c0431281c100da0a2419480c70322005a002c001000a001e003807d0002001c0188071133d001e000803d006a000400182db0cf219bc321803d0bb600dc061820f000e10e4004819d017e01643bd4009800210e400182db048a012c02c85af0ef6) (q (ReplayFast.packedGroup 2 0x2c0008005032e1f340f44001804e000400980050fbe000c00380088003009c000800b000a2bd41d84001804e19bc00580030f9a0004006800516560a9403040018006002c3e680130bb6001c0028679000212e4007819d0ef60f440798042801f12e421c800b000a000c1568245008603cc27487290ef6) (ReplayFast.packedGroup 0 0x270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437602 : (runProg 6 (evenMask 217) (s2437602,get4 s2437602 0) p2437602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h60 h61 h96 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u92 := (R u28 Z1375 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2437602 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3972,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u71 Z1993 71),Z2837⟩,⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1281 28),Z2256,Z3319⟩,⟨⟨(R u28 Z533 28),Z4131,(R u28 Z533 28),(R u28 Z533 28)⟩,(R u96 Z1564 96),Z2410,Z3606⟩,⟨(R u71 Z729 71),Z1783,(R u60 (R u52 Z2662 52) 60),Z3876⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3992,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),Z2038,(R u52 Z2865 52)⟩,⟨⟨(R u1 Z379 1),Z4065,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u60 (R u28 Z1379 28) 60),Z2306,Z3376⟩,⟨⟨(R Z602 u5 5),Z4149,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u128 (R u96 Z1623 96) 128),Z2435,Z3689⟩,⟨(R u1 Z811 1),(R Z1846 u116 116),(R Z2726 u61 61),Z3905⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,(R u71 Z1142 71),(R u57 Z2078 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z450,Z4083,Z450,Z450⟩,(R (R Z1477 u89 89) u125 125),Z2341,Z3427⟩,⟨(R u6 Z641 6),Z1693,(R u57 Z2505 57),Z3756⟩,⟨Z894,Z1895,Z2770,Z3928⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4027,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1207 96),Z2181,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,(R u96 Z1511 96),Z2381,Z3495⟩,⟨Z682,Z1736,(R Z2620 u59 59),Z3818⟩,⟨Z950,(R u70 Z1947 70),Z2805,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,(R u71 Z2000 71),Z2843⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4051,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1316 u89 89) u92 92),Z2264,Z3325⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,(R u96 Z1569 96),Z2419,Z3620⟩,⟨Z739,Z1794,(R u52 Z2666 52),Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3996,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),Z2043,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z399 65),Z4069,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u60 (R u28 Z1391 28) 60),(R Z2324 u105 105),Z3384⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,(R u96 (R Z1634 u92 92) 96),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u65 Z830 65),(R Z1850 u116 116),(R Z2750 u125 125),Z3909⟩⟩,⟨⟨⟨Z190,Z4014,Z190,Z190⟩,(R u71 Z1150 71),Z2117,Z3178⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,Z1481,Z2346,Z3443⟩,⟨(R u6 Z648 6),Z1707,Z2547,Z3762⟩,⟨Z923,(R u6 Z1915 6),Z2782,Z3935⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4032,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),(R (R Z2195 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z510,Z4117,Z510,Z510⟩,(R u96 Z1519 96),Z2385,Z3521⟩,⟨(R u7 Z695 7),Z1746,(R (R Z2643 u113 113) u116 116),Z3830⟩,⟨(R (R Z999 u92 92) u116 116),Z1952,Z2814,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1055 u69 69),Z2005,Z2847⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4055,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1334,(R Z2275 u124 124),Z3337⟩,⟨⟨(R Z574 u92 92),Z4140,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1573,Z2424,Z3641⟩,⟨(R u96 Z771 96),Z1800,Z2701,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),Z2059,(R u57 Z2926 57)⟩,⟨⟨Z425,Z4073,Z425,Z425⟩,Z1439,Z2329,Z3390⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,(R u1 Z1650 1),Z2483,Z3716⟩,⟨Z868,Z1880,Z2754,Z3917⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4018,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1156 71),(R (R Z2141 u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1490,Z2357,Z3470⟩,⟨(R u70 Z661 70),Z1720,(R u122 Z2585 122),Z3787⟩,⟨Z929,(R u6 Z1924 6),Z2786,Z3940⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4037,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1232 57),(R (R Z2217 u105 105) u123 123),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1547,Z2390,Z3566⟩,⟨(R u7 Z703 7),Z1768,(R u60 (R u52 Z2649 52) 60),Z3840⟩,⟨Z1004,(R u7 Z1968 7),Z2821,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z2022,Z2856⟩,⟨⟨(R u1 Z370 1),Z4059,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2297 u61 61),Z3359⟩,⟨⟨(R Z579 u92 92),Z4145,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1579,Z2430,Z3651⟩,⟨Z792,Z1827,Z2712,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1124 7),(R u57 Z2070 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z440,Z4079,Z440,Z440⟩,(R Z1453 u61 61),Z2335,Z3417⟩,⟨⟨(R Z630 u69 69),Z4167,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2497 57),Z3733⟩,⟨Z882,Z1886,Z2762,Z3923⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4023,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1198 96),(R u122 Z2159 122),Z3231⟩,⟨⟨Z490,Z4108,Z490,Z490⟩,(R Z1502 u32 32),Z2362,Z3485⟩,⟨(R u70 Z674 70),Z1727,Z2594,Z3801⟩,⟨Z939,(R u70 Z1940 70),Z2800,Z3945⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4041,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u28 Z1270 28),(R (R Z2222 u105 105) u123 123),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z526,Z4126,Z526,Z526⟩,(R Z1555 u32 32),Z2398,Z3591⟩,⟨(R u71 Z720 71),Z1775,(R u60 (R u52 Z2658 52) 60),Z3868⟩,⟨(R Z1025 u5 5),(R u7 Z1977 7),Z2833,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3975,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1041,(R u71 Z1994 71),Z2838⟩,⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1294 u58 58),Z2258,Z3320⟩,⟨⟨(R u28 Z539 28),Z4132,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u96 Z1565 96),Z2411,Z3610⟩,⟨(R u71 Z730 71),Z1784,(R u52 Z2663 52),Z3877⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3993,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),Z2039,(R u52 Z2871 52)⟩,⟨⟨(R u1 Z383 1),Z4066,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u60 (R u28 Z1384 28) 60),Z2311,Z3378⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,(R u128 (R u96 Z1628 96) 128),(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨Z814,Z1847,Z2742,Z3906⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,(R u71 Z1144 71),(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z451,Z4084,Z451,Z451⟩,(R Z1478 u125 125),Z2342,Z3428⟩,⟨(R u6 Z642 6),Z1695,(R u57 Z2506 57),Z3758⟩,⟨Z896,(R Z1901 u69 69),Z2771,Z3929⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R (R Z2191 u44 44) u59 59),(R u128 Z3245 128)⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,Z1512,Z2382,Z3501⟩,⟨Z686,Z1741,Z2639,Z3823⟩,⟨Z951,(R u70 Z1949 70),Z2806,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),(R u71 Z2002 71),Z2844⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,Z2267,Z3327⟩,⟨⟨Z560,Z4136,Z560,Z560⟩,(R u96 Z1570 96),Z2420,Z3632⟩,⟨Z746,Z1795,(R u60 (R u52 Z2667 52) 60),Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3997,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1099 70),Z2048,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z405 65),Z4070,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u60 (R u28 Z1395 28) 60),(R (R Z2325 u105 105) u125 125),Z3385⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,Z1640,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1851 u116 116),(R (R Z2751 u113 113) u125 125),Z3910⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4015,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),Z2124,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4089,Z463,Z463⟩,Z1486,Z2348,Z3445⟩,⟨(R u6 Z650 6),Z1710,Z2548,Z3763⟩,⟨Z925,(R u6 Z1918 6),Z2783,Z3936⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4033,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),(R Z2196 u59 59),(R u128 Z3292 128)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u96 Z1520 96),Z2387,Z3524⟩,⟨(R u7 Z697 7),Z1748,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3833⟩,⟨(R (R Z1001 u92 92) u116 116),Z1958,Z2815,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),Z2011,Z2849⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4056,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1348 u59 59),Z2276,Z3339⟩,⟨⟨(R Z576 u92 92),Z4141,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1575,Z2425,Z3642⟩,⟨(R u96 Z777 96),(R u52 Z1802 52),Z2704,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2061,(R u57 Z2927 57)⟩,⟨⟨Z431,Z4075,Z431,Z431⟩,Z1440,Z2330,Z3412⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R u1 Z1653 1),(R u57 Z2490 57),Z3718⟩,⟨Z872,Z1881,Z2755,Z3918⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4020,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1158,(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,Z1491,Z2359,Z3472⟩,⟨(R u70 Z664 70),Z1721,Z2586,Z3789⟩,⟨Z931,(R u6 Z1925 6),Z2790,Z3942⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4038,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1234 57),(R (R Z2219 u105 105) u123 123),(R u128 Z3304 128)⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,Z1549,Z2392,Z3570⟩,⟨(R u7 Z706 7),Z1769,(R u60 (R u52 Z2652 52) 60),Z3854⟩,⟨Z1013,(R u7 Z1971 7),Z2823,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),Z2025,Z2858⟩,⟨⟨(R u1 Z373 1),Z4061,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2299 u61 61),Z3372⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,Z1586,Z2431,Z3654⟩,⟨(R u1 Z798 1),Z1830,Z2713,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4005,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1126 7),(R u57 Z2072 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z442,Z4080,Z442,Z442⟩,Z1462,Z2337,Z3422⟩,⟨(R Z631 u69 69),(R u65 Z1673 65),(R u57 Z2499 57),Z3735⟩,⟨Z884,Z1889,Z2764,Z3925⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4024,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1200 96),(R u122 Z2160 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R u96 Z1508 96),Z2366,Z3488⟩,⟨(R u70 Z676 70),Z1730,(R u52 Z2595 52),Z3803⟩,⟨Z942,(R u70 Z1941 70),Z2801,Z3946⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4042,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1272 28),Z2251,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z527,Z4127,Z527,Z527⟩,(R u96 Z1561 96),Z2399,Z3593⟩,⟨(R u71 Z723 71),Z1777,(R u52 Z2659 52),Z3873⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),Z2834,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R u71 Z1997 71),Z2839⟩,⟨⟨(R u71 Z313 71),Z4048,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2260,Z3321⟩,⟨⟨(R Z549 u44 44),Z4133,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 Z1566 96),Z2413,Z3611⟩,⟨(R u71 Z732 71),Z1786,(R u60 (R u52 Z2664 52) 60),Z3878⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3994,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),Z2040,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z386 1),Z4067,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u60 (R u28 Z1385 28) 60),Z2317,Z3380⟩,⟨⟨Z610,Z4152,Z610,Z610⟩,(R u128 (R u96 Z1629 96) 128),(R (R Z2458 u44 44) u64 64),Z3691⟩,⟨(R u65 Z821 65),(R Z1848 u116 116),(R (R Z2747 u113 113) u125 125),Z3907⟩⟩,⟨⟨⟨Z188,Z4012,Z188,Z188⟩,(R u71 Z1146 71),(R u57 Z2081 57),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R (R Z1479 u89 89) u125 125),Z2343,Z3434⟩,⟨(R u6 Z644 6),Z1701,Z2541,Z3759⟩,⟨Z897,Z1905,Z2776,Z3931⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4030,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),(R (R Z2193 u44 44) u59 59),(R u128 Z3246 128)⟩,⟨⟨Z506,Z4115,Z506,Z506⟩,Z1513,Z2383,Z3517⟩,⟨(R u7 Z691 7),Z1742,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3824⟩,⟨Z978,(R u70 Z1950 70),Z2808,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R u71 Z2003 71),Z2845⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4053,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1325 28),(R Z2270 u124 124),Z3328⟩,⟨⟨Z564,Z4138,Z564,Z564⟩,Z1571,Z2421,Z3633⟩,⟨Z752,Z1798,(R u52 Z2670 52),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3998,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),Z2049,(R u128 Z2900 128)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4071,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1428,(R (R Z2327 u105 105) u125 125),Z3386⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,(R u1 Z1644 1),(R u128 Z2464 128),Z3710⟩,⟨Z845,Z1852,(R (R Z2752 u113 113) u125 125),Z3912⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4016,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),(R (R Z2138 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z468,Z4102,Z468,Z468⟩,Z1487,Z2351,Z3446⟩,⟨(R u6 Z651 6),Z1716,(R u52 Z2553 52),Z3784⟩,⟨Z926,(R u6 Z1921 6),Z2784,Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4034,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1229 57),Z2201,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1532,Z2388,Z3563⟩,⟨(R u7 Z700 7),Z1760,(R (R Z2646 u113 113) u123 123),Z3835⟩,⟨(R (R Z1002 u92 92) u116 116),(R u7 Z1965 7),Z2817,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),Z2016,Z2850⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4057,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1365,Z2280,Z3341⟩,⟨⟨(R Z577 u92 92),Z4142,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1576,Z2427,Z3644⟩,⟨(R u96 Z784 96),(R u52 Z1805 52),Z2706,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,Z2062,(R u57 Z2928 57)⟩,⟨⟨Z434,Z4076,Z434,Z434⟩,(R Z1450 u61 61),Z2332,Z3413⟩,⟨⟨(R Z627 u69 69),Z4163,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u1 Z1655 1),(R u57 Z2493 57),Z3719⟩,⟨Z873,Z1883,Z2758,Z3919⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4021,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1194 96),(R u122 Z2155 122),(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,Z1499,Z2360,Z3473⟩,⟨(R u70 Z667 70),Z1722,(R u122 Z2587 122),Z3793⟩,⟨Z933,(R u70 Z1935 70),Z2791,Z3943⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4039,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1235 57),(R (R Z2220 u105 105) u123 123),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z522,Z4124,Z522,Z522⟩,Z1550,Z2394,Z3575⟩,⟨(R u71 Z714 71),Z1773,(R u60 (R u52 Z2655 52) 60),Z3861⟩,⟨Z1017,(R u7 Z1974 7),Z2824,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),Z2033,Z2859⟩,⟨⟨(R u1 Z376 1),Z4062,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1373 u92 92) u123 123),(R Z2301 u61 61),Z3373⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,(R u128 (R u96 Z1617 96) 128),Z2433,Z3663⟩,⟨(R u1 Z802 1),Z1832,(R Z2721 u61 61),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4006,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u57 Z2074 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z443,Z4081,Z443,Z443⟩,Z1468,Z2339,Z3424⟩,⟨Z633,(R u65 Z1679 65),(R u57 Z2502 57),Z3737⟩,⟨Z886,Z1890,Z2767,Z3926⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4025,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1202,(R Z2165 u105 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,(R u96 Z1509 96),Z2379,Z3489⟩,⟨(R u70 Z677 70),Z1731,(R u52 Z2597 52),Z3806⟩,⟨Z945,(R u70 Z1944 70),Z2803,Z3947⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4043,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1275,Z2253,Z3317⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u96 Z1562 96),Z2401,Z3596⟩,⟨(R u71 Z726 71),Z1778,(R u52 Z2660 52),Z3874⟩,⟨Z1032,(R u71 Z1988 71),Z2835,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3977,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,(R u71 Z1999 71),Z2840⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4049,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u122 Z1315 122),Z2262,Z3323⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R u96 Z1567 96),Z2415,Z3613⟩,⟨Z735,Z1789,(R u60 (R u52 Z2665 52) 60),Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3995,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),Z2042,(R u128 Z2893 128)⟩,⟨⟨(R u65 Z396 65),Z4068,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u60 (R u28 Z1390 28) 60),(R (R Z2323 u105 105) u125 125),Z3382⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,(R u128 (R u96 Z1633 96) 128),(R Z2459 u64 64),Z3696⟩,⟨(R u65 Z824 65),(R Z1849 u116 116),(R (R Z2748 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨Z189,Z4013,Z189,Z189⟩,(R u71 Z1148 71),(R u57 Z2083 57),Z3158⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R (R Z1480 u89 89) u125 125),Z2345,Z3441⟩,⟨(R u6 Z647 6),Z1704,(R u52 Z2542 52),Z3760⟩,⟨Z898,(R u6 Z1912 6),Z2780,Z3932⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4031,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),(R (R Z2194 u44 44) u59 59),(R u128 Z3247 128)⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,(R u96 Z1518 96),Z2384,Z3519⟩,⟨(R u7 Z694 7),Z1744,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3829⟩,⟨Z980,(R u70 Z1951 70),Z2811,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1054 u69 69),(R u71 Z2004 71),Z2846⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4054,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1328 28),(R Z2272 u124 124),Z3333⟩,⟨⟨Z568,Z4139,Z568,Z568⟩,Z1572,Z2422,Z3635⟩,⟨(R Z760 u32 32),Z1799,Z2700,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3999,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),Z2054,(R Z2908 u116 116)⟩,⟨⟨Z421,Z4072,Z421,Z421⟩,Z1433,(R (R Z2328 u105 105) u125 125),Z3388⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,(R u1 Z1647 1),(R u128 Z2473 128),Z3713⟩,⟨Z854,(R Z1874 u5 5),Z2753,Z3916⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4017,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),(R (R Z2140 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,Z1488,Z2356,Z3469⟩,⟨(R u6 Z653 6),Z1718,(R u52 Z2554 52),Z3786⟩,⟨Z928,(R u6 Z1923 6),Z2785,Z3939⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4036,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1231 57),Z2214,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z516,Z4121,Z516,Z516⟩,Z1534,Z2389,Z3564⟩,⟨(R u7 Z701 7),Z1763,(R u52 Z2648 52),Z3837⟩,⟨(R (R Z1003 u92 92) u116 116),(R u7 Z1967 7),Z2820,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z2019,Z2855⟩,⟨⟨Z368,Z4058,Z368,Z368⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2283,Z3353⟩,⟨⟨(R Z578 u92 92),Z4143,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1578,Z2429,Z3645⟩,⟨Z787,(R Z1821 u44 44),Z2707,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1122 7),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z437,Z4078,Z437,Z437⟩,(R Z1451 u61 61),Z2333,Z3415⟩,⟨⟨(R Z628 u69 69),Z4164,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u1 Z1656 1),(R u57 Z2496 57),Z3721⟩,⟨Z875,Z1884,Z2761,Z3922⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4022,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,Z2156,Z3211⟩,⟨⟨Z484,Z4107,Z484,Z484⟩,Z1500,Z2361,Z3475⟩,⟨(R u70 Z668 70),Z1724,(R (R Z2590 u113 113) u116 116),Z3795⟩,⟨Z937,(R u70 Z1938 70),Z2792,Z3944⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4040,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,(R Z2221 u123 123),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,Z1553,Z2396,Z3589⟩,⟨(R u71 Z717 71),Z1774,(R u60 (R u52 Z2656 52) 60),Z3866⟩,⟨Z1022,(R u7 Z1976 7),Z2829,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3991,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),Z2034,(R u52 Z2860 52)⟩,⟨⟨(R u1 Z377 1),Z4063,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1374 u89 89) u123 123),Z2304,Z3375⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R u128 (R u96 Z1622 96) 128),Z2434,Z3670⟩,⟨(R u1 Z804 1),Z1836,(R Z2722 u61 61),Z3904⟩⟩,⟨⟨⟨Z162,Z4007,Z162,Z162⟩,(R u71 Z1139 71),(R u57 Z2076 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z448,Z4082,Z448,Z448⟩,(R (R Z1476 u89 89) u125 125),Z2340,Z3425⟩,⟨(R u6 Z635 6),(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57),Z3746⟩,⟨Z892,Z1892,Z2768,Z3927⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4026,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 Z1204 96),Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R u96 Z1510 96),Z2380,Z3491⟩,⟨(R u70 Z679 70),Z1733,(R u52 Z2600 52),Z3817⟩,⟨Z947,(R u70 Z1946 70),Z2804,Z3948⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4044,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u28 Z1280 28),Z2254,Z3318⟩,⟨⟨(R u28 Z530 28),Z4130,(R u28 Z530 28),(R u28 Z530 28)⟩,(R u96 Z1563 96),Z2409,Z3602⟩,⟨(R u71 Z727 71),Z1780,(R u60 (R u52 Z2661 52) 60),Z3875⟩,⟨Z1035,(R u71 Z1991 71),Z2836,Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437602 ok2437602)
