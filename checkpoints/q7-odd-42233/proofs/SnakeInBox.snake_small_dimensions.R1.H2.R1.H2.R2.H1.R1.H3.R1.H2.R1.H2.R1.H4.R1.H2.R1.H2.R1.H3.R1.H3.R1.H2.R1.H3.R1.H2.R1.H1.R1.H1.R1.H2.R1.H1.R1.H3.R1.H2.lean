import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (lf 7181000739) (lf 1053955576194228418) (lf 69826438324303)) (node (node (lf 1695889) (lf 16912449541) (lf 1695889) (lf 1695889)) (lf 8855234388183685070992) (lf 6107586579) (lf 68726792364093)) (node (node (lf 48930482233367) (lf 139648178307096) (lf 48930482233367) (lf 48930482233367)) (lf 4362575925) (lf 139103053766861) (lf 3416479)) (node (lf 1318945) (lf 1597507) (lf 1908905) (lf 3375413))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (lf 90673421238059478307651620) (lf 15906480331) (lf 9372026984762365821102)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 1387137825643986964) (lf 120960574849172) (lf 1153060609606779068)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 14967070879) (lf 3293455)) (node (lf 11208532131) (lf 11953868501719538221060) (lf 61030211084331) (lf 3522881))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 46730922074131) (lf 11274616849) (lf 46730922074131) (lf 46730922074131)) (lf 12819161239) (lf 52233044189211) (lf 140204578824383)) (node (node (lf 6241361941) (lf 136352864600136) (lf 6241361941) (lf 6241361941)) (lf 69823350956079) (lf 17248805025) (lf 3195163)) (node (lf 99517413531813) (lf 13893165251) (lf 1941613) (lf 3408207))) (node (node (node (lf 1679493) (lf 12080021509) (lf 1679493) (lf 1679493)) (lf 8781505959783715651750) (lf 62127843418185) (lf 206716307161176)) (node (node (lf 6641530511650192507012) (lf 16643981329) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703145) (lf 51133398294605) (lf 17249050873)) (node (node (lf 4228112411) (lf 138554169589866) (lf 4228112411) (lf 4228112411)) (lf 1441187619047604256) (lf 15839592612) (lf 3375401)) (node (lf 1433767) (lf 1663051) (lf 139104127639757) (lf 3277149)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 5167996997) (lf 140203907735787)) (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 51133264076821) (lf 1711436585126035516)) (node (node (lf 10330573015638421454868) (lf 116559507521576) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4094074925) (lf 14832803997) (lf 3547567)) (node (lf 10625612834976808796176) (lf 6644342851) (lf 16712016073) (lf 3506485))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (lf 15906218155) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 5570207763) (lf 15704342535) (lf 5570207763) (lf 5570207763)) (lf 103915996995733) (lf 1818774) (lf 2089087)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 17114587343) (lf 3227925)) (node (lf 12013887651) (lf 14295802051) (lf 58830516477995) (lf 3293509))) (node (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 14027448519) (lf 974931)) (node (node (lf 46732801155093) (lf 12885426193) (lf 46732801155093) (lf 46732801155093)) (lf 104465954029718) (lf 12765570287955625001034) (lf 1153061709118554302)) (node (node (lf 12684861595) (lf 128657088397396) (lf 12684861595) (lf 12684861595)) (lf 12953575599) (lf 140752388325536) (lf 3211553)) (node (lf 6641602578041397330052) (lf 1646665) (lf 68726792478797) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 13422362629) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737416605737) (lf 14027448525) (lf 17181909224)) (node (node (lf 7822230220957885309060) (lf 17046683665) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614280857) (lf 68725718605853) (lf 17249050817)) (node (node (lf 6375858207) (lf 139654083887216) (lf 6375858207) (lf 6375858207)) (lf 106115691323553) (lf 16040927431) (lf 3506473)) (node (lf 1333091880732508196) (lf 58829979639883) (lf 16175177901) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 7315529805) (lf 140203907735759)) (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 12544182333624451366932) (lf 141304224768189)) (node (node (lf 88520954929301) (lf 136350717116456) (lf 88520954929301) (lf 88520954929301)) (lf 8389107741) (lf 139103053717661) (lf 3244301)) (node (lf 12953329817) (lf 13624729795) (lf 16175145161) (lf 3440955))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 1695823) (lf 1657386792527724592)) (node (node (lf 10134659219) (lf 16643981319) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 66526426865737) (lf 1720444884563509310)) (node (node (lf 119857371906203) (lf 131954281152576) (lf 119857371906203) (lf 119857371906203)) (lf 1135012671898681516) (lf 14967070879) (lf 3227927)) (node (lf 29140078370853) (lf 14295867589) (lf 13355929156955920744490) (lf 3408201))) (node (node (node (lf 237573) (lf 1106053) (lf 237573) (lf 237573)) (lf 12819243183) (lf 14966972619) (lf 679987)) (node (node (lf 99516071190675) (lf 14227767313) (lf 99516071190675) (lf 99516071190675)) (lf 12416622745) (lf 12765570287405265141786) (lf 141304359002353)) (node (node (lf 14832378013) (lf 139652204838996) (lf 14832378013) (lf 14832378013)) (lf 140200686117023) (lf 7181459523) (lf 3195173)) (node (lf 11342766243) (lf 12101460473106039095304) (lf 13429788193594314407980) (lf 3490133))) (node (node (node (lf 253959) (lf 14630469637) (lf 253959) (lf 253959)) (lf 91882494649641645491191824) (lf 132505178579145) (lf 17114833147)) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (lf 4228358171) (lf 12839492372788973043740) (lf 9482770506747171700928)) (node (lf 14966595743) (lf 106115288670369) (lf 15973810374) (lf 3244331)) (node (lf 97318121824421) (lf 12175328519692063694914) (lf 16980484269) (lf 3195235)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 100344827939109294114947140) (lf 16040943791)) (node (node (lf 663569) (lf 12885426183) (lf 663569) (lf 663569)) (lf 1482805) (lf 14765695172) (lf 141304224653533)) (node (node (lf 720660063086346376) (lf 109963242962996) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311917) (lf 69825364451359) (lf 3162383)) (node (lf 2885984291) (lf 46734143692867) (lf 132506789159081) (lf 3408193))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (lf 1433647) (lf 7449747535) (lf 132506789224625)) (node (node (lf 12013756563) (lf 17046683655) (lf 12013756563) (lf 12013756563)) (lf 12819308695) (lf 1549304248486494280) (lf 141304358985919)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 1564735) (lf 17248805085) (lf 3473689)) (node (lf 11342749859) (lf 1468216364241534982) (lf 1126030764565946538) (lf 3162443))) (node (node (node (lf 1417361) (lf 10200743941) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 16040845519) (lf 8523817079)) (node (node (lf 99516339658901) (lf 15704342545) (lf 99516339658901) (lf 99516339658901)) (lf 16711688377) (lf 1126021967399051418) (lf 17249067249)) (node (node (lf 2214846491) (lf 138553095848026) (lf 2214846491) (lf 2214846491)) (lf 1581121) (lf 15906709669) (lf 3211559)) (node (lf 1384615) (lf 936859236700815496) (lf 139104396091627) (lf 3391835))) (node (node (node (lf 647215) (lf 16107044869) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 6107603027) (lf 17114816731)) (node (node (lf 10671546515) (lf 128653061865496) (lf 10671546515) (lf 10671546515)) (lf 1414164371881672730) (lf 14832853149) (lf 3219847)) (node (lf 12819095703) (lf 9445602264933595545760) (lf 15973531814) (lf 3522861)) (node (lf 8560118009301034123400) (lf 129206509461699) (lf 62129856929871) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 1053962173398221003) (lf 69826438324271)) (node (node (lf 1302663) (lf 16912523388) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 1744981) (lf 208915598770268)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 4362575917) (lf 139103053766813) (lf 3449251)) (node (lf 35736342749209) (lf 4765294659) (lf 16712081641) (lf 3391797))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (lf 11879686315) (lf 14027432133) (lf 1974385)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 120960574849172) (lf 9445872513899808129212)) (node (node (lf 6107144219) (lf 136351522422836) (lf 6107144219) (lf 6107144219)) (lf 106115557138589) (lf 1827023) (lf 3326223)) (node (lf 11476967587) (lf 11953868503918561476612) (lf 59930565173291) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 46732801122323) (lf 11275477032) (lf 46732801122323) (lf 46732801122323)) (lf 104465954128038) (lf 51133398278171) (lf 140204578693311)) (node (node (lf 6241624093) (lf 138551887888456) (lf 6241624093) (lf 6241624093)) (lf 69823350956063) (lf 14832771233) (lf 3244315)) (node (lf 11611218085) (lf 13893165251) (lf 68727060930667) (lf 3457359))) (node (node (node (lf 1417373) (lf 12080685108) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 12396576851988690042896) (lf 206716307161176)) (node (node (lf 7822122132367603810436) (lf 16644186232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703129) (lf 68725718605909) (lf 141304224751809)) (node (node (lf 6375596059) (lf 139653681234026) (lf 6375596059) (lf 6375596059)) (lf 1441187618913386528) (lf 15570862244) (lf 3408169)) (node (lf 1384489) (lf 50032947060803) (lf 139104127639725) (lf 3293533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95669055742114) (lf 6241755211) (lf 17114734831)) (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 417827) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 10330573011789929414664) (lf 119858042454056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4094074909) (lf 16980353229) (lf 3383707)) (node (lf 12953329823) (lf 6644359235) (lf 16712016041) (lf 3522869))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 5570224147) (lf 15704580202) (lf 5570224147) (lf 5570224147)) (lf 101716973625493) (lf 1622166) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 116561118134336) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 17114587295) (lf 3277077)) (node (lf 801734203301724323) (lf 117111747322053) (lf 13355938164705535475786) (lf 3342661))) (node (node (node (lf 237585) (lf 57349) (lf 237585) (lf 237585)) (lf 7449600047) (lf 14966989007) (lf 974899)) (node (node (lf 46732801187861) (lf 12886089792) (lf 46732801187861) (lf 46732801187861)) (lf 104465551376534) (lf 12765570287955625000986) (lf 1153061709118423230)) (node (node (lf 14832345243) (lf 131955623329876) (lf 14832345243) (lf 14832345243)) (lf 12953575583) (lf 1153043565163184288) (lf 3277089)) (node (lf 1368103) (lf 44535120437257) (lf 68726792478765) (lf 3391829))) (node (node (node (lf 253969) (lf 13422862408) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 14027448521) (lf 140754200363192)) (node (node (lf 1237015) (lf 17046839422) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 68725718556749) (lf 17249018097)) (node (node (lf 10805829787) (lf 138555109113976) (lf 10805829787) (lf 10805829787)) (lf 141300197744817) (lf 16040927399) (lf 3522857)) (node (lf 1333088032240467976) (lf 58829979607107) (lf 139104396091597) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 6241755205) (lf 140203907735727)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 12148170899) (lf 12544200348022960848916) (lf 139105067180253)) (node (node (lf 101715094462613) (lf 138549740404776) (lf 101715094462613) (lf 101715094462613)) (lf 35738221977645) (lf 9298154428528259072156) (lf 3260685)) (node (lf 7084274890716363292816) (lf 111063963566275) (lf 16175145129) (lf 3522875))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (lf 15906218149) (lf 5436465227) (lf 132507192107217)) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 48933972287513) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (lf 1135012671898681500) (lf 17114587343) (lf 3277079)) (node (lf 10773096719422698307588) (lf 7822338331541218279556) (lf 13355938164155175485482) (lf 3457353))) (node (node (node (lf 368669) (lf 1187845) (lf 368669) (lf 368669)) (lf 16040468655) (lf 16040714443) (lf 1666396739890462770)) (node (node (lf 117108257235091) (lf 14228267092) (lf 117108257235091) (lf 117108257235091)) (lf 16711622837) (lf 138003542139083) (lf 17249067261)) (node (node (lf 12684861589) (lf 128657491050586) (lf 12684861589) (lf 12684861589)) (lf 17114325167) (lf 7181459491) (lf 3227941)) (node (lf 11342766243) (lf 12101460473106039078920) (lf 13429734148749316948012) (lf 3539285))) (node (node (node (lf 647175) (lf 14630821978) (lf 647175) (lf 647175)) (lf 106114751783085) (lf 16174948557) (lf 16980599019)) (node (node (lf 10671562903) (lf 109961363914776) (lf 10671562903) (lf 10671562903)) (lf 3422904347) (lf 14832853205) (lf 3162371)) (node (lf 10671579287) (lf 141300197695665) (lf 15973810342) (lf 3260715)) (node (lf 6789194545579406164104) (lf 120410416455883) (lf 9298240007368015970476) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14027432139) (lf 140203773485263)) (node (node (lf 1187977) (lf 12886007872) (lf 1187977) (lf 1187977)) (lf 33538661720085) (lf 120960574849172) (lf 139104127525053)) (node (node (lf 828750302635278484) (lf 116560312827956) (lf 828750302635278484) (lf 828750302635278484)) (lf 68723839311901) (lf 1576312102422429726) (lf 3211535)) (node (lf 6644080675) (lf 46734412128323) (lf 136904835670185) (lf 3440961))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 6375989323) (lf 9445818464107210014928)) (node (node (lf 801725406134829203) (lf 17046757502) (lf 801725406134829203) (lf 801725406134829203)) (lf 12416508055) (lf 1549304248486395928) (lf 141304358887615)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 4362592303) (lf 14967087265) (lf 3490073)) (node (lf 99517413499043) (lf 13893181639) (lf 1071986469458493610) (lf 3195211))) (node (node (node (lf 1679505) (lf 10201636888) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 8781650092566125297862) (lf 2039929)) (node (node (lf 117108525703317) (lf 15704662122) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 1126020867820175514) (lf 141304358904001)) (node (node (lf 2214846487) (lf 139652607492186) (lf 2214846487) (lf 2214846487)) (lf 35738221944865) (lf 15637979301) (lf 3227943)) (node (lf 11745419427) (lf 1044945627757707400) (lf 16980484331) (lf 3440987))) (node (node (node (lf 9961593105864873607174) (lf 16107217008) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607917) (lf 5704933443) (lf 16846250203)) (node (node (lf 1237139) (lf 131951596797976) (lf 1237139) (lf 1237139)) (lf 1414163271698956314) (lf 121510733455565) (lf 3227907)) (node (lf 14966579351) (lf 9445602264933595480224) (lf 1974505) (lf 3440943)) (node (lf 1400875) (lf 129207314800843) (lf 62129856929839) (lf 3457387))))) (node (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (lf 96218878664867) (lf 1053962173398212802) (lf 13503521126143666798638)) (node (node (lf 1433735) (lf 17046683653) (lf 1433735) (lf 1433735)) (lf 434227) (lf 51132995625029) (lf 208915598770236)) (node (node (lf 48930482233365) (lf 105564391079976) (lf 48930482233365) (lf 48930482233365)) (lf 4362575901) (lf 14832804045) (lf 3482023)) (node (lf 35736342732825) (lf 5033730115) (lf 16175145161) (lf 3424565))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (lf 11611234469) (lf 14832771277) (lf 62129856946257)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 1387141674136010772) (lf 14966907031) (lf 1139548160517701820)) (node (node (lf 6107160603) (lf 138550545711156) (lf 6107160603) (lf 6107160603)) (lf 139101174472885) (lf 2089183) (lf 3490067)) (node (lf 12013838499) (lf 117111478853827) (lf 61030076801099) (lf 3195205))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468971) (lf 100949364644900102929465414) (lf 9445818463007429755056)) (node (node (lf 29139004497941) (lf 12080021521) (lf 29139004497941) (lf 29139004497941)) (lf 104465954128022) (lf 51133398212635) (lf 140203773386943)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 8523341871) (lf 140752388325584) (lf 3277083)) (node (lf 12148088997) (lf 1630403) (lf 62129722712141) (lf 3178833))) (node (node (node (lf 1679517) (lf 12885426181) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 12396716465226540220432) (lf 25233924184)) (node (node (lf 7822230218758660702340) (lf 16912449553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136902151184565) (lf 51133398294557) (lf 17249050865)) (node (node (lf 4228112407) (lf 136355548954736) (lf 4228112407) (lf 4228112407)) (lf 106115691421857) (lf 15839297700) (lf 3424553)) (node (lf 26940786647049) (lf 58829979623499) (lf 16980517101) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 128654538801323) (lf 5436448837) (lf 16175194319)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 417811) (lf 12544200349672429731908) (lf 141304224768237)) (node (node (lf 10330573015638421454856) (lf 128654135607336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8389107765) (lf 16980353181) (lf 3178765)) (node (lf 106113677893785) (lf 13356277955) (lf 15638012073) (lf 3359035))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 12685025453) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 5570256915) (lf 16107044871) (lf 5570256915) (lf 5570256915)) (lf 846777897163571364) (lf 14899789974) (lf 1720444884563640414)) (node (node (lf 120407194820755) (lf 119859653066816) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 14967070927) (lf 3162391)) (node (lf 1351717) (lf 13758963909) (lf 13355938164705535475754) (lf 3211591))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 91277957943850287122169894) (lf 16040730831) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 13422362641) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953526453) (lf 12765570287955624935450) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 136353669906516) (lf 10805813397) (lf 10805813397)) (lf 17114341567) (lf 140752388227232) (lf 3326241)) (node (lf 25841275035683) (lf 12101424440460528091144) (lf 68727060930637) (lf 3424597))) (node (node (node (lf 385041) (lf 14227767301) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 16174948559) (lf 17181909176)) (node (node (lf 1252017190627065862) (lf 92369177608216) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 9150449853405299277976) (lf 68725718556701) (lf 17249018049)) (node (node (lf 10805829783) (lf 139654620758136) (lf 10805829783) (lf 10805829783)) (lf 106115557171361) (lf 15637995687) (lf 3162411)) (node (lf 1333091880732508168) (lf 12175256455500821782594) (lf 139104396091565) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 7315497029) (lf 17114718443)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 1466531) (lf 12544200349672429617172) (lf 139105067180221)) (node (node (lf 101715631349909) (lf 139649252048936) (lf 101715631349909) (lf 101715631349909)) (lf 35738221977629) (lf 1826911) (lf 3293453)) (node (lf 1335331) (lf 1613893) (lf 16712016073) (lf 3350935))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (lf 15906349229) (lf 5436465223) (lf 132507192107185)) (node (node (lf 12013707411) (lf 16912449543) (lf 12013707411) (lf 12013707411)) (lf 846777897163456660) (lf 66526426865689) (lf 141304358985967)) (node (node (lf 2214830107) (lf 138551351017536) (lf 2214830107) (lf 2214830107)) (lf 1135012671898615964) (lf 17114587295) (lf 3408153)) (node (lf 10773132750418740527108) (lf 1630279) (lf 138004750246123) (lf 3490121))) (node (node (node (lf 9887797121271134814212) (lf 1089553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 14966972615) (lf 2056371)) (node (node (lf 117108525670547) (lf 14630469649) (lf 117108525670547) (lf 117108525670547)) (lf 12953526441) (lf 1126021967399051466) (lf 141304359002305)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 17114325151) (lf 1594332548849745954) (lf 3309861)) (node (lf 11745435815) (lf 114912455614661) (lf 13429788193594314162220) (lf 3178841))) (node (node (node (lf 385055) (lf 15704342533) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 16174948553) (lf 16980599003)) (node (node (lf 10671562903) (lf 116558433779736) (lf 10671562903) (lf 10671562903)) (lf 1414164371881738282) (lf 14832853197) (lf 3187075)) (node (lf 12819095707) (lf 141300197695649) (lf 15570878630) (lf 3309867)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 1957999) (lf 3309923)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 13758980293) (lf 17114718415)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 1387141674136125476) (lf 14765695124) (lf 1153060609606910172)) (node (node (lf 828750302635278472) (lf 119858847760436) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723570810925) (lf 1827035) (lf 3244303)) (node (lf 2886000675) (lf 46734412161093) (lf 1925227) (lf 3473729))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 7449731147) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 10200743953) (lf 1220629) (lf 1220629)) (lf 12819259543) (lf 1794139) (lf 141304358756543)) (node (node (lf 4093911069) (lf 128656283091016) (lf 4093911069) (lf 4093911069)) (lf 4362592287) (lf 17248805073) (lf 3522841)) (node (lf 11611185315) (lf 13893181639) (lf 1126029664986939562) (lf 3457357))) (node (node (node (lf 1286277) (lf 11274616837) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 1712209) (lf 206716307161176)) (node (node (lf 117110136316053) (lf 16107044881) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 1126021967331803290) (lf 17249067201)) (node (node (lf 4228128799) (lf 131957099724906) (lf 4228128799) (lf 4228128799)) (lf 1441187619047702576) (lf 15906414757) (lf 3260711)) (node (lf 11745419427) (lf 1044949476249747592) (lf 15906726093) (lf 3178845))) (node (node (node (lf 1302673) (lf 16643981317) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 5704933395) (lf 1144052860663447770)) (node (node (lf 1302679) (lf 136349643374616) (lf 1302679) (lf 1302679)) (lf 1414164371210584090) (lf 139103053766869) (lf 3285391)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 2040041) (lf 3211569)) (node (lf 7181017131) (lf 129207314768067) (lf 69826572574799) (lf 3178861))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 1679437) (lf 16175194347)) (node (node (lf 1695879) (lf 17046741118) (lf 1695879) (lf 1695879)) (lf 3557187619) (lf 51132995624981) (lf 208915598639164)) (node (node (lf 10330320810210796666888) (lf 109962437656616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8389140541) (lf 16980353237) (lf 3514795)) (node (lf 10625473221738958618640) (lf 5570601027) (lf 16175145129) (lf 3473717))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (lf 12684992683) (lf 15906513101) (lf 62129856946225)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 103915996995749) (lf 1818822) (lf 1153060608667254972)) (node (node (lf 6107127827) (lf 139650057355316) (lf 6107127827) (lf 6107127827)) (lf 139101174472877) (lf 1826975) (lf 3195157)) (node (lf 11476983971) (lf 13758931139) (lf 61030076604459) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 14027448523) (lf 974947)) (node (node (lf 46731190542357) (lf 12080783412) (lf 46731190542357) (lf 46731190542357)) (lf 101167016493206) (lf 52232909905947) (lf 1153061709118554334)) (node (node (lf 10537361557) (lf 119860995244116) (lf 10537361557) (lf 10537361557)) (lf 8523341855) (lf 122060556337312) (lf 3178785)) (node (lf 12148121765) (lf 1695943) (lf 62129722712109) (lf 3211601))) (node (node (node (lf 1679533) (lf 12885991488) (lf 1679533) (lf 1679533)) (lf 62126769446959) (lf 12396716465226540187664) (lf 141303956185273)) (node (node (lf 7822230220957683957892) (lf 16912621692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280873) (lf 68725718605901) (lf 141304224686273)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 141300197744829) (lf 129757942939812) (lf 3457321)) (node (lf 10920688686960707141640) (lf 50033081278531) (lf 16175177933) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 6241787981) (lf 16175194287)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482931) (lf 12544200349672429731860) (lf 141304224768221)) (node (node (lf 10330573015638421438472) (lf 131952670539816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8389107757) (lf 139103053717709) (lf 3195149)) (node (lf 12953329821) (lf 13624713411) (lf 16712081641) (lf 3391803))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 15906250925) (lf 8707854109071898132676) (lf 1657386792661942320)) (node (node (lf 82814444134824463330082835) (lf 16107233392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163571348) (lf 14899789974) (lf 1720444884563640382)) (node (node (lf 86871888846994) (lf 128655746220096) (lf 86871888846994) (lf 86871888846994)) (lf 864795044384964764) (lf 17114587355) (lf 3211543)) (node (lf 29139809902627) (lf 14295834821) (lf 13355938164705535279146) (lf 3227975))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 11879702695) (lf 13893198023) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 13422960712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416622761) (lf 12765561280206010400794) (lf 1148555359906676926)) (node (node (lf 12684894365) (lf 138552693194836) (lf 12684894365) (lf 12684894365)) (lf 140200686117039) (lf 140752254009504) (lf 3178789)) (node (lf 1324083581831888902) (lf 12101460469257547055112) (lf 68727060930605) (lf 3473749))) (node (node (node (lf 647185) (lf 14228168788) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 14027432137) (lf 16712007864)) (node (node (lf 10268893331) (lf 98966247473176) (lf 10268893331) (lf 10268893331)) (lf 4228358187) (lf 12839352759550854397980) (lf 17248952513)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 106115557105825) (lf 16040648871) (lf 3195179)) (node (lf 1333091880732491784) (lf 12175328513094859710530) (lf 16980484301) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 7315628109) (lf 16040943823)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 1466515) (lf 121510330671253) (lf 139105067049149)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311925) (lf 69825364451407) (lf 3326221)) (node (lf 2617548835) (lf 42336097181763) (lf 16712016041) (lf 3375425))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 6376005711) (lf 132507057660081)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 12416606359) (lf 66526426767385) (lf 141304358985951)) (node (node (lf 1946378261) (lf 139650862661696) (lf 1946378261) (lf 1946378261)) (lf 1135011022027194524) (lf 14967087313) (lf 3424537)) (node (lf 99517145063587) (lf 43435608825923) (lf 1126030764565946570) (lf 3539273))) (node (node (node (lf 1286289) (lf 1187973) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 16040714439) (lf 2048178)) (node (node (lf 117110136283283) (lf 14630920282) (lf 117110136283283) (lf 117110136283283)) (lf 12953526425) (lf 999920078253801626) (lf 17249067257)) (node (node (lf 14832607389) (lf 136354072559706) (lf 14832607389) (lf 14832607389)) (lf 1144019871287591070) (lf 15906709701) (lf 3162407)) (node (lf 11745435815) (lf 128106595147973) (lf 16175177963) (lf 3359067))) (node (node (node (lf 647199) (lf 15704563818) (lf 647199) (lf 647199)) (lf 132504104607919) (lf 8855378520966094717072) (lf 17114816747)) (node (node (lf 1253527) (lf 119856968712216) (lf 1253527) (lf 1253527)) (lf 1414164371881738266) (lf 16980353243) (lf 3195139)) (node (lf 14966579355) (lf 9445602264933595545776) (lf 130857454583974) (lf 3440941)) (node (lf 8560118005452542083208) (lf 120410416439491) (lf 69826572574827) (lf 3391851)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 14832738507) (lf 17114718383)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 1387141674136125460) (lf 14295793812) (lf 1153060609606910140)) (node (node (lf 828750302635262088) (lf 128654940913716) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723570810909) (lf 17114587355) (lf 3260687)) (node (lf 6644129827) (lf 11953832472922519257092) (lf 61030211084387) (lf 3506497))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 29138736029715) (lf 10201735192) (lf 29138736029715) (lf 29138736029715)) (lf 12013854871) (lf 52233044189267) (lf 140204578824415)) (node (node (lf 6241394717) (lf 131954818023496) (lf 6241394717) (lf 6241394717)) (lf 8523358271) (lf 14966988961) (lf 3162395)) (node (lf 12148056227) (lf 1646791) (lf 1126030764498567338) (lf 3490125))) (node (node (node (lf 1417349) (lf 11275378728) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 62127843434569) (lf 25233924214)) (node (node (lf 117110136348821) (lf 16107315312) (lf 117110136348821) (lf 117110136348821)) (lf 16711622809) (lf 1810525) (lf 141304224751857)) (node (node (lf 6375612447) (lf 136355146301546) (lf 6375612447) (lf 6375612447)) (lf 1441187619047702560) (lf 15839592644) (lf 3309863)) (node (lf 1368227) (lf 1044949476249731208) (lf 15906726061) (lf 3195229))) (node (node (node (lf 1433745) (lf 16644087928) (lf 1433745) (lf 1433745)) (lf 7084346957107568115856) (lf 6107586627) (lf 2072701)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 121510733455517) (lf 3350935)) (node (lf 8191210140627843104918) (lf 9445602263833815416992) (lf 1908937) (lf 3309873)) (node (lf 7181033515) (lf 981897982156300482) (lf 69826572574767) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77c2ba4a8f8cea13dc350484d909a0a923d0c6710d391c2638487a0951b0b4c14782ac95171b943534a89817a0ac2543c2ff05591bde41786f68e1f1c3c03d4a85818a0a7a541c28506020a72386c70d00a91c06410870110662a06186868694ff076453646f5861a1a12379c6f50de529f632e80c914f720a4383848e94f30c5c3434a7781920a7a53ac1fd0402132c2648123024e0fac1f289828f730cfc3594333905a1ee2198c33300c60cc2500c6e714ea27742f58a0094eb1a8434f8511144528fe2398a3e94e707640fc49dd86522772538c4270846157a537c60f03ba15ca536c2d5058529a65348a6b8a1617bc34e4a6994062992533c18f0a1a1522532c69d0d3e14344ee4a6393220ffa530c6c70d960d444ca4a49878e292252fc429076529761e28571095e183c30680fd011d296e04e80a10a99296652c85ef0be2140c03483290d41296634e869f064e140a4c3c043021d140e281898694af0d3c30986cc94ab0d3433886ca877b0ef42b847838cb21972080c1010f05294e29d811894a3148c2a24a4f93ce1242526c5850ae507460e882c68f67204c3d94a4b8a460eec25649c7938e1e0a524c60d0ae1291e2fa8a2b8d5a287641f870b13ef207c32f49eb83be0b1a4f3c66513c3275441049df846201a24e3c701137f208432f49ad83960b1a391c9cf10611c164d686ac820320d43b14001800221f40808705004e0094391864b054221363c1870110421992391c9e113ed1c16000887d020203ac42688850a4a199441387050f661c8a426c00110fa2184147810101d61964330881f0e1620fc42647238e4612ba434c4371455213632c89eb067212a4165852313cd1c8e014802313bd1bfe03d86ff0e451d7618682f680031d7400089bf10c91d7600086ed10c91bf633d865683cf09bc0f7400385a619ba000c10101d6214c42680250046000c000884b095212ac1da8455077e21a450e810f02b6149c047823901da271c399885d0dfa1d740e781e6943b00a401187390e0a1ecc1e74a0b8bce01a24e1c0eb134d26f64e1882a820304044de887c938707ac3b5c7090ed5040608089af94262192080c10101d626bc4f28885067e270a4f3c853109a07844f34765904a1d924d7c10101d628744d749e793ea023a4d7c9e7004e00944d788611416192c1508783138e1c0442e87990dd60d8413788789417282c4d7c9af05a619bc2b684aa948b25dc3434a0b90c21b843758881141621e2521c3af0abd29062f585ed029a01a251fc5e70c89288e2f58a22947b0d344f4497792ee1e1251dc9770f9928e60ec8572946f14cc30e86c6946b0efc2b84a3383b2276a4dec0eb137928c65148734943b0cfc50e4a2f84b6023a509c2d90dda19b24e1ca131385160e2c1866894270b4c33649c390c2270c180878514260d7a516ca290f3128ae21c86ac945320d43c14a278a3a12a2512c9cf0d5d288e2f68068944320a439dc7ef0e75287e2c48668943b1b5c4424a1b877e12b250cc3ab0931285e3818822937b12dc4de473f905a1cfa50ac823142720943cd459b8e06208c32f42e78b360b9a4efc3b5077e277a508c6b108861aba38dc07b02521c6c3a0c82f0e81274633089d10d61283e19282cd06f1282e0138025062e0a943c0878314161e12506c76706ba1c143ce4a0b8e161c04381883f0f3220dc357835d0c4e1a12504c3b100d1281e1838686940b1c143b34a038be201a2172c2e50cd92806287869c93ff1a1c4fec82113f720d441949f98afa15c24fbc783138527ce3768668935b273c3c041e78302214c013802500460d644f989f710c20a1415087830e021d8c4d681e693ef0a3c4d782d3058a07844fb4993932620fa4e3c2dd03b2162c16389c7078a25c24d9c029004a26ca4fbc35713eb149c25449f38dae14942a684ad0a9211241df84250cd2160c23b49f18afa19ba335c2e50cd527be2c582e693db19d426c49eb8d62145425449e9851e0b3416249e7910a279629284a8939327243b349e38bea15ca4f0c701104219824efc3cf10d11e2e384878a93bb0c9c03449db851e0b3c16347078e0e1f424ecc7d113af1fbc3c447b18f62275641a87ca85cf0b9c33749d3875e141c24c49d1903e273e420883e901f208c412880e939b14bc25749cb8f6627264098826938f21340108297052a007a3adc81d0eb5271617a878d8e161e324e1c2851383009c01282a08dc71b8c4dfc2d90cd926f64d3886887bf16441d783de937715f433447b58e0e1ed24dcc7b30e0a209c33249b78bb619cc34f49b5877e15d23d7c81d0f5d26ce23c84909363198c4c6c98d0f0526be14782d3058d26b613788791357160c4d4c6eb0cd1269e1df84aa8ee7201c3b949a5850a0c3414e49a3885201a24d0c6d70cd9267e19080689323107c4c8499d8ac6158421585e900d1266e2b1856108560eca4cac4571329266630f8457011d265e32c86ae932b097c047499390821d824c8c4210d39263e30886d10d8d263641a882092fb25f4005498b835a15924c4c7010f96123a4c3c50100d11c3e38d86f980aa1be438746f38de6002a4c2c3fd0b79260e00580550de620b438645e38bc617840344981862e1a124bfc3bf094d25f603d86f7105e1c6a4bdc71b00f525e609080bd017525de381883692eb0e3c2db497381ee12aa4b8c1d90ae9) (q (ReplayFast.packedGroup 6 0x1c4638880548df71c4c02a400b8df6002a52ec01714b929860208a6095770a5457640f385ae03ca54bc6771575295e36d8a5694cf1ba4533499980822662138c09704e1062604a8188830f02540c340cd804a0332067c025019d06d601381b48367009c0d940ed806a03b20e7c037039d0ee601c83b8873f00a41cf43a380520e8a1d0c0290741118e04c846288cb026423244678132119a52fc6770cad162e2ca866e88ef00c452f40498b162a5a01dc03b00910a06050847681c300b407040e5805a0392071c02d01c5039e01680e6813f027c140427f813e09fa0c9c09d0325011601d8044808f00ec0234995808226521d9c031076503a601680e8930b19ec4c241c9805e07223e6c41d0f99165e2cb866e96230fec26a4b0f878e15e2226c63d089a1912586c3fb0c2e16da3fdc8130ff52c2e0e583b50ae92c2614e8785904a1e123fbc8350fed20ce4198820960f11cc2a547198e3201ea582c5290d992c0e29286ca87070f441e9838307452c06062831f053d2bfe0a0829e8e2b01543f5871495fb170c3424afb831e0dea37bc6f700151ea63f587a88f4f20743d34af9817a0a7a3d2c82f0f4920ce41a88330d092bde315868515eb27ec40643ad875a157a579c5c10c61282e2f48a0a95e319ec2dc4aef83b20b0a576c1df05952bae288850f00d12ba6285850d00d12b9e0328067065d2b960be835695c70ac4156815301c503ce1a580f305892b86183892e9337266c56dc0310ac5206640c86528f631ec41e74a2f807e28ba4c7c6710a66263a562c02d0062127a550c179095d1c6641687188f9b0e3c2004737850a0a7215bc26f0c61016e41287cc80b3209439b405780b613dc15b88e300b61c2c26f84f314b6234c2548abd0dda2a8445f88cb11ce016402b8ac5118e0b4c1478335055d2b1618b80c914f220dc412878511170a1414f42b79586222c56288eb0cb20adc330488b80b61c2c25480f7117e12d427988d2856f239c56d84df104220d4419888b11be1bbc15b4ac580b619e444588df0e161b645624ad3851e195a46dc5f50b71222e385805b095203dc45f80fb094e2b0c47388571116137c1df83c5119e007c25b82950cca208441a883315821bf446d4ac389ee016a55dc6150d8d2ac624b811890471b443058ad88b6b2874358436793fa199215bca071195016e38580a1013a137c02d88e70a9a0adc1b388eb0dae1b7441188e286cf016c47382b70e16137c2da88e3014202742a688e7094e12a41e28ac306ce231a41fc59b106d0d9e47388e306ce1bbc411c8cb0cbe208441a8833140d0d9e35486f110ae222c16680fb051e007c0ef81bf05860d9c15645b5814202742a686ed095216d446547678afa15ca2dac33f140e20c4420883f0d5e17d42be8573057619ba15bc70b014202742a688e700fe020426f84a90ece23ac32c88e30dd61bb42be88cb0cde0b4c15d82b7118e15cc32b8a790c4216d441b8561104a06b43c289a48ecf1c2c25484a7014202742a688e709be1b5c36e88e31196281c41b80f7077e209445f88cf10461a6625b866480b71d9c02d88df0af62ac202dc69900b6233c2bf80a101362aea34ccad511c61c2c050809d0cb22b4c475405b8e16028404e8ad315aa238c56d86990d1e1d9c38588eb0a0e1ba446988cb096219744118825108a2b2c040805b0bee236c2db83ff15bf0f142534add816e12a256dc70b14b52b6633886c695af211c3178811902620423b3c76711c62b562be8ad18dc219a23b3c70b014202743b386990a991d9e56888df0bea235c38580a1013a026c26f8ad511d6196428388d308f2153437488cb0ece0e5456c8ad71576233a56cc57f119e2b5e25887cb8cba278424647678abe15942bf8581035a233c46184b104de19744108827106a204c3e588110ece123431783cb03dd2b5604e80a10e162b4e369854c95a31794050809f0af61b943224acf838a279e2c0856293af279c24747d18fa2275c14f4acd8af61912565c33f0d5d2b262c0855e8e3b1c7403d4ac78af6157a562c60b0d8d295636a8a549583170c3414a9d8b821582507c0dd023d1c2e2928a0f11ce2a7447188eb1582145426f85390e1627dc46582cd118e2b0e380865e8e17027c04e8ac3107e1c2c418868705fe0dfc18388ca9587027c04e86b106720df419f88ca953b2a7429c866c953b14944758a0f11ce2b0428a84df05b20b4c46588c7062e1a1c54e883095831494475865911c62afe29c89ba957b027404d80f705be0472507c507141d1c0e38188230cc92aee1df83dc957302f45594ab7867218ac2fa86c8956b03ec09880ba95670e5424f4a0f8a4a283a558c0a1013e190c34c863e955f028404d8aab877e16241ee4aa381920a82507c539141e26ec4714a0f91d6147446b88d308f2283c4638aa31556232a556c6590cbd2aae32c84df155229f445f4aa9813a026c553c0f705ae047253ec4b514f929ee53d86629547196428a89f793ee2a76385883f153d283e4698539153a23ac28a8659013a026c507870b103e2a8c55288bf01ee0472552c4b50cc12a8e1688661096a22fa507c659107e1ac419c8a0e9543015c42b80f701f6038a507c659013a283c4658a9f867e1ac254ec05b00ae14742894a9b84de07b254cc26f0c552a5e04f809b05ba29ca54ac5f70d592a4e0ef85789523) (ReplayFast.packedGroup 6 0xc2c5424bd985f607ec5784bd7965e23f25eac661131a2d6a5d8cbb110892f4e1878685042a0bd25e8c347068a25ea220c86908820f425e7c2f505f20a340944bcd81d612a2204ca7b1042031c4fd8409061e1a1a5e5c8c70026005c00a87de9033206432b4bc987c613225e3c821103e1e3c4e782f709821ac2054c78f01512f162718bc397662a025e0c30d050a0a7c05e8bbf9502137c24e4bbd808604320b2c16502ba04325ddc161172d02a605380a905f61ef41218ba697730a141868a810d0a105c4e28bb50272050417b8bb7853e1e143c84a31850a0c345408685082e04045da813f02822c04518810e976b13bc37d87e0820306c43518219020207ba5d9c8371763285c5564baf882e13bc3f280550d462eb63c5882b1559271614289c4975703dc16284ab05920a5414b8499071a00fa5d4c49d125624e416c858a974f168c1014001804a008c000810a974b12744a64ba387a623325d0c7890e76042a5cfc3af09312e7639b86a3173706bc4c14b99875212625cbc2850d460a7c37d80a70e8a04a24d8c9b10d452e4e142830d172a284442288430f0a27ec3c78b5b0d462a0417b84eb17261cfc3864b95850a0c3438987190e8a2e54540868509d613b438689c58d4608544e28780972b0a1441b88310f0a1e3417b8b93850a2d6c14f80c3025111f623e80c3091d2e465568b8f850a0c34410881f13f628a43c78a810d0a1a8c39b8b5b053e105c0d780c3090e1c34388800b0ef21cfc3b6855102522e3610182fa87371c641cd897a9717247c2fb89209713031c087439b8e1a0e6c37b47ed8dfe1fb428d4b878826124223dc47b08fa1bda5c2c3950ac52e0e1e2899a9703069c1054b7f852a0a5c3f74b7d81ee269a5bdcb7903be12bc2968b5696f3077c1e38b5696ef024c04b81ee96eb08fc12481e896e719d442a809114b12dc61c487bc96df19d443f88e314b12db623e80c314f50e6e23d839b09192dae50b879096d30e542b24b6796c6080a5b2cabd117d2d8e23d8b618aa2194a5afc8110f9d2d76516829e96b70a141858b5981960a7a5abc017002600fa5aac6230c092d4e3a0876f04060bec053812896a3175c5a34b4b8bea220c54a8b4b12ce03542bd85730ac6077c1d4803e969f177c2b24b4d80860f4a5a5c8e711062a544b38b4994162d1e2bd8560968b0f142bc4b438f0a2d0614f8b3f817a127238dc2450e352cf627e849c9677146428b8b2d11af154c37b8b3b12f5102623c86611042207c4ea87a3139e123426584c90d621ab40928409087a235a59dc3450c06265a58dc6070ae11a8e1428b1a87c316dc1f086a2967311ec23e86f2823703dc08d4b37965a1ef4599c48100150f861f08b32966b219c465892f0ce61a7c35085110bc52cce26f84cc966302f424f4b2f81ee12a2596c55108fe1ef2595c27b08ba1902594c1ad15052c9e39b81ad0ac12c961ca8b238ac6157c11981c89643244456d8964915f22bc4944b1f89321a9c1d889dc963b03dc1624b1b861206c414e4b1983de07b40cb81ce94c719cc2ed8a6315d61a7258bc48108fe04944be4a638be219cc34f8231044e15942dc85bd0752114c5314a758f221f6c53a82f4962b0e540d6856296270cfc4964aed8e12212256dc26f06b922be49e886b119e22ba534c3a9072529961a388d7868a1c3a336c66d05b20b7c47848bb85be19b245bc127130522be33988af0a22143c2f18a649167235c00b8013002a1e52457c6730d3a1a8419485e2915714cc29a8016914f0c1c1ae48a381be0c8c157489f808607ba44dc25904ba06aa44bc1dd0af1224e22a84510725223e020803d09551016228840490af00bc56d48518522195a1ecc3a507b1210604d803a906b21fc4718068905f00740d483ff0b7d20b624f8155093120961498656903b03ec162481b808200fc2bc48138346204a40cc5b90ac206a440947e3852a0a5c3f148178b6e08a42df4813844a0722403c6e914d1007e43d801e8fff21bc3ff47f590ce1fd23f9c8830fe51fc643f87f08fdf221c3f747eb90ee1faa3f1c86b0fc51f7e43187de8fb3216c3ec47d790be1f5a3cac8730f29023e42b808e807700ac01d404580560112023c02b008d023e428808e802f005c0474015802a023a009c013011d007e457801e8fff228c00f47f59136007a3f9c8b7003d1fc6459801e8fdf22ec00f47eb9156007a3f1c89f003d1f7e44b801e8fb3223c00f47d79126007a3cac8a7003d0216042801e8107020c00f40418082007a01fc03f003d021e043801e807b00f400f40558f2a01523a6c7950e9901ee3f5807a8f871fac3f14713900e1c4a37dc8070df51dde40e8776801720740054753903a1d4a398c81d0e611ca640e87288aab20bc2aa47c1905e1ffa3dfc82f0fbd1eee41787ba8edf20bc3b74751905e1d42393c82f0e4d1db6416876c8eaf20b43ab472d905a1cb2329c8250ca51ef641a88188f4720d43ec478f906a1e3a3bcc8410ef11e4e42087d684431e8c110477b8f461e4a39ec7a30e791c7e3f7871e815f1fbc05744459026111220cc8130831194e40d86528ef3205c32945558fe215523bbc7f30aa91c963fa8554888b1f0c22247218f82111220cc7bd08311c7e3df8418849b1dec12642218ef2088238bc777044102be39280ae80f71c8403d47138e3e01ea02ac71700a9))) (q (ReplayFast.packedGroup 6 0x1cc632f881f139e1ab42fe86b1068a0d1c54a882110521cec1ac893d1152236455387190e3a23e43a3873118911c2e3858a5a90f700b4018886f0a0e128a385c09d01421c2c2a740af92ca259c608865f1042207c4e7882911be21ec237895516de257428a88dd10f222b414284a9094e03ac1e38c2b129611e40578b3b0f7930ae28384990a8a0ec41404c1192ca24fc32f88290e76207c4e788270f66208451488dd115a0d6442086b10d5a0d1c1a28aa711f62a1425b8bf116e71c6438e87470e62311a235c46b16e62ffe4b3893517fe0cfc50a8c0a96e730cc5b9896515da24ca5b9cc5715da197c40f89cf0d5a2a542fa8c3e88d730cc23549ed94ce13dc62789ed031604bc05b8a26815f11e414280c3024e02ba52cc507093916ce5b988d488df19d452c423b83de07ac11d827088d72f8c237846b18222ffa235c5b3185621fc47188fd03222dbc5f283bf0afe15d412e86210a4611ac2a64c4f89ee311628e85489883118c02a87c8987b13442648127024613844c14221861206c413581fd0b8e08825b7c673136e0ca440345b3850a03fc61588e3008a16cc35888450f0a274c4a68a7705fe26dc5f283bf0afe15d41ee825d08d618822d9cc2b11c222c443e8285187a1ab442288430f0a1e8c3518a8513a6253453b82ff05e20bbc5b789b712ae257c23c85b30996102c1f48a64987b17d42fb881912bd30ae32f8c11903e273c61e4b87875e15fc2b18b23034215ca237c96512ce16d443d88df06722e1c47d819105ae0de419389dd15d211bc2a74b87937e28a44ea8a2b150a1a8c46e8879115a0a146088bd114ca274c4a580c9096a0a840d7847b170e29ea608c5f50c0220644ae4be3850a310462986f112eb25d45f18c11185622c44708933067e3112615c5150cbe20ac3848c2b181630223f4c71312f61fa428d84790df20e74270848c9857145419f8c0898232f8c1428c11116223844998941067e0c04137804316421e6c3cc87970eca1e143c789cf03de07b435182f705ea284435781af0492058c6124c11850a197c4108827103e20a44158a2910221ecc4e7873b0e121a8c4e08a85182228443578c0b0bfe232444c8929096e30aa608c33f119222644948043096e10fc6274be3850a2594456887911ba24c419f83010cbe208440f8a290f1e273c3518a83053e0bdc17a8a110d5e06bc0b180a7026e091403d871312f61bdc3ba874504062cb4094497598b22bb449988671196197c62d881f11e2273c35886ad152a0ce42fa892f12ea03dc1e28c1105960784254852716f125d6339857903c2077c2ed85b91026082c2b28067044e25d45f1850707652bb619f8c0b15da1ac262dc65f13ee208440f88291192226449489cf0e761ac43568347068a17f438987330e96312262cc96518af27dc4984c5390821ba44b58967189b2ffc4a18821104e207c4148a2910221ecc4e7873b189a314c6254c558cf613cc26a854707f60fd41404c538d46220447288b5008612dc542843f189e1abc2ff8c2a98a31d2c0c44c2b8086145425384a9076a03ac1e8810d08c2057c615443f90d210fc1e84c4f8d5629942308629082a2d32626cbff10521cec40f89cf1042250c4b3896b11ca22d41ac88410d621ab41a383450bfa1c4c399874b1892312e47f8aa783222a9a624ca29096e2a14623c18917f531066198c40988b2c841808c278f361e643cb87850f1e273c351873705ee309c17a4c4389e62e7a620cc410d6221144248a170e122ffc374865f164324cc1808b2098830cfc61e8845142e2ffc374865f126530fe40c892e987b1ab42fa8be495af17fc1328ad698770c3c61cc5cf0d0930de11f824903d92b5e56b86ae986b0a3417b48198ce6176c2bf8818986714544bf4a438afe290a618c57d0ac130be150849516d306b45b443b987720f42616c551001530ae607897a8b671fdc3d184d10c9a16ca614c67317c52fce5f981868b1f163c2b04c0195e215f46004bbb8e8a1dd433d89850b7a0fd42ca81ad0546030c24381290ca601d45d3c19f174d2ede14284df0982127417b80bd176d0f9e38a8775061a0a145dd43b7868a0d1c1868285181e2c044d2829f17a22ed438881af017e117c00583b707cd309e50886af035e058c1228c2592f617dc5ef45958ac215942ca83b292ef25dc5404c23950230564bb829e977726945dd8c1498431e1414f4c1f84d6173c3154c1d804a009c1514c1b965e23ea60cc0970c5d301e254849d0162301a60bc1fb0bea17fc10187750e2a2bc446c4c1585f606bc1014c1380862d341e883990771304614b82950fe9303e54286a30df1303619f8c0b86022b6a604cb2f11e1301e24e849917d203841c684d909ae019433d844f080130162eb855e9807159440985bc9803204c2b044458af617942b043e78df21c344bd86f30bfa0f9c2224bff8cbe25aa5fec4610b8a18a25fdc043130e043405f80ec97f3132c20584d097ef010c1e74bf582ee02ea5a5c0bd054206b45a54bf38e261d2a5f8c04308812fbe14b829507fa1fd25f6c1e10af12fae075810a97d3051c05980e097cf1cb40764aff850a2bfa5f2c57f14691c6e142829f05ee0bd406181630e352f865e88be1081e1be25f1c5db0d492bfe1858afe97c31aac5e88629082e1be25efc76f04052f760d782a097b7176c2b24a85850a) (q (ReplayFast.packedGroup 6 0xc341428a810d0a2bfc2e686fb14ca1f8428b84ef14ee2f5a45dc30d050a197c4108827103e27ec514878f1022273c54086851876307414e8c5315fe17042e685c3035e22ec17a82f70d5e2f1c0b18b97182e235245dcaff050a0c3460e86ab18321c341f3876d09822e3241dc2f50b421aba38fc82113f62a041868685082e28a457f8347068a299428b8b8f175d16a64b288dd10f222b418682850e3e16a43c0878b0f1a273c41e82f505ee1abc540824502c613045c98bb88b5325941868515050a0a7c05e85a9129629dc60d471f975a0cfc498830d050a0a7c05e871f129629dc45d471f850a0c3414f80bd0d46237443c88ad0a2a28744aa851716d6306c5408837093e285c1d78661096e24fa1cbc111072e31645768b5f1266232432f881f139e1ac45ec86ac8e03253453b811b823623f21cbc111061a0a1452d83970d62211442187650f0a285c4fd878f15021a1461d82f505ee17342e18139050a0c3460e89a5053e197c0d788e10df21c3437d87c70eda1cac101807500f2099456b8241172e118c0f684e300862c7a1cbc345061a0a145af89c1053e1a8c05e8397108a210c50b89fb0f1e197c540868511c2137c57f85cd0b860f9c2718ba4872f0a141868b5f053e02f41a283470d5a2a541cb88e11676197c380882113f62efa1cbc5fd0bea0a14186829f017a26940d789c117b222c45e88be51082250455388fd019202fc607894d0dee17342308397143a1a1424e89571076137c1f1871e97b317f4351828513820d14186865f1042209c4fd8a0515021a1457f85cd0c4e1c445328bc38eb600cc58c4555871215525b5c4e709d22992380c8e111a2197c2718700967726940d786a311c22cec32f81cf10421d64142830d053e27ec3c78a8115fe2d4a5afc30d050a1e043c5878d139e20f441586b10d5a2a5454086851876197c2fa85fd12be17042e6887d1162238453284e902722f644ab4b3b8126025c470865f139207b258fc1270246033252dc9650dc6252c5d6830d050a0a7c53b80bd117723ec08dc19105ae046a371c30d050a2eb414f80bd0b531274110c4df1785044605782211226243c45d85150dc2224446082850dc6241452d833f0602242c28b85190222242423c85a90f0228a43c689cf0ef21e6417a8c530d5e067c1ae897b0bee09b45ef45a986020a142d4829e91771b8c4828301067e0a1435888450f0a1b8414f80bd14b224242d4c0c9117623b2110c0af050a16a45098ad5116a23944b38935067e0c0411041118dc2141c52c84a9163e04442a44b1f8dc2141c52c84a90a9202c40a680e094b713dc33a85490d3a1a840a78235065d2876279849c92eb25d4547895292eb19cc5b786a109ee21ca2d4c0af0b522b544b38aed1269241e28686a090bf15243f4c54f08960a022d4ca13015d11f64ec849088df1d240c440af850a02bc4898911121e11bc482833f0602287435785f50bee243433985db0b7207ec17a8b6b0cbd11be057890f1222217c46189130dd216a448387e90a2a2c7c48484b10cba207c4e788271022208451489d50dd2224442f885d118623041428b6f08de243448585f70a2e11e435787bd1676030c23e84e517c20c2414f47e99222243c48388410dd2217c4618aa711da12dc32e881f139e2a545b7890c8b5302bc2d489128b67149c2918b568b531ba442f88c316de2f941df857f0aea0974310846b8a46129a057c46b015e2ffc14289748443309c60540af88d621045f180af044231344b54221908216a428a85b310fe238c4a08b1f129a238445888e310fe21f41428b6f08de257c4ab85f70a2e146423c87e9108a210c42388490f0a2d8c329878f102208845ad855317fa299437c8711001625ec09381ff05f91fa623c85190a2e17dc47088b110fa0d6462987190e8e2a9c47e80c909661fa43c487070e76123c4c384e503111fa6259897b0d462d6c60787e916be2ff22d9c8410b6521de07d80e08b67145452d865f103e273c629882114521a8c41387b31022275414288770bee1abc1a38c2b1832315c5fe8c5b0b6613dc33a846f0d4221bc55382ff14ee216a62bc51514b621ac2378c569833026460c4c5b8a2e197c40f89cf18a6208451486a3050a2704414873b13aa0d6462d84b116b61fa437c872f0e922a9c0c48bfb1119316e450897b154e303c47a45b38d460a144e085b3114a251c55384b116b623dc3f48043087d315e14289c1113a233449d89390a2e2d6c23c8aa717c229f44794c2b890621ec28a8a5b163d21de28a8877050a27046158731127a22a446c89490a2e14642588b5b0fd121de2838877013a02842a54877985621dc58f4c53868a313e2ff86ae963f2c7c5338a038bde280a623c8f5187f064416b83788e6330ac4a9887708dd16a6398894111c621fc5b7895f152a212411085a8987b042c3a4883582b606222d4c8e310fe2dbc4af85f7152a211c4088bfd08de255c1428843165a1e8c3c7884511c222c443e8c47106a253423c86530aa630fc61e870d14ca16a4379812705f920d6471887f0a0e296458f85c10bde17c4314883508ba31260a6854e988f238c43f846f12ae2dbc4af88e1116221f422f83e90c52170458f894d08f230f42a98652963f141c58f4c3f850a0c2c09182fb0b521342398c8410e621c2c615cb6f1823176c01780310ac9) (ReplayFast.packedGroup 6 0x27ec3c78a810d0a30ec17a82f709c613ac27685c10b8607ec48586fb0e2a2eec486419f80e616d441f889110ba23041868285150230ec27584ed0df2067c3c28a17053e1224330419f8f22211417b8c531422058c4bd40a9896a0324331898d053d01ce448885d11820c3414280a91222067c03988430483314c3578a110bea17dc4868241106e20c43c2878d05ea0bdc0b1807b0eea2694109c1990426080a120c89110ba230418686850ef61704600890a833f242442e88c1061a0a14358884510861e144fd878f15021a1461d82f505ee137c09c85cd176a1c5426187550ca6067c0d98b3f054502a6448885d118202a43588073137d02a61868285108a210c3c289fb0f1e2a043428c3b05ea0bdc2e681390e2a2ed43aa84c30ca6067c0d9829c80f30cfc4828a13122202a44878515061a0a1403c8241106e1e1414f80c9165e23b2120c515067e0d1c42e88c1150230ec27584ed0df21d2459784a9031223b407584b50192198c510810880f32ecc448885d11820c3454086851876173403c839681532444054890e83cb066c0d9411b90822a9a054cbb311222174460830d15021a1461d8a2b0b9a17f45328079955a263457f40058222046c054824103ca0012039c30d050a27ec3c78a810d0a30ec3bd82f70b9a04e45da400588c60f8c263830d050a01cc25c83e3098e00143c08078800b2a042768c3b09d61c543ba830d0d0a170c27182850f1a273c52d82f518a600141014079861a1a142e089a5035a30c2039c07700e601e428b8b9287c7131c23183e2898f0a144e08a29135e12ee3cc8c0c88c70c344dd857d0dda2324606879b0f321e144fd89a50d0a06b454e43e3861a0a141f18463097320dc418883d0f0a1e344e78709134a1a8c17a82f718a61abc60681af02c617dc10187750c4e01ea231c30d15022ee43bd8bb711410f8e28b8a110e462ee21c4c0c902150796054824103ca1aac19f83450cb60c3414289af0c4e06741c48837107220c43c288110f1a273c53b8b5b134a0a7c35181af01860f8c23186290b9a170c532851707cd118e02d8345068e21a438c8a6507361f5423084ba87c70a141868785053e030c3518b5b09c613ac1f38b6317390e2628a830d15021a1426f84e30b86284c19f892f125a19ec32b8bef09a9079605486ab067e0d141a382410a2a196c1868285135e189c0ce84c708c620dc41c87851022269414f81af017a2874380883b0a2e2f4438c87130e8e1f5439983e3181e2c042e6818903ca0e221f1c5a918110e2602c80bf0dee03b41f1847f021a194c25c838908c210620f2c1e515ed20ee509892c8e031a8c3558aff072e1734336c40f0c51118e19f84c7033a189c4d78515061a2a043428c3b09be17341cb813308c516a6376866c898f284c4954463893a12a40588b2f01c10e5e5da851714c90906054839711ba21e44568241061a0a14231883710621e143c689cf134a0a7c35182f505ee1abc50881af0186058c122871d00f6002c3ba8b6688c70c34540868509d613b44e287151006174c14284630f0a2d8c14f80c31739118e3c88845107509064a588dd10f222b41868285048220dc41887850f1a273c4d2829f0d460bd417b86af142206bc05e80a702c6091438e807b001628743ba89550406131c5b042419296237443c830d15022edc5dc40a9861a0a142d48aed01521ac44228843108e27ec3c7881115021a1461d82f505ee17342e1819d0f0a0a14186829f134a06bc09c8c1d0eca1bec38a86f90e561dd43e3820300ea01e42ff826504822e5c2718b1f0c5e0ede0f6804308c502a62d48345068e2bb418682850c4e26bc0ce80a9106e20c43c2878d0f26273c4d2829f0d461ab454a81af0bfa25ec3b7820305f604dc05386f916a61bdc2738b171791067650988c881530c3434285c30b9a2a0426f8c3b15da26bc3138345050a067453286fb0e2a17f439587750d5a211442188470f0a1e3c4d2829f07ce06bc05e80a909c603341db8ba88c4f284c44c419d868a0d1c1428aff02721e1c3c08a050f1a273c17d86ad0bfa189c0ce82030eea1dc45e1807a833b06bc0ce81e88b530c3414288ad10f223741cb86b1108a210c4fd878f15021a145e982f505ee04e420b871510061c443c2830d050a269414f85d3035e029c2d1800b166e2d8c5da4397867e284c498411b82220e5c38085a911762384458887d061a0a1408d85170a321dec41b88310f0a1e344e789a50d460bd462986af035e30923bdc5190a2e0c341428a811876130427384e905ee1be43bd897b1092314a08dc5a911762384458887d061a0a144ab811b106e20c43c28a5b053e253405e8a1c823716a445d88e1116221f418682851772296c3cb878116420a7c53b80bd0235296e18682850f1a273c17b8c531422058c5ca47018b5222ec47088b110fa0c3414287010f021e2c3c6883d15021a1461d85cd0b86296c4ab851716d5296e4af84df067e24cc1a288e110fe21f428a867b14b613b4386876d144e129c26a84d901f60e44090803d05f606541014a5b8cf625345d284d918862fa40c88c548e0322ec19f89330d5623844588515061a0a1414f80bd14b620e44088ad70a2e2f4438088e110fa2cbc47e849f181e0ebc2e6894108c218a256bc285053e02f419f893312ae28743804a5b8d462384458887d0a2a)))) (q (q (ReplayFast.packedGroup 6 0x3074351829f035a06bc05f824106122d1c377870b1416142403c4309929a23444508939096e010c3308821104e207c38f89fb0f66273c3568a8114622fc45b542418dde1c2c1a3833908ea0e844a688d111422d1c2e085d7141601e41208685129213e40c784df106e20c44a3854d0ca61e4c4e785150aa21324356843d11ad090645088d10dde1c2c19c85c10bae282c03c8685129213e40c78831128e15344e7847f0a2a1bdc356860117a1002603989ab001108b61d88ac6823f02640498ba28223145c3564009867e0ce403982850012044443f88e312d624cc372811f05fe277428584730bd615142a7851506de064432088fd0bea1c1453b411f91c60f7a088c33f06720a1408882ff01520904473893511fe1bbc01dc19105ae0df4116833702ae054c2a7811f08ea00ea178c4730a9d09c61188b468483179414282ff0481044619f8339050a044405483e3050a1794120c9bf14520a740cfc1ad168d044619f834706720a141858111116a22041f184b501921984410882914521cec15081af033e137c120419f819212d45b68a7b08f6067a120c339067e0f8c0648285054206b449a88e711062d1c03cc6ef1416063c03c41118dca1c2c08889bf0dca179435384df136e0bc4184830b067e0ce41428a290f462704120827108f2145c26783f1119222641f0892e87e30ce41efc57b0dca1794353885715d209ec1bd85430c8909c627b86e5125a21cc47b8ae9032209ec1bd42419452275425a80c9185d044632f86e505e20cfc19c88210f460fc426f84f704821794088424188f2132a088c92d10e61102004c33f067201cc004887f11c625ac4a689330dca141c5008655093a04444ee832908e6153c1b6819110ee0b12088c6e50d4e04445114009867e01cc00485150482253c469886f12561b945338a23100e09c434b89dd08e61512138c6e5067e24ac43788d306721a9c574827b06f6150c5664241850a090420c865f11ca22d428a833f068a0d1c1428821105228a439d829f017a28744ac85170e261ccc3a58b2f093e23fc1d78a851286062425b8bfa84830cfc1a2834706720c2c18482ff0482145431183df11ca239c1f180ff008a0e844a18043096e197c413881f105228143d989cf0e7610fc389807b0e961dfc0c48271021e0a6c44f43df8dca141c43d8a590e16152452086a6801301cc142800911ca2344372850708320bfc1f84009867e0ce4039800907be253c469886f12561b942f28441064e0ca44ee8ae9100e11cc32a854f06da0dbc1618a3f0ad61902220c6e50d4e2ba413d837b0a86291c32043df867e0ce4039828507be106444189350dde110447f819105ae0df411683370a122eaa220c8e7116a0cfc1a2834701fe01141d08943008612dc32f8821104e207c4148a290f66273c39d8a850d5a11045b944198a0e127405e89c7053d0f7e19f833907be0f8c283841887c724d447f86ef187d0f7e32f80ff067e0a144108827103e28a43d989cf053e1ab405e85f514b2220c4738935008a1bbc1d0849d093e250c2848505072a010c25b83d314162cac03443a188ea0f7a004c33f06720a1417f82410742166c00443e187ca29921d0c9c7138109064278889116a228444c86e50a0e1a9c511849d0223053403cc37b0c6e153a004c65f06720cfc17f800907c6211435687db05e20c241858285104228a403c811117a229943938bf9090211fc0668bdd0ded04462fa8601087a133426f82410792210420c83e080f320845148339067e0bfc00483e3108a1ab414283a100f2118c08884191695118e1a283470dfe20245aa86ac87c7253c47a892b0dca30fa1d0c6ad05fe180419f846307420f241f1884107c3312c49a40098012197a1d0c46300f20e82004c8450d5a1fe43ed82ef05e20c241858345068e188c410882914521cec00483e114ca1bfc4048bf90c9a18141f285b1082e13321f0c8450d5a17d43ed82f105fe0cfc1a38601087a1344266848108fe137c23380bd093a253c4a486e50ce617641f0446786160a1415081af0dee067c25b8241129e252440c8938848312243728b87115d0026356830906160cfc1a2834708c609045e88a650dfe1c4c3d287bb0f7e1f043e487330e9613c40c484b9067e118c03c86ad06120bfc1a38623050a002425b83a18742106637283f18bca1a9a1d0c9591886250a004c82110521cec41389870212119c076800901560e843de83f10b3e169420c43f18ba20fc420c4241867e118c12084b9817a0442231c94f1256251c372851d13d9090630085f505fe0cfc3118463048212dc1f18489970e250a1f1c6e50e1625d459a4241887a10e430088270f66208419f8347050a2fc41f182410f79118e4a788d312561b9439843e380f2118a120c82114520a1415081af104e0c24185824100121c943bb87a90f861c5440083a107c509064108a29050a0a840d788290e760c2c0cf85550481118e4108a2910521cec4138309061612641ca8241015604240c487490f7e1f0460783e389e20f8a120c821145220a439d882706120c2c12084f1033e1f0460783e38ba210620cfc72f0e92067a120c7dd0fca1cb43a6819f81da06240844111893a01e628384f312b101ce0888005121e01e444888c1061a0a14039819f12220f8c12086b087c7120c42e88c1061a0a1442288430f0a) (q (ReplayFast.packedGroup 6 0x221a00fc01f006200bc2b285c110662ab200fc02f0062158c2bf886b0022003c006857b0aca1b8c3eb8021005a0bfc15987df003e1fac6088554803f003c0068011004200b401782ff05661f7c2e0801f00be01842ce85f300561994413881f1052204450289cf0e760c043fa86d50c56098c374829b06720d344cb888685370bfc0108011001e003461f837b0fb20604021810f021a0a6c07581eb03960b2a36ac5f50bee221c1a686710daa1b2237fc34d0d911b8e018802f13cd10d61e7843508c91b7e1cc89828cc7138c34345838dbe160a329c47909c6123a189c313053a193610b835c8c5f1d4c0d9462789621982302c1b11735169618a8b588b3f17dc35745678d6228443f64541832e260a25fc73b0f3d0c7660a8684815f180438c408f863a30e202ec011001e00343ef80af110d00ae258887a80430044007800d09961fc414787df097e1954141805f00ba2b1443786050056008435082ff065e023c2b384bf051e017c02e86550c0a00ac01086a10b4a0cba015c28f097e195402f805d005a00ac2cf885b154e03dc254832f023215043504605805a00ac302885b01ee294c2544021958a21bc007800d00220a3c3ef84bf0da61ba4443802110cd1816562886f0022003c00684cb0fe20a3c3ef84bf0b3e032433289e10022003c00684df09ee1e542e8c479091d04f61b0813d06b916d63698ad8892b0f2c24a44bf8022003c00687f30022003c00684cb0fe212fc41b8a170cca2ab42cf888710b613c62928b2e897f12fc342830d09e1023e008800f001a132c3f886550cb2221c36a8a55069a14d429986c90c3e023a2d4c6e90d41167e008800f001a132c3f88031005a12d42cf45a580562a9a164c1d506920b222d0c541023112fe018802f097d008618080208b3f127c3ff456b903e273c565456781521f622aac30d0fe50e6e0c8837e80430cfc008800f001a132c3f886590506215442780210cc2208440f882b13aa28a43c789cf0e120a7c14e8b5b05ea0bdc4cb86b114220d740618199042e09140b1871b09820e6a172c6ed05c913c61478862899b09bc0f444cb8afa215a1d0c6550a4a0e82264cba10541131e2ec85b6897f17042b244b988a2136a244c5df0bba01a2240c0dd055d11ee195832d00d1119e34f869d06560cb44d144638d3e1a742b0815713bd11063e88490887b127c4a844198c52203c32f43f1838a15821f3c26f0c5d0f8e342868306360c642078c4082e305c40c943df85a60b0a1d0ca61094d0e5e18684e3068b0a7c4ec848e866f14cc30e86ce86631b74581424182d225ea080c0bf05120a7a07fc49d093e055c50440ab9146267a03cc507143100ee00a80170079002603980090cfe01e419886ef0e160ce405580ff007623f207fc07300122ecc5d6830d072d02ae03980090cfe01e419886ef0e160c3414280ff008a040405480c914ee1e243c5873b107a2a0405584df09c625044ab84b3130e0604622410180e6002433f807906621bbc385830d050a04044a68241106e1e144d2829f035a02f443f849d0a122d22120c241129909c60cf89a4820301cc004867f00f20cc4377870b061a0a1408083a1096e21ac49c8241106e1e145a189a50a1206b45a44241861a19fc540868509be170424e815304e20cda080c0730dde1c2c07f8045176602ae186807315021a1426f85c1048101e603c833f067201cc1ef80ab12661bbc08040ab80120cfc19c807307c60d1449486ef01550d161868345068e0a1455684b11042209c4d88bd513f628a43c787b315021a1460e829f09c613ac243848b0f7a047c5cb83e70b460bea1f1c009067e0d141a383e3178a219444c88c917210f8e0048bb300e61bbc3858475061a2a0434284df0b82153c0c8804504810f7e03c848300120c3419f833900e60a1407f80a9019229dc47189330f121e2c02286ef0e7620f4540868509be138c2e0895704822504259898707be06041bd854f0a9209dc23684730c72148400b83b30acd0f76303857287430c341d0866080f30024186833f00e601e44998aad074320844fd8a29072f1a144d285c1033d08861428b4080f301cc3778009067201e462386e3020330fc47e40ab987e23ca03cc00900f200b4018887f10de0884251407980e61bbc38580ff008a002418680790f1620f44158a810d0a137c2e082410156253449c84b70cc102ae03986ef0e1603fc022800900f21e2c41e8a8109be0c3434285c1048220ac3c089cf0c460a1405587790742010c24e849917d20f74556887d116223844ab84e90202105c38a839710061ab42cf85d287bf010c3c4873b130e042c0c080eb06f62aec13d81c8874303fc1168b470af6204c2af83a9093a2fa41d040ab80121e2c41e8a8109be01cc24e849907520ec42bd80aa87bb14741ee846d0a8902ae07f8be9017a0024186878b107a1a142e08a8109be1e2439d8781139e1e3419f834700e60a145a38813074202ac25b83df07c311b452843df8b82137c1ee83ff12ae12fc26186ad05f617d42d085bb12bd0f7628e830986121362055c043130e042c09f818901562f9c3a343a18cfe1f8c32b8a4906120ffc33e86070b750c2628e867b0f9a135a120c6ef0e1611d42c883dd0a9e191431d8b4708ae062c13b827b002a072203cc0730dde1c2c07f804500120c3419c8285134a) (ReplayFast.packedGroup 6 0x1e5200ac0490029004e0248012802f012400b48ab809222aa3c9c0490f251e2e024878a8eff01243bf4a09809229723bbc0490eed1cce02487328e63012439845038092140a4ccc04913311cbe024872e808b012402240478092011a4cac049132901a602480688bc701242f14a038ce219d44ad41f3809207cc4d7804694030b6c58e49ed84660aca4f3c45508b22a4a4f1c0490f2617ca4f0c049038a0fc42b1842b0fb110962a4854d084a0a024efc23102ae0cd2461c049058e15d4461857293bb2bd431449c789ba273426a814b829602da4e2c0490a0a1424034420b8b7a16dc12c820a937f095c10547c380921f0c34e49b580920ebc5cf855f0ac620b4216823300d126c6227839107fd26be2c689b4935b03ec16549a38372226a4cfc61f0d9d02de0b980b688b70f1c236845a933b05340c9498d8b86247a4c1c57b0ae50eee1dd84a692ef0c64136835c92eb1d4c0da48ed83221532475c0490c7a18ec13d84730efe1cc435348e7902218aa111c22304fd238e0ea8a6c8f63010c3d841f783a607da46fc1e10ae5235e22a888291a7107c20048cf89ba13540a5812e816f02dc09748cb8092004c01d48c783aa0b0a461c179132922fe12e87a0917703f425447a180921e82004c299001100160f18004872f11e41cb40738d5201ca457c6590c4d20be32a882e903b0a5c40e400983c60022447c4b3182500163548004872f0a141cb4073853201ca444c6590d5908b62f3822c8f7f183c3df424181320902443c67b16190b2616a82c8842b08545d3425584aa2e0238fc1a30e3d0ef61de87238092004c00b80150e45220e0248a2e8f4300543d0486383921592429c73d0fa520ee166834d05851dee00c81bf0ef520062c983f08edf17d42b8470b851e03dc16882c68d670064070431d861a0c722cdc30d14ed10260e282e105590f7e0e589e284930e342bc42198c162932050c3bf0b0a2c6a04ec01b01c1026e10c821f06c5024614783de810315ac32f40578bb21a72024c40911a601244678057173d01f609f835e80930124471807d00ae028404e85470a2a026c0408845153e024204dc6590123218c47540818092166c471404980fa1c2c36b88eb067e027402b80a10a8e145437588df1002239c183804916ca230c021826f06ba1e6c3cc87970eca1e3c4e781ed03de1ac435982490c9617dc58c82f50eb21dbc109407d8e16026c46586ed11c601f425b8aa7117d01fe27484e70df101f638588cb0dba23ac37788df0dda238c32c8783103e273c04e80570142151c28a86ad0d6217fc2fe807d00fe020441d88b3104227ec1a3880111ce1c2c46586dd11d61bbc46f88890122214c434c71918762dac3ea440990d2232c554840890ff0c6c43dc4ed0d0d21ce384836290df13ac1ce848c90d3218c475886f11c61964050809d00ae151c28a8869153d21be55e840890d3210c4fd886890d70b7c3374869813a015c05085471002239c03f807d01021474459886789c6281a431c0a1013a015c42ec5250a8d216e2fa8996854b032415246618086079a204c8bf1002239c050809d00fe01f404080570812238c38585470dda147446588b30cc212cc55788ce8cc3198446388578afa000a330c4e3019229e451d8652881322fc25a80571002239c44480a1013a024403f807d10a602042a385150a4a147447588b30cb2138c23c84090cc10d9e1b3868490670c1c3424443886e110c314480181420274561870b0dc21b4c4718801106521562fb8aca909f0ff426a47038e062112424c58112e120fe55b835c90671ba446588eb067e20ca41dc0a1013a14742a3483391d620c65d886590d61206e15880b10ef5206610c835c90131b4c350480783060d7a401c0eb1779200628a85468fff20e434147f9862e0c72132c265039a07b208ec2d102391fd61438bdc8fd7037424e45558cee15523f1c70906b91f760aa84770fb7006c07147d985620ab40a9823500d11f5e11e8c4e8fab1a0c34385cd06221c323e8c42d02ae01a223fc47f1665116e306852308b51f0e33985e3065a1a823e0c4750a891efe2c381d70ae51eee3578a11005608fc4bd44b980aa20142e9446789721362006c00d08cd02ae00680aa88f7003423d45b3801a16ca01dc00d00751ea60068a02891300342444463801a118a07fc00d01fd1e960068b788f4300345ab479f801a2dea3cac00d14c50216006808481070034041403d801a00f2043c00d010d00fe006803e808300340204793801a2baa3c5c00d14151dfe0068ae88ef700345714777801a288a399c00d100d1cc600689dc8a070034281472f801a2672034c00d00d1178e00685e28e4f10741ff4725801a223a362c6c5095d1c8e006881a8e3f0894105471b8caa0aba120c43704811b8e00686e28e0b1b4c3d047018302152a371c6e916dd1b564f0849086630d3419846d192ee26922aac6150d91132e36886c8886b010c21a8b4c8537161c51c406181fa0b2a02fc0eb13590176236863a806321a4232402f8ce21b44365402d83b20b1a015c15d02be1ac2010c0f7144d003600684cb10fd007e137831715ed0046342800f93f61e62006c031005e15942b1857b0dc6196c010802d0cae003433f86710d2a221c159865900b90036018802f0aca158c2bd802100be00440078061001a1fcc2f9801f14be))) (q (ReplayFast.packedGroup 6 0x137c17f830d0b5225ba074c3590cb2045c07b890101d224540c6c1d905aa29fc2c088c2822f0d6432c864d122a03a448082d7032a0b1a074c0ed0cb2249c47488850c96192406484b50cca208441489d514521cec247849114ee2a8c209814304361c4437c87a70e9203a44a28a21106a261a074c3c9077e15fc1cf8a9107021fba00dc659117223a40768927110a192c32480a301f60a5c32689150036240402280c9096a199441089d51452123c2488a7715461fd42098143072a086c38686f3073225141df857f07b5006e07d82970c9a1a3c05d801b00322df416b80f3108210cc08b879f0319039e1e28b7f13d61fba072c65901da192c07386e912de03a407282c981ee2df455384a909562104291852705922c5a074c951124e134448084b50cca2084514859a81cf039c00c80fb052e134432680e900c605340a9868f013e0dec1a5801315c6148c590468f852e07841a489ac81cf039407380f716fa064403281550fd212a2326c2d50059134614b80fb16fa0b5c553802d108110ce5bf82c701f61fba1f7c83502150e165f582ca83e725fc22583d8832b291c34740ed8cb20a3c5258a671202065428a81f311260ed41e384a5078a0efc3928a33128a2454580833902fa2c7c49b851d0cb2256c02184b7014622e447488850d322084413882910561e3c3d18a050f661cec38483cf07a219342068385017602f406b8a21021e25440c2839901d90e16206864b0c92048409882fd09a204cc1c284330e1a0ccc379820107dd2c062528b3a9127196453381f3032a0a3c59a88930fde2cdc4d6489394ce196459a8195149624041478b3f02f62d044a28b011196114422c88930af215c415d8a690ab6206a580cabd122a010c25b80eb11d22214147823903c20b0c2bc82cd0bea2c04586893712d2258c1378699104e20a44088a050e762ff43158b19021a171c3ab81850e192d060ca8b3f02f6148c00b81e10afe15d259fc1f3166a065459dc28f05962cde0f085b2966b06540be8b350a46220a59ac65914ce06540f98b2b0af12cce07d84aa965705f422c825f0e5b004c00b87ee83e7077c0ca828f03e60f1c25282cb02fa005412b843d837e06aa0f9c1df051e15e422c81e7157605ec46581bf1135079e22c817d04be00520caca670cb2129c1df8945149624040f383c70e5a07cc48a8195163e24dc1da8339179a10f20f9c1df059e28cc0db8179119609440f9443d896e1994415870910521cec41387b3140a22e447488850532010c51083cf07a2043405e8395081a0614326870d0df61cac59580c108792cae3798399019d1936326826903dd1cb632c8a67094e0f143f780fb095115060c28b8881db010c076835d03da227c10d854081db09bc134870d00aa1cb43e480ed00ee1192590c0fb095d2c7e1a58883051e0b341a488cb058d2c5e00a8ae28d1f077c3f741e7851e195c32c8a4b14ce240455e8915051e22ec34784a7078e0f141df856f128a0b2c4d682c300861a6458088cb0fde0b344138969113624dc50281ad03cd2c3630c861711952c06306860f11951a3e32c8a671496240455e8915051e2c0416582c30af215cc07582cd076a0efc4a28043096e196c332882710521ecc39d83d1021a11740c085470a9a1a3c2bd86f0960322ec0f087a5094d299e5808a66960b1d4c3884b0181fa14d42544af5940a07b2577c53501fa15bc2574aed8c161b6c3664ae987fa082a3f1c7e310792af614782cf15dd299e55e835314ce149456b8ae895d709bc57b4ae9895a2b8e1e283c70026010256bc1df002a18745874acd895e0f1c3914ac583c21e8430e8b0491cf209c2e188e6957b0a3c53382cb157a0784561c5330f412af61478a6705962ade0f087a5095d186e33b861b0d9d231e14782cf118d299e07d8a4b051e294453385730af20f141e383bf094a00f44658a0b06a6267c1668671037e15ec0d58205066a0acc557caaf02aa27140714aaf94f6038c554c069153b0ec424c4a7b80ca053453d4335866a01940a7815714f70a042a34a6781f6078401d87a514cd288602186651442042a533c533094d298e02189bd937a1992530c22b013d292e07b8a4a94bb271424e4a5b83c20d4c1614a518c3a187c4654a4b94a2292c168828f058e0b140f081df06aa00fc4418a55878622aa529c1c70fb21592455c8ab095d2946168828f01de0b1c1628a4b149b0d5444183530f4a14cc2574a4b85a20a3c58e870b01ee07840ec81df148e00fc0688b7d017621040ba81170f3e0d5c0c6c18d0261291e07b8a41878a12aa51dc24f013d02be30180ae946303641574a2f851e1c2c07b8b1d01e6292c441432386460c840344a2d86ba28b414e48098a0e19c44044a238ce21b4c58141718a9e05c42a244a38f52155c0a984a294170d4c0f0899f0caa0b0a434c6a10d3a17ac23d407f8cb2208440f89fb139e314c03f88690bfa145c4444869868e21a203fc81f139e314c41089fb18761ac450885190e3225ec03f87d48413082400a48198a0e1c121dec57f07791f461f2870e843f087c40c464d84361932024c0490fa11f6602487d88dc70124371400d80920032055c049015511ee024847a8b6701242d9403b809200ea3d4c0490f5112260248488874301241d044638092118a07fc04901fd1e9602487a48f3f01243cf47958092) (q (ReplayFast.packedGroup 6 0x442c425b92c6170c4b440b981161f3445b4085817208341ab808d0f9a135c56e808484930a1418082f6810b0d5c12d825f0492021205cc679041a195c26c84d501721f341c7808694630a3c158430981160c224f5c4d7106a12724f3c7cd089e129a4d7c17d0a5a224e00b80130e49221e3738640906b02cc41a4467927a12c44a44237837608da106c20d11260c2400a825704be220c2ad8af108cd0c260be81750611119e00c8897110e119a4bcc5c30de9224e106857f1125241e12f82570b7123ce3778640917720cc49b4893803a0ecc2ad8065083a224c45bc17d02ea135a449c0151106224c12b88978caa06aa449c019025e136a443c8350939213e14a87ad01be06ec0344835828e04ba106c55b04191fd660384a6841b0a54046808b0032221c0ef81ab13ce0834031812f09ae1fa6227845315251d76142875c8dab1b5432e47ad86461e8616682ac8f270b8c2404791881e2ed2399c6ef11d91cb633d884e8def1ba4483873285e31bbc17846c5865617b434f446788ce1f3426d46c389fa2a3c34e85db0f5205240a9846709b61f3425041f780d20c8c51841b7836e07da360c42305010a3614687788d1f185434746bf8cae0a4414980408d7316040dc899a8d6f0a4c14881f28d1f19dc3674659824622da326c3c7094d16a629a8ac28b372754246456f852e0a54392453786aa14ac36740ed8afe26d200dc01b057e1954076819509a60d4c1aa86c10a672b3456b82c1073d134e36681b105962bbc55b41958a6a14cc36186bf09961c8a076c01b01da065415f86550cb61ae435b853709a6078450582cb01ee1b74176453780360afc35b88ba89a7006c15f86b715ae134657184a6899714d4299843303c2132c14a81f30af1132e0f082cb01ce129444b4433852e004c0f089ac857f149421982bf07b510ce00c8b2108660d4c1aa8ae288672c8414b86cf0ade26b215fc2bf0d9e06c455d81f3095d0afe1a983550d762b5c5718723010e0afc20dc2c10af10f6e36586c706aa06c44ca84ac87b30a54041421b8ce2184c26541198a5216d208bc1d9022e00ec10d811881c3271424e8a7b01c104660ec8119022f0a5c14a8116873f00ec07383530d820e7a1e4c61f0773160451c439f95c615e215fca55002d0af62c683bf12e1065600d819503b20a5401d821b95ae187c2c08572832b006c0ca8297022f045c0f9c3c50081045e0ec8579022e06c607e8a50832b076400d81198076039c1a98ae30af2294436241178a4a12ba073c03b059626b45288b450079018625a84b111e500ee1aa80608037039c07e801b03c21e9423587a08037039c32c80f71202006c076865b023225141df89af094e15e40ca82ed007612d4161811712a10466073865901f603dc48080fd01da249c00d89370cb612dc08c8195078e0f144658b7f0fde0b0c1768581134615ca0cac65901da249c00d893701ce046407b89010c9619944108a29032a045c4a8830114ed065607380f7003603b432d82c310920bb208cc0fb01fa0af4332882114520464253803b0af104661e383c503621fba073c0ed0cb2249c00d8937095612a41e283bf16fe251407382c705960ce401d811914521e64410869912020b6c48a8573181615ec4b441198cb212a425583c516fe039c165817d06720b1c1df8945078e03b4493801b126e192c0d887ef032a1e443c78301142e1e6414f835f017a060408c86991201046616d8841023106c600a8257165206aa0cac3390c960c0414f897905ed039e25480bf83c2077c2d9403b83ce2caa00dc01b007602fc0f081df01ce29243d080fd01c9039e2bd801a81cb16cc25740bf803600ec32c80bf052a15e4306860f0e5a03f429384ae817f00ec32c80bf01ca039c396860f0af1039e01d860d0af103962bc860d0c1e005205fc0fd06960b2a01dc659078e0f145bf80c514fe245405f82cb135a03f401d87ef0af629ba062c3c701cd02fe32c83bf128a0f145bf83b5039607843d2856d01e6240425b86990086298c41381ad0f662e141e7401b81da196400d801901f60a5c34789a70c9a251448a8b33076a2b8c079834b12020b2c25b8699008615b441387b3164a0f3a00dc01b0cb2039405f80c5022f19645bf83c5057e129c0758659078a15d42c08901008a045c1d283d90a6e126208bc915128a12dc51080e987522cc2062c659017e29045bf40bf81d212ac07480ed0cb2249c00d80e5120225a445c88e9110a03ac07e81170fde0e040ca81cb03c207643d08915008a10c40f98945096e288434c804314c6031405f8827035e06c437986f70f661c343d684610771065607e80eb01ca24042bc8b0d032a011410d897f074a07cc1ec839308361474201421b922a251425b8a21075229a405e86570942107c2698453080506562c08574822f196407e80e90036039448081df1522160432c8579161a258c0758117113600ec22c84a6822f19642bf891512d2251425b8a210d3206f42ad80bd104212844fd84df0f262b044b740e98cb2006c0728901076a0f1c1e283bf0fde25140ef84b70cca209c3d980e714da0b2c48a80eb0086288455c83ce81cf0d2c1a489950e45039607b84ab05ae039a00dc65912a2039400d80e916fe0f1408b89731201045e32c865512a203b4493864b0c92032425a866510422754514848f14ee) (ReplayFast.packedGroup 6 0x171c135862a89bb0c0c37c444f889e13724f6c8270cbd234e02489ec816b02d4392444f889e0e444694b95837e15925c9c5c306cd2c8657386a492ef247c4908afd12491fa60e38b4e801f30ec007897682a7054c3f448d9837a15823f4c7a900d21a9411885608f9b0c8c46c452f8a5e19e404683c716421fa2119cb810f9a157c2f98232967f259c4898a9912692ba62ab80848297052c20088d300ca02da467c2950cad1fa64678b3f0fd22ba25c8c301050a28b25c7c3530d9d2e361d48b229717266c59181c900ce0eca5c4c6190b7d162e174858a94df29bc00a4b8588aa11642b8425384a6093c2b94575970a252a1e1c3c3072512b645f8883132a15ca020c25f0c4100fe01f80410ae9005e00b801509592e1e2ba857104ba18825c2c5f7129122fe2ba88bf0ae12e06229844f0ae12dfe2b984570ae92dee224854c846708cc2af842100d12de6015835e8467158c119855e91b3071c15942a381920a8a387c87511522364387427581ee0b7c5bc8b1c83f309d40ea81f88c77191431d825304fd232e07e88ca91a7137446984d883a303dc0e84b7991060b1a2f3c5e7075917ce03280630be52d6e03181c70e5d29f62b280850ac1099e133862a94f7176c4b14a6b94ee2402531c487053d2886061829e938f032c24747d598761f52265c353099526b625b8a2090d319e44e347c38ce61f0a3cac29713591b0e36187948d8b1b94362877f10d11bde37486f714d61cc21f1c09907c51eee04b87ba80131aa4004425980360962265c61f0995106600d84188f9712dc531415582aa29ea002c29900091a6e00d87ca89471a6c25146b9803a1ae2517c2d1145d189e00d8626938f14bc4e348eb8dde23aa18ec285063902a600d80a88bdb006c53e40ab8bda02aa536c28514d9015e339805693c710b44f143a18dba0e823d2c1e10f492a9600d8aa48cbb006c32e465f8036197a373c6e716b51b0e33a86c28fbb125c3ee4727871e1c9a024c23500912dd604a809706c52dce2ed85608407029c101412d8bb6157c09685608a0719d42ed85030ac129563b588148e3f06fc4cd412d9472038e096871f0b7902ce059814701c527ae4f58a548ef70a443bd49dd93ba1a0a5b7c22b04620dea5b6ca27029713540a584dc96d7071c2b24b678f521a942b28231065d1eb60e287ac810f115c2298393010d2616112898496cb20cc4984b63869e1b325b0c3530d912d7e0c7854a96730834342428d96720a343794b5b8bda2d6619386a6803300640714b57953e245a574c08708010e6e33d801d15d10bae175839a96ab11ec3504237840e08da238c095012e0d82217c471085d2d4e23d86a4847b2dd44cb823d048e07a203ec82b0e1220844fd831b00fa1a1a43dc31f10f505ae0b581450325018603088f5096e24e258fcb1f0589294e0338a528a072d4c0e3850318512d4e11885db037e11ec1fa820a96972b2c4954b4589da13ac3864aeb860e2baa077c0ef0079262e51489fb0dea26942e0898a82cf059c5a24b49861a0a1417a4b4582be0432308c6110c8107de17181f691db13d44764b4189e6126259fc3f7002d2cee2a1837a895b0104256488788b21882042c0850a3a221a59bc78514ed2cd620b8684937f184c36d89be96670c5c57e4b3183c20b0a042c57d010927ae140808b089627aa042c0850afe13cc23b4b2b841a1a1a594c6870d062b842e18a0712612c9658c8043030d2c5e28e84d4962315bc32b4b019596245a089c2c302260b2a4f3c33f125114c609f8362810b14c404289e71601272e4e58b4c93cf14744f389ea960315fc1d980651472147426b80b709512b762e1862a95af26742a44acd91f6170c47c4ac380e6248255cc073123d26364c689208a63021404587cd0a62135c0b9c173144d2a3e4b7893704b620ca042c57b01091fc657f8a808fbf036c52e4085810a19ec2c08ad30cae0a5414b87df00361fc23efcb7f052a0a5c03987de90e70bd40b081288dab09bc439882a84070bec17b82430405021636a80850a5e1a3a36ac0850cf22a3a12cc6d502821f2a096c5b704b216f2041c12d01050f6614b83d8951f14bc3678a8f09a907060e082ac951f114c3e64a7f8caa06ec0d58227056528ae00d8a2a94db0c3417d4a69895602c6058872494cf0784165479f83c21e7a52ac4d70a8e05ac4f54a4b867e24d24e6c33f125d26fe13b8640935f24bc2e18930920f05e446548ed89f201a2042c51d010a221e1c684a690872544039891a8fe7220c2bc47ad859e28c2042c7ad09e602123d6c0850afe11da396c28f0f590f5e36e88ec86130b44518417582f205d40418297017508361868307122d04be16682ae815709ec443408587ae0ea41068309010a156c1d8851d0cf6241c19c84d909aa299c090812f07f6018c0a489bf0d4a2bc43f985f50e5a0d5c3f780ab17961d743c78843132e15f43f8472d94ce00f44e643d7810a19ec483820d135e021433d8907041a1cb452583d714aa299c256c03d0959299e33d8b11002529560ba84d8949728e452583b2939b01044e64a4b80ce082a4bcc95f12d625944bc892281570a3c16680ab0559021628e8084948301cc49240b99716249a042c085041a0d2405c4a39883a0e3c1d940b98172134245bc96d00e6248a042c51d01092166147881b058d021605c80848003))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe44b341f3878a038422c801b12ca0e542be899b035a03844a58459127e12cc00d89650c9619240018921019211f455140e1803625942be80e083cf07cc2528aba81c3038407d84ab095211540d385270865069e0be84ac81c314d40d381f303be15cc07081e70951038600d89650a6a069c0f981df0ae60a5433782df0006116407e84a5161a115c0de80e088b3006c4b282538b12116451a41f584a607d2469c3c50ae1226e0d6899a912f022c0c585270849079e0f38aba912705bc212486f8a8213944c487348fa30fa43e8421b8a161cc2017c98f005e2bbc5d640bb81761c92017c21b08a200ba364c6c902fa2b6242ac285124d165e2cb89508f3f2ebc34e44598b120efc4bf8459034d179e147870b01ee03cc3cf45918b22179a3f7c34d0fde114457647ef8a4a295a362c6710d891f660c8854e8f87243c42a890c8f2b24fc49e89e70b3d1c9e2838a8a8e3f204457946bf864a1a8637486a686af15fc5c341c383860d5a31dc6730cad17c61e286be8bc3007438f459d81c62e04393427f93261982096c673025908ae115827e8b2b0a44149c2930e4913f627e832b065a1ea40ab44fd8ce21b4c229441f8dca1dfc31d86a708e611ea0abc77f0e09003633985db0f8626dc0068157083d114e34f86a10be21dfa228c52908a10ba617489f0885309bc183833f141a19821c7c37906fe094404f43578ce6176c4db869d02ae01a4118838f0b29070e33985e10d3a2644214889282a70a142ce81530b8229ec2ef896f061a1bd441b87850f29054e0e182990abe0ec41ab896f0ce6114c27e8b3d02a630a21abc561035a1f6448086d109be127406d80d306ad1f661868561035a070c48a8669136a2514142829d0f0e2814288c6eb0dda25a4330893683871f642af856107620ea40d681c3037201a439280d5093a137c28886d112dd1f662ce85c114f6177c4b786f5106e1e144b7830d050a1e5614f80bd14b9114e2af856101c6204c067c72708a616e2052c10d021e029406746df8c2e2c3a152c317054914d61e38b85094d0d5e24c8b99076212245a287ee811b022c046835688a314d400a439f810e12745cc839381aa1c92130c5630ac210ac3ec40c188f212cc329848d10de031c06086de84531bbc5af41dd802a0774104861904c1089e1e282078f2a129a0d3c4ab1346129a042cbd7010a03e6116857b16b6018c034408597ae2b4c0318655010e071c042867b169e0ea40d380d701f22ad20d3c725040e234a043c9c5155102161148bd7010e15fc5698655038e159404283a9034e296415882b30cfa089c4f282bb112e0e7a0d3c0670caa2f5c06b84970e4a234c0d3820507260f1c1408403802a149c254816d82da151a1c9c4a70af21494443422997ae021c56986550aae156444d84991682035c4f1842d0452234c39281f30726129c228840291a7077c0d5408797ae03b4569865500c61884244889b01ae021c29289e5094e07cc1e381bf155e158c03384970502151c2a2816d0dba064a44dc49d11a6278a310c5610abe071c1d88068810f2f5c5698655010e1c940df845703be15ca22bc89b110e188422b84a6810f00741d4808697af01845eb84ab094e05ec2bf85b3970a22fa0ebc1d70b652f5e1df806180c223f44a684b3128119ae376866a962f19ec58b4bd58c2e2f4630c8014810f07cc2b88087170d2a860f985791542220a5e5c0f714650bae034827905d52f262b98b7f0c412f1e17083d8954305f45504bc58bee25920e0c28f038210ac56741c185c2228c19181c087bb07642c383dc97872544271895a8c1f253427189568c1b183c3068014881f103c15b4bbd85a22c7228fc51f106d2eee5c289a29773182c5dbc6d90a4a1b325d9cc4902e10f661dc803f03b221244ca8179058e0f141ec4bb1852e0a540f94b0b940a1ecc54d8b0b079d2ebe2148462975b0d5400a4bab885612625d4c6710ded2ac600489969127176c60140578a0e015a00ac015112529be29d8ab093ff108c214854a93c31ddc06f8a5881e30a3c4f0403d81ea03c4537803c934712940bd88be8f2b2e1445f817b095500fe42483c503b216045bf83b90f2a00fc14a8abb1346232a0a8c5450a9a05440c9451393fe197a1c7c04902ae15942b08429071e02140348513044e19cc2de4ba787521284024856491ab235400988e8904b209442887250752107c5cc4ae995d22d025d2c6770b6d137618284dc97470c1c49b4ba181be12725cfc93509c624aa5cdc853021d03e607c8bf509512db62928544838307040344b4591b201a2417c1c700d10eb603487a9075916fe2bf855e80c7037c0318a5c8b2f11e44ad442185ba165a0d4c1a90caa20bc2dc84210b7d261632a85250dae0f6a391c6f512390c7618e8922883f12242b281c7037e082c20f80688cf31b943e0439b930a0e6a297c8450a3f285c32f4013802614bc009851f089d08d6117823506f514be1fd851f0cf22db2227c68f06a61c8a1f8c8210cbd05ce2c083f0826b056409a8bf2829717242e587108027052c227851f0a5e05cc00943e387c60ada56fc61f0d8d113e28f8679089e129a0a5c08d0a3e19e456f814b144d2bbe3098b6090d32bbc01d452f81160f1c29783f310d1005e2bd85708027004c00b47d598762d143ea47238d1e18541aa872284db09b42e3862a972f) (q (ReplayFast.packedGroup 6 0x6c32d806d00d6012c3c78a29061a0a14004829f16921d74061848702521ef43a2877304290ebe1d7849e873f0c34142829f017a29dc0808a85181e2e743a488a10cba01c401a8039104e20a43d9873b021a0f3c44e83af03120e7c53c4387870e2dc200ec4210039166e06481528b2f147c341458b860e144a288c14514f911f632e8403901e18c21cfc4df09350a2e1458778873703dc416427f84fe2b2a1cbc90b000a2472174c0d3093d07d64a984e31291033e5b985db1026157c06785bc83a703740664153861a308a07fc47303a5007600e89ab12d100764dd86ed126e188c07f800d12de094c48a81f5003a0ba44938153072e17042ee857d0766293400f85f50ecd0e5e0a982e903ea007431180ff04a615f4101856108ee28e41d98813034216ec5388b7f0c32100a0a9c62301fe054c174c1f505d206fc61841f59376188c07f81f505d20e7c1cb867b14fa0e6c4c4439f80c618840438667038e03342b283a901ad0e5e4ad862301fe00340fa896f12a2165c271857d12a20ba44dd8253128a24542af8561072a06b40f3890108fa12cc2cd876285d326ec37689370c4603fc006896f04a6251448a85c1091205142be82e900c6256c48089510966138c42987fe83eb24544dd86ed126e09bc31180ff001a25bc1298927062e07d42e084890bbe15f41cf8b8b16462bdc1c6876e83eb079c31180ff001a25bc4dd8927122a094c4a2890103ea15940d6851113161d8a0fac9010c4603fc006896f13761bb449b8927062e094c4a2885503ea254451c80c909660e5c611895b09be2c5a0fac62301fe054e2be8152801b1b84361800c83a714140b840458b16011207fc57d15a2258c4b4896f0b8627bc52b8839102227e453080ed03ce011c50980ff14b6245207fc57d01fe074c0dc81f5179129864b789ef14ae20dc4a889270f0a215418681e714d527be4fc896314ae20e440889ef122a2b544b4896f0b860b9452dc969153224da52bcad512c625a44b78857124e2ccc5098936949b158c0d08b2293f315f4337857d0bea27e42b98a4d057612a2526c5270f4928d641e8709181927d64aa85f712a5080e2be855e8223265438c80af022103fe07f84a90956115410183a90afa069c55f849d016a20b64fa8a670029080e2548abf093103fe07f849f105a027405840ff875203ea066c0cd038e03fc24f82af07521652066c2b1146a0ad2003c0cd000e080a522c5fd0a2e28aa51dca29134928d65d3859480bf26b402f87ca90c714942a4480980ce17bc43141d7813a1acc53441d183a2075a251c819094620224c2c4e90e21241e29284a716f61092449c069138a151421184988daf022c44946c984be241a08cc67102321b245b080148503261436b41c394e20a02006c00d0385027e0c5837906fa0c8404f40c189c6030250fc8f70192251a506c9e3163909d635482748777148c1dd4a0b86862de24f3c2d109011f064e287c08c2311b4308452b8a56282a4d3c5230a4e00522bbc58703b215da4b8c04316311b6e2c283bf1522269c07e89e68c231b6c308481d8086207202ec6ef0c1a01744b84a0b86a22bb24f3c60d11a603ea4b8c60d002a09dc31e45b385b625c207ac4ab094e03d42d9403d878a0f1c01e497181ee25c4016cbb10059278e1a4834b002926d61478b1e86ef1bbc191837906ee063c13d80689347148c32647338e6626fc22840578dca015a461c8c3058526860158188932b14641a186b093270ce401f46d78dae14944d084d305722792310c5610c42071c0df839e93231e94165498f884611aa4c4c5950cad214e0218a0516162c54330453d8922214c085444b835a2a22071c0e314f90b9e140808b08962b5a0ebc70b03ae2cba022c2e7008a287c55583bf0a7a129a2ccc27d08ea16642f28644805f19c401748d9818e275a1a0c5ff06821aba467c3bf040d21be52c850701b62e643d4808711b2034a428c17b161911ae140844908d520765cd848e8e4b031c43745098cb6002221ec4b10a11074614a81d085230a4421e46798a0e19e22d4c28f1779162630a8ba481af035c39240fb81f61c92069c0d30e49034606887248147028c39243c1851e0f0452d85a887830a3c1e08589058a03f450580148c93244c3e589428b130d5444143c18b121dec32480fb0e4a0f0425347f992ce244c49a866112851bf647f8913135a250a324c08b156d16261478bbd01ee2934385450988f213841ce869a829b142424e814d10bd103623c84e1081a1a6a29ac18f10bd0e7e284839e88fb1444480445992aa242c4ad88f7125a10a449d443386fe10cc1bc429386720de2127c67b0dfa214414941458bae177c476867b0912177412783fb0a3a25fc26c8281028a151a127c5df11da2c5a06ac72501aa12720a9c153124d07c60f8832105862af451d41f185860ddc12782ad03e22982219c25114c10c260e0817285bf0374184429d948a0a7214bc96904eb2b0c048c01b12ca02440f3c2df165e25cc13a881d03cd09d64b983c7165e05f413a8995052a0a5c550409180362594048857d01c207ce07e89f481c312b45bf8b8505822ada048c0910036259425384ab0afa2eea048c01b12ca0384001856d0121038647d81f301c2252c00d8965124203242be892100362594325803f13e226ec591855f05b2233c2e0868d1262) (ReplayFast.packedGroup 6 0xb8c0c88a0e800b058400288e1042623742eb82a3968e00360d6800c8427025c04c800d0cbe06b4413871f0ac1001600288e513562374464821304e30c1c5ba42218806197a10ac22111ba0854462800511ca058404b80990ac21704080880d0c6108865a88215835a001447288c5012e025410a88c9062e00341b188e10b1e1e62067c5d7019e301210ac1ad001a284c47040cf8c0e2bc42dd841d13622c6a006c65f13922dda002c161042a078c0b0800d11c2006c2ed8b730ce623140678813097a16e446a8607000908562ed855f16e619cc281859c8427058404b80930f361e743b2881118320f7c0f641e58bea30620d7c0fd161906a632f8a1516e9067e1e28579094e2144255419b91a2037445e416182c215f447080970126129c25585250a4e23a45868aad0af2209c0e58af482c315b42b481e30afe2104466857b0afa0ed44708161033612c425b88d1117a195c1e286df033e06a40d28510833f034c07782e9093a29bc254419b812602644dc83d082c3237447080970126026433b88e9155a209c4088a050f6618c45bb83cd0b822da2097c28f025d052e08083f0827301a44e28a1882671e2c2f487de8203001c0108a3b035a00244b4810102661e2c5a34103896e272c33241018b1e001c004896d00360404514830d050a0a7c51d8915035e1a8c45c8027004217744fd86f50d0e105c37d84b90fc2052c27780c302710406003858f001225b40f18101145227ec3f84009947627ec37a80090b82163c010819f12c9002651489fb061a1a1c0048aff0203006c14285dd1476009c4fd830d0d0e1bd420b865b0f7a0874514829f090e2ed408086211141002651d89fb0dea08741868687082e006c01380210bba1e3c51482850a121d7414f8aff097200242438102820328ec4fd86f5043a0c343438417004e177408089848273009427584870cce1c42081c4c3176900264fd86f50b1e1e3c14287bd0012168c5a440ad81f602ea010c9fb061a1a1c11089fb061a163c33f86230d0e137c57e85dd0f1e28a41428299033602b443e895712f2253433d87d50eda147401084d911fa048408182a2815b066c4fd80070c46023c1868afd0d0e1e3c00d8a3b02c2254400280ad027229b408181990c5e1dc2056c02713f61bd41868687082e023c57e85dd0f1e0a1437d87150cb61d143aa87750f7a06cc08180ad03c9058651d8027003627ec1868afd0bba1e3c51482850faa1cfc3b6810302c20a7a0f2c19910e505864fd887b061a1a1c37a878f050a121c06187bd025205845a4875d0bbe08520cdc9fb061a163c00386230d0e1bd420b808f0bba28a425e866309d2183c4a8886d11421c4400d80050e6e04064fd830d0d0e13a437a84170bba1e3c142847f0891001e4fd830d002609c4343800702022bf40fa81058cee0afa080c9550cc6252a003ca29050a27ec13886c113820c343438aff0bba1bd420b89a5043a0154402801b09062ed400388ad0296174a003c9fb061a0f543438a290d822bfc2ee828513821bd420b89a5043a120c5da87150eea1d5437d872b053e02f400d878f15fa001c08184c302021ef425b810503ca0ebc36a865e82070c3414282f714da090c109410193f61bd451486c1134a0874186868715fe1e3c14289c1082e177437d872b0e2a1dd414f848315fa001c5da875500aa1eac00d84c30f7a07940cd81010cb20e8c019839e82030c3451489fb07aa1b0437a89a5043a1a1c57f878f050a270420b85dd0df61cac38a8775053e120c57e800702020e2c3aa81e50cba20ac38488270f66281437c8759017a006c1c38bf7075e09bc60583630676040c58c43af875e24a21c5c9fb0dea28a44d2821d061a1a1c57f84170bba0a144e087150eaa079401c838b17391b064fd830d0b1e1a1c0098a29050a0a7c05e86c28893196c3de43d58b1e09c417d89fb061a259436e80130a4a15544af85c30d12137c30784a716da12641ea84490d811b0e26f849d0c1d155633b86dd0c2a1bfa17dc6dd0aaa114454b8a29061a0a144fd82fb053e02f400986c28aab28a4186828513f60bec14f80bd00261554361c68709be12740fa4555869e1b742aa42fb802609c418689fb15fa25544568879003628a44d2814b8bba27ec18686f50d0e13a417d814a8ccf30b43de422189be28a411042fb882e17743c7830d050a0bec23f87bc84e327ec37a85c104e10bee2a985cb05f514ce458887d12f90d5632a8525176e0d4c1aa853285f71e3c59685a305f511fe261847f033229b217dc65905f5196e10e8b0503c9069e5c281a689831304310ca2913f62f022efc0750251163e18689fb0dea1704514857d164d130650984c114520c34142892b053e03240f388f0898313044fd89810b8228a44d281ad0b1d13064fd8a790f1e0cfc3ae81391302105c5a4828517a61774514830d053e009405387150e1a1d543ba873f0e6e06640d98a7902720cfc14c81e304ea2ccc60582130f2e01d42ff89cf025213043dc45dd94520c341428af913f617745df88d084e328a413845dd93f62a0451485dd11c2177c06481e71179177e186888a8bbb28a4186828514c61774142830d09c628a4510801b050a1ef44fd86f500da01ac025878f0bbe1d0c3b88129042a29b22efc01b050a1ef40268a29061a1d4c0f287368bbb27ec27188d50dea))) (q (ReplayFast.packedGroup 6 0x22b2099c1011041045e01687ef113103562bd8117000e157c1d48b47045a00b444c805d0a5622e4099806901aa06b40dc8891003e22c401b803303d627245564133805a22640c5808b0dde278c5b74117800e15ec2af84df07522d1c0d6822d113a031c45a802d1132007c45880370da222545ad81730b2a07dc44887cb1119041e0768006818f00b444c80070dd2141c07680c70d4e17942f785350f51031e003802d11320c9c1948086805b00b445c801f116214944f280d9165e19340d880fd113a223422780150b6a12dc4548b8f116a0d541838b93115900b6003801f116200cc01a8039005a2244063888d020e22744d684b70d3202f441387b315660f3a083c1f3003e22c41df897f0776145400a81e1042a28aa063c1f3003e22c400d897301ee0f143d2856f0e160b2c44a80e10af601ca016c01f11620af444e802d12e6223434c8107103e22544e78a33157a0ce442d841a805b031c5198895020e223416d802c820f007c45882bd113a197c414873b104e1ecc41089fb006600d401c84b7079e042c1ca80bd000e296424d88b509be29e2063c01f11620af444e86a906b2001c0198035007203dc44684b70cca209c41487b30e760f44085845d017a0f1c07e84a514b2054400a87bf0de1001e00f88b1006600d445080071122031c44684b50cba20a439d810b020e02f43d68894818f001c44880098b0216ca003c01f1162197c0f18037006620844138a0503d606b40638895000e22e400f88b10036002403984451169041e00f88b1006600d425a8388818f00140198037104e28140f581ad03da085c414873b104227ec450801f00e200d4425810711320b3402588b5022e22942f38bd7111a042c08680c7017a0ad41918407023f1bec6284117851e22845438662820f001c45c8033006e209c50281eb035a207c4e7801f1162006c54d833f115a265c35885f50a2a25fc00b857b1705001e003889d01b314944bf4007800e225414788a101b2045c4488013114a11e400f88b1006e00cc31384b1104226f44ea89fb035a12342478395017a159427e82b30b8222d417f868a800f228400f88b1057e19c40ca88b5000e20844bf8627113903d62c683bf01e9036600988a509be138c45a85250da6288c338869d15be28dc5aa8015084e05bc2a5401f8afa27c421082d305b2224444a889913761bac37081f3044e081c45688b501c21e942b78573059617d4586801f0b8622a204cc523165d013605e888d096e042a002c0051182013421088e0812b1794398872681271414178404f8ce21b4c3cf85be809b013c4628093009a2322049c0051182016616a83d8809f001446082cf009e0162037c2cf07b1016645e81f31346016400288c10126025400a88c703aa0ce44f189db119203ac23884bf02190166147800511820b3c049809500de22f425a84b711a223340f983bb002a231c0ea833913c6276c46480eb08e21e6c02c8107017a127452c82b113be0aba037c00517962302036c5ef0d7d01ae377827d103e273c357833906ee164c51f404f800a0744460404b851e0c943d04011851e20ea006c0c90966261a002c00d0506026446280051192013c470804b0b06239418b801116ea066c3cd81ad1611012e02788e111ba00144648099118a05840258814809f00144648099118a013632f882b00971c241808b74800b001446e8099118a284c470804b0bca052c472404b800a237450982a311c1001650988e1001a1954026806f009e01b4025806b000a1c3c0d486f711c90266147800c812f0e9424c400d812e06b400688e101b223744fc809916ed036600689ab11c1003600680968133295460c4097809a01bc027806d009601ac002870f033a238408f88e5035223742bd8b470ac6067447089ed072a0134037804f00da012c03580050e1e067447080d9118a047c47281a911ba025c0498a050f6607b40e58099119a08644748aad0bba208204cc0930132040c1e988bd096204cc46841a9812e02642e18220823f06744708097012602640d4844511ba15fc46681e5104e204450287b303da072c10983d1023e0ed41ca85650b8218b410ac5f50af1084e0ce88e101b223140d4844511ba0134037804f00da012c03580050e1e15fc46681e5103e273c00d84b111a2128c47485f71561079655688e90ce2195a0d4c213088a23720cec19d11ca15f42b0857d0cae1a34334419d81b223140cd819d00230c5c0088b748337170461840d981b223840cd82e511ca26ac46e8161102a1c2413888c883370364470858311ba058440a870903522a320b0c9f9183103660f288e502c202f40cd804d00de013c036804b00d600143878093012a085432e82131052237439d872f021e036445e4215812e02642bd88dd0b8611f20f2c161017a066c04980950cba20a4415873b0e12043c45e81a905a20ab20d4c2ff064a2dd4464419b812e024c04a8161017a066c466865f104e20a4502873b03da06a445e89c3020d06a60e5870a833712c425b819a82c300140b088e505660bfc19281a911910586026806f009e01b4025806b0e1e197c41089fb05660bfc3428afd0b822d1c46e400583c6058410a80050cd623840498099070e197441388110f6607941da83d1077e23320f2cb1b0ae2079446e438791c2233c4668841096212dc46888bd05d3) (q (ReplayFast.packedGroup 6 0x284409b835f06ba00ac11f81a8826f0c04142879b0f321e143c7829f05ea09241228163014e04dc0a2429d8a4a0a744aa43178296256214ec2a512ae197c410810110462562125c2a50cbe255a123c013054a255c1f88307002627ec0808afd123a254c0fac67715a5008e18382a512ae21c413785130cbe008c41088271056120c4fd88110e1230ec1c5824b02c105ee19c834b06921abc2fa83bc829b01940a6416d82f605b20aec5e5088a15ec0e3841e80ef01dc27384e310da00e203bc871128e13ac01c40238cbe09bc4158709114e09bc32f882b0e12092c4138811071628140118077183e0f9c54c80390d021d241b1815d030e07d43e3819b086e091c1db41f584de197c4158709104e2044125807715ba07d45158bc306720e22125c31b0a6101de12583390cbe209c408838b04de2814011882b0e1220844fd838500ee05741b1868106320c5c1f180370eae0e3c021829d0726138c2d4891c872716a448d438f8cbe209c502826f16310e2e2e6840e8047008c01381ee870b092c19c865f104227ec1c28947071606e606a81b8871717f42fc8bc3071207d21c2c65f104e204441089fb070a0adc2e785c3006e07d406a8a4517860e26292868e870b189421c868501aa0c6401b42df830e0d8a14ec8f509c623da04ec821004201fc48e405788ea1b94283854f0cf2015c373849d031e0274034840505bd088e23a89bf08a21f042a6827b0316184400a40db8f52036c24f41c3859a11cc23689e306ed02ae055877e8053215c014416b8b72088c32040298afa00a415284e3050200744f989a9084205ac4818917124209bc595820d067e1f8a0b5c9a90502108400e807313e621ac27182530906192c2cd88f1062e089c44d829c805315f44f989a9090615f433f825301c608cc4358a270a3a129c113864d170603ec0e181bd11da135c0b58546804b00a4012849285cf0f1c101c41b095d051609487410219038e0a280e31472080a16ecc53000d0b4e5d9842305cd000e56a8002852b072c46141a18342061a0d2c3490836278c30b8886834303443a540e188aa0b1c05ac17d1105000e4d580b5129e259c129894303ce23fc259857d13e624d4210891310a61ce400188ff04a6250c2be8227133610844898043129e12cc4928b8b019207cc0d281a101c20e120ebc4b30f62124205aca130afa094c49a8967050225bc3378669016a0b741698913124a075c29c8a4b050a0c046058b430f35075e14a866f05a607cc0f384a9057619342b982d9161a115c0de8a5c816b079c33483890a72149c24e8b99016a035c1c98657034e075a1c4c66f09520b741698b8d01f5038e0a2867b01c50a964dd82a50dda24b2152c2a505020072152c1e713762b5437589550712251c4ac857d0842242c47b8253127612cc4298839054a17044c0838a854b26ec56a86eb12aa0e244a389590afa108448588f704a624ec25988530f0e15840d682a50717000c48e43898afa26ec375842115aa256435483590712158452181ad08b10e262e089f10842242c4dd86eb12aa2b544ac82d3123a28d44c040cf8af6033a1c3c0650762202435984a082e305c40c9885d0de10dfe39886a086eb27843934355845a0252109c213163107560ff81fd03a90d4e3fc88fe83af19540eb887713210d3e0be88d686670ccc01b42e9851e279a172c0d709390b7e28785eb075610ba16cc4a902aa21da066c0dd05a20332078c593059e03c215ac82f0e590ac61a98bac855f037c5b580688547292430688df00290a365ab892684e3132c228424188561574396422f89e608bc2008447011615142a38375133908be27989ea842f27e410b42218bea0ee210cc14302c1085e5e2895e842b172c2e4803684271d6c08340ef81de12a20f5c117006d0016002853283cb00143c84007800e00142b34111800e001408841d5800a001c3e841d1800a13720e0c005000e1812060c007000a030209ac007000a04d20dcc0050fa906c6003828c8353001400387ec815f001c00280ae80ff0014003807e833b001c3dd419b800e09020cac005181d05be002800714c905860028bb4823f00140038a748017001c0054117800e1bca086c007000a25ea083c007000a1c7206ac005000e1c62068c007000a1c4a03dc007000a01ea063c0050df501c6002871480ab001402a404d800a1c4201cc0050df100de002870c806b1b7c5e840338bea28aa016c59501a20aba00fc37f045e0e3a003c107003e22c401c88ad018e20a439d8827140a03540168899000e01c444a81c1112200dc01981eb035a001c0388895113a00b444c801f116200cc01a82cd05be013451840c7955a045c45c403980722254038c01f1162031c0a588b48073227406a802d1132001c0e08891108200e4174888c8073001400f88b1005a00dc0198071006a212c01c84b7135a19943e58827105228143d9873b03da0f44086821708c204ec08f40d5913a03540b788b9000e007c45880c7116a058444a8063155a208441389fb0f66066c26f8ac11152065432a88248337001c00f88b1006600e424c87eb072a223425b83ce832b001c031802d1132007c01c8173010e22440e383210aca1e4c1ca888d010a2fda0b7c9a30c4600b444c86dd13ca149444b8a510d9a0d3c00a4161803e22c406388b502a304cc55640d581aa) (ReplayFast.packedGroup 6 0xc6410c89e703ca104c08188f681372ab44158709104e2814340841700fa05842778343013609a410e87e5113e1d340c3407d904220ac03e89fb0e12087c342407d904201f44fd8b3502c1029e019897e812f280c36983da8127025c172408f8042091c496406b8042029c4964057814e2472019c5250a2a256c010892d054a255c00d89f680430a944ab806b12b6008402b8515006501ae292805780ae256c152895700d624741988a03062d015e02b806b011e25644aa82a5028a255a047c08f054a255c035891d0dd2024c0c888f701561a9c1bf82ff050a02a454e894681570a944ab806b123a024c0c888f70302141c4a38a1f154a12d4414873b179a0422049c057054a255c035801b072e1ba41528957004217d400d80930a0e1dfc06e8947064e09e447b837b154a0ce4512881e81271ba42a4408f82b2170404789590126063c3d440938b82023c4ac86e900ae255401085f5104e207c40889cf0126152c22e862881271ba402b8955054a255c00d850d0efe178c11a89530672167a047c05712aa00842fa806b123a0a944ab85970cbe2084413881f13f620444e7808f0d0a0c7c0b1405780421bbc02b86330156256404984df0266152c0c5860c8267008428a813312b6184c2284133804217d41528a2b12ad02ae31986350dde17ac3bb87310a1a063c1bd80ab0a95024e02b85c1054a165c4ab405780ae2564035891d02660a944ab8093127611d43778aad0cba256c1118733128e12d447b4057854a255c035891d012624ec23a86ef02a21a9c3ec82ff11ee015c4a3828501510546049893b08ea1bbc3bf827b0b0a191204ec6ef160e0dfa049c093013a2562055c25f134d0276035891d050a1bdc32a8021054a255c22283550c1a06b44a38627104228a415080f3143d024e01082a512ae01ac48e860b02a2256a010c09d12b2024c4aa802100d624740808821054a255c5568bb712b50276010809312aa02743778199015605ec29f863706f502ae0cc809312aa1bbc05586a70eee063c2a741998126255437787310a1611cc2f5864106de153a04ec6ef013a1cc428584730bd6152c1b78640813b1bbc04e817b0eee18dc57d417b88e61bbc475837f0c722cea04ec6ef01561a9c11487768127024c4ac8623054a255c035891d00360ee40398ba912b5024e152895700d621c4049809d12b5024e2aa809282c70a944ab801b10e222244cb866d02c61f5c3154093854a255c311806b123a006c43889530b86024c0ac89f51042209c40f89fb0fee20444e7808f15fa2b042cf8a95063e04a4121866d02c700e40cd8418825316b42d78551081610ec19983ec81270a944ab806b123a024c4ad40dd8dd214343bf850b064e0baa010c02101ba255423689e281bb0a944ab812912b603744ac806b028b21c404e4021825203744ad802112aa05140ac409d813a05661528aad12ad0516152895712b201ac438809c80430a944ab812912b603744ac802100d623cc2e0815915590376094895b00420ce40a2816312aa23cc05587770452145406e4163828a04a44ad833902c60a944ab817b103e2ab20bdc2a512ae01ac374817b0c46006c4e7859f0d62254c28a867303321dfc40b8397136207642bc41998dd21a9c2a5818f0bc505ee15289570036019428586a70bc6254c297859e82c71ba439883650a16153a0a2c12912b60ce44f186e9054a255c00d846d08d22554398814482531b7408c82a512ae01ac48e895901270bec410824a80430a944ab806b123a0dac128809302520d44228801508da255456c895900420fc2094c95b0126058c03583b90251058e035891d054a255c31c863711d60c5a0acc82113f61c8a0a2caad103e273c2cf89b712a504a6152895700360e5a06ec2a51062255a049c09304a2269a049c36906d61532035c09312aa01ac3f7895a80d7024c4aa86ef054a255c00d81c3155a037413e806b0251037606e88f712160a944ab8aad103e273c166828f0126255400d857b04c206b40a2893b052a1f2a0a2c2cd02f616441bb406b85c201aa049c2a512ae05640b1895b155a20a439d881f139e188c00d8199132e1ac42fa89f5034a051449d81b9157a16a4485809311ee010c5eb816683730d244f180c50dbe2a4c20d80e4834b058c4ad8159054a255c0cc8aad103e273c00d82dc83330b3414782a512ae006c4388339068e2af459889e90126197c4a38821103e27ec4e781370862232a0b1c6230dba0a3c166834d002207c41be818b158905664ac86e9064a012c0e381c50efe01b435f818f0bca0b34219406d80d21dfc03641458d520b3414786db077e25fc25589a7034a2cc206eca2f0235024e166828f1146242c0498481025e0ab405e80dd0569043e063874a81bb14140d688f7059a0a3c152895700be286449d4093859a242c152895705fe0c8419189c501ba23dc52e80bd09320eac49d84b7080e120c152895710e219940218821105227ec39d810f0302024c4aa8c3b0a2604fc0b040dd86422714191819101ba283c24d83ab108104de62981b88253161c321406b8bea01aa053c359049620840808959014e0ce45898a2312b5029e180824b10561c241af8285104228a414f813b026e302c1898a830f1e0bd4124819902b2029c094862f0e8504de18082a512ae0d6400d829d12b62c4c2978acb153e)))) (q (q (ReplayFast.packedGroup 6 0x9c419b86cf133e21a400a40e182d623fa027c0a90b86029a024c1f5002f012402780170cee14dc07085c10b120e441fc8bed00290386070811500e2197c41089fb045d005e08a801700e2038432f882113f60492070c119009f013c08a8017124201242fa861f0c2a1874228891f078a038433886d30d961b2445540e1922e240c1378071124a239c32f404f80920f1442440498092248400bc60b002e2edc1e382b08093013c024861507710126070882113f6188c08a8049024b249410689768093045402786710b021b4c2298ae708c601243d4814f10c5013e09285c1022a01c448b80130cbe20844fd815701da246c02788671249013e2bf804e82af04942e082190ce21b4c22988190e0a055c23b82310ac908660388115122e240c32f882b0e1204942e08623002624944c686770c2a16242dc8813046a086420e8564846b14a430d8339041a2b6a092c0710cbe27f408a8917120609bc038865f024a08be59c8924824b20ac3848827102219c4369845305fe20fa08fc7f70f46194432785b105e6133a08ac6dd069a0e840b040e18cbe01c205ac65501ee25cc0708b2e811b0ce41428673015219c403b817d017a03dc32a80dd01560234180811f09be13942708973165e0ed428a80b515ca0d3c0718239058e045414f878114521e343cc824905ea303409284c503fa029c01b86e501aa02bc2a7845d0e41047e0558301050a19cc054817d08f2037459785151842047a114c437081a06a2111c01b13a1087e4d38b2e843b12f433e4219897a0ffa098c4bd0261008626d80208423135401041f189b20082041c083004107ae1fb802083cf13ec01041e589fe0082095c12b0041078e280802083ab148401041c18a3a00820dcc4f9004106de27b8020836713d401041a589e600820d0c3fb00410676296802083370fcc010419987fa00820c2c3f5004105f633a802082f719ec010409f8fba0b4a044c089013d014623c8724805f014401740ff80ca03fa0b8c0650a6905ae324809a82c71bf404d416184e2134a0afc17d0dad009e01381c082bb0d244714159859a26d20a8c2cf036d0516374859882331b4c08c413388ce02a205aca01016a04ca0a0c4d7004104ce07b82db058d000e0018170800b000c002412780062f5a030c00300c1021600180848247000c18e4117800622da084c00305d903c600186f081c7000c48840dd800621f2055c003126502a6001895e814f000c4b2409b800625aa04bc0031281023e001894c80e3000c4914057800623f2022c4790d3500d6001887d12be049c09180568053000c37882d28007284c00140138026008200ec5ad03aa16aa007c79b108a04f41b08a11132a0682001c421000600a401a892b1212003c48d8281003a13043cc8c0d1356252a007c035000600a4484892b060e0a0400e833f10da0a64022893903ce23d402189ab129609bc007842906ba1e6c3cc879d0eca27ec4088a9b140e2bf41c58197129206d40718755004213a40384035935600d41298ae90cde2d041d884f3173228740f3851d0fea093c1174035800619fc14081f30afa081c1138b110f4a19f401a876680fb10b45d54077803a25b202bc3eb07ca07aa029c5fb04cd00ce19f819d06b61d0401c8211179d00c62e5830f06cd008e166828f05850086010892d0046015a017c4b10cbe20ac38488211452014c18a85a50196213432882870512293c4eb8399027e045c1b1874f04de06ca011c021125a00c4485802f0066008c4ac40338062242c03b80330d52025a03bc2a512ae0084496802f0cbe20ac384881f139e09bc00d895b16260b740158360806300c4241803312fe2b3c2c081730856089c1d9406b8d6e129a017c021125a00bc4aa806b12b60c1c36c82a512ae00c401984f111ee2a94410882b13f61c2450384df00ee0ce4158835f08da1c0203bc95500d62ee44ad406b854a255c556882113f620ac384881f139e00bc010892d054a00c443f89570906006c589830700d500be4ac89550dca00bc4ad80210496207c4e78b1312aa1b94017895b054a255c00d89970bea01dc003802b12aa1b94017895b00420a944ab8031125a1b6c49d85e5115e20ac384836104c615ec31e40778bea2554372802f12b6008401982390c06254c33985d907ba131c0b5847308da26c445980fd095d01ae1af868506ba1a1c10f8077033900c6018806b123900c603e89550062256c27e808f12b101f615289570cbe20a439d882113f6251c018895b0d8a0a944ab89590db2029c49d8033004224b44388307140e20cc03e85c1082e0ce43668609100203344a9890b11ee172c04d8160806305644138a05004224b401880a904de029c49d82a512ae006c40f882b139e1c241a08b13027a1ac4508836102be035408387470eb62c92054c90b00d601bc48e4031804224b44aa8031121603c402b403192aa008449682a512ae029c49d894703c601ac48e80cd11ee1a64410882913f61cec054895900620c6c04d8686815300840ae409b830a050402ac4b7130d00c61528957014e24ec556881f139e209c3d9882113f601ac48e828f004224b44a3801b10e2026c343868305fe0c644f388f7096e010c054804d00aa1e9c3e48031070502a620884150205026e1528957014e24ec556882113f60a3c010892d128e21c404d868505fe) (q (ReplayFast.packedGroup 6 0xbe002894500ee023400e89510c4e20ac3848827140a24dc2fc85fb01a6210448a826f01720ce419e80d1020e1d2c3ad8b19008624042d4802e817309bc03b862710561c244428c0b15b60d844938181051e053c21e81d1021a060c48080f7023902460be81b70d4900be05c802f06020b7a002c08d0bee0244323801b0156002c069833f01c62a64406880b102a1e3c3fb89cf0e1216ac2d687b9181a07f41008071051e053c28c83eb0009024604685f7012202ac56588471022002c54c80e301a716041dc803f04be05aa048c0910a5e1e52048c5f7003a0244432892b0c4e12c4413881f1022273c5fe859f0d5a0ce44c98073120a245c5cb85a9051e23c40a780a388f2145c0b784e511b102462fb80910ad6189a048c52f1695023600e80a7012225a4498893f1296023425880a30e061aba051c93f0c0618042fa80a7003a252c2588879126219fc32e8821104e207c415878f0f66273c38483b904ea1f0c147814f132a044421e8107021a1d1c3e287fd03a211943d7835d06be223c1348135030e175417c82f709ca169c08f4041838206dc108401d80f209142838a5903e6126400e897301320e3400a856f01a6076c089825701aa06f40d5401d94b2141c24c81f3008226744e98b99131e15bc2a3863b134e148c00e409f923212dc477401d83c2028c08482c70586129400e40938aae036a03cc6710da614941ed404180f211ec28787eb0081023619f8968808301e423d809300820232049c32d065604e2046c07908f6143c52c82a90932195c348809e80f3296406f808d00f201a4283849901260e940dd859503e60eec00a81db040a06aa046c50705d20dd452c80df03e612640c9898f0a8e269c5cc808d03be035a020c6e501fd00d648a881311b60f9a00ec0410fe50016054800b0b5a07fc2d580dd003a0fa401a8305186a0012010c0e5030a082c010821102ee0462077c9a7044e03ba072c61701c9046600a8209171103960d085b681ab1f7c04340bf86520eb205dcc331529002e2e08155009e026c005808f103201dc28380a7134629640f9801509322e6405e81e107620dfc055808d00e20c0414280a301c62d7460640a38772010401f408d81ae018c1488205010d002e4d1800a8077137c2e881b6801702a40aa80a70b8a171c027809b0b82002c01d83bf011a0ed4053803f078a15b4071856f05960b0c1cd84a501f6195c0be8479014602ac084826f172a0e5405d40a380ae120c37482cd084a01c40c0836d01921a9c26f822e811b025c1da8483007e0f142b0855f01c615bc0d683950736195c02b806102fa2fdc23c80510f6e075c3b580c90cc201c416680aa80a32cc4046403b82aa013c04d823f06ae002c0aa804f013608fc03b80a70b822124071803b01560144141828f12e601c402b8c0d06022cdc3cd40518b820554027809b001602a4053823f00ee085c424803b0156025c07184830736015c03080430cae0e6c02b826f047e01dc06e817d0146014407e8119002a1d5c11c8b190ec21da44e7873b0f72059c06a403b9082038c04b84830dd21bdc01d8aa70caa11e402b80610086028c07580fd002a0784011807101920a1429e8b690991028e25780bf0595023646582c480170554027809b047e01dc10b80a90082002c032c57908362a4c5f680e48017029c2e285c70b820efc4f180ab0672120c053809707720f14071856f04de002c07e80f705820ae407d80150ef6095c03881ab060206b4127400b89060ce44f1823f014e01dc1da809707720f14124824b01c602ac137856f1082002c1ca83b300ca028c2b682c701761c2c03881e3065e023425485a10d4d02ee07180970156120c06e805700c204240218bf705321edc39e876b0a82227c0f6804d032e25d2051c56f0772038c2b981a7095a077c597865702ea015c0be80bd08f2075a005c097014e038c13783b5078a15bc24180dd0aca157c0d6856d058e093c180830500e2013416881bf024e0aac02b80a30176198413f81210ec61da4325878f0f6a0bf45fb82010732002a127c35d0f361d943c2889f0e6e015c38580708493029c05580e304de019c1d982488497029c05580e304de1dfc23b82498aca06b40e38b9100e108fe1588a2282ab170411f8155048f15ec0f9822b8c1a0a6c46f801508da08ac31f41b1851606c2122c1f3048715ec151423f8b8207cc02e41b98dde19142268543047d06ce0d981b900d108fe4f1837a846b1bdc32a86ef134e0d2413b823506fe1a9c239823105860db417842358a761a5c1bd423184ee0974320405d8af60172117c057011e025c030881c825704ac0a040d58a2e035210cc1c1095107d62838a9d06fd078e1d984771641056645f80fd02b1076650481d5054505ae0ec8bc882af087404141558b822d1a0a7c17d0cad04662e385c5006d01260ea819d002900ee0be869f0d3a078c3984019802e0a3c02481190ce204940b086b5024a2edc5f281250b5209c414789a3029e008c073803b052206fc00a8205066a0acc0aa80870031053e09285a9010a2af413885c10396078400a80fd147a12bc2b68561035a053c02780e0829f19940708827140a053c487893f0f9623ea0a7c5c3125e133448641258562187413882e68233005c1478125023228dc1584125824a1aec35e82e70561049600b828f0233) (ReplayFast.packedGroup 6 0xa7c064805703222df44834027801a0914076809e801b01cc08982c900ae0164071864b048a029c03880dd01360d640808735011a023c01380c90216048c27184eb0b9e002c01c809700c21d2402183ef00190236164824500e6026c08c808d009e041c09180e9162102364d181f3002a07844f1824517aa067c5f6856f059603ec25281dd011a09cc52e4113848a01cc02c811682170a140a94073822a01ca04fc6dd0a4a268c2538897002a26645b14073813e020c122809d0036016403940f5868e042a077c58101ea1ae4077409f80b2044c164814b10c2249c481865f00fe197c414873b103e273c41387b3140a204441089fb10c223bc00d800b0232027c48c891b0086046c0b3843f0a3606a43f385ff047a09943a88c1f0369046e00d8a2b044617f40b281368233070412281a5011a1272089c059048a0a5a088cb03034e1b1a01dc57b1492070412189e303b2062c07e8abb0075043e0058061007b081c01e8218806f085401b84e70d0504360f28068821714643584005800a055a070c00501c1041e002821c805300140144103800a0d4a001c005000503fe002816281e300145cf40db800a2cfa06ac0050465034600285f28197001452040c3800a2a3a05fc005149502e60028880816b001407840a5800a258204dc0050135028e0028934813b00144924099800a23fa04ac005129d02460028966810700144b74081800a250a03cc005122500be00d84b7008600ba025c07f0cbd00ee041817e805f20a439d881f139e00e402687490e5226840524027863e13b40658c22803f0704597400b838225fa002c005013a012a002c0050016007c04a8090803f002c040850700f20e1a005c09d004e01c400580050436009c37480a7003e064416b83790132278a00fc02b011e015c064807901c61dfc10780050dee1a4c26f817d08f20a1406e8359012e0184117804300760d1405187cf0fa60c2c0d687b30e7a1594085839502b62d340c48461021d002e04e802700e20014005819105ae00bc00286f70dd201e434a801e805f001437480790d4e02d408d400b800a009c053800b0f521ba401581708017023c02b80c900f2038c00286f702fa11e437482850dc602a400580dd06b21a9c1bf82ff080e29dc3c487850e0e1cec05a809700c2010c4c38441005e042c0ad8189072a1d242b28039035a09ac0fe8716816b0014193857f017d027600285e5013a086c3bf827b0af606e204ec0050bca08d404e818b0485028e0648aa313b200ea004c27d0b0e0af4004407980f2001413e8587028a002616a8009008e29ca03cc0050dc601e4069402780f2009a049c9e300a1009e01380930122254425a84b112022df44a24093804e024402580a30056024a051c0270122001437b865502ba087c15e80608127006c039884309622462036c94b096224fa013c0050dee05f432a809106b2009c442895108f2012c493818d0056245442089450c4e2a9c4108829120228a439d80c90bda010c542800d021613840ad819508dd012e036804a804f001437b817d0caa1b8c048801b031a00ac0258841154e024c32e8ab910862084413881f0bee275440889cf132e1ab44d980730bee240c48c88ef172e10f4013409390822a9c1ac88791296248449f890f11f611e432e80c90bda010c410882909c21394514873b032a30f4006406d978e0012025c0050dd20c9402582cd038e10cc0c7806c81230014374850713a6053404387a916b102364d1897f05b1020600281f5012621ba002c079000901d616781c507821c2c42c406b8c0e260a022c575169501061ce8399036200da002c0050bca091c22240358b520b4405a402f88f213944e34005800a00ae2bf88ce804f12d4051401d97ca007430c89a6803b2f940d78a1a800b00142ed801d004e023c0538077015619cc0968581067e038c137802b00e20a141808c0d0f3628b43c281ad14ee2f6c02b8a4703c500ae2ed802b147200bc33985b70b7a07ec2fa833f05fe0d743cc87970f1e273c17a864b0d5d00ae2ed867317b62e543f4802a805f19cc34f86a50a7201ac32b4027800a00bc01a801d12a2251425880450c4e208451489370ce604b4020858108f210f448a8a4f04b22b4c49386571506030c2b78381004d00d600285db003a00bc4a88969128a189c4138a05102219cc1ca8bdb035a0e542af89370b02245413781e903de072c1e5819f131200d2020c5db0ce600740db8041038201d40f88a3902922d9a022c5db1852024426f804480eb19cc0db8041030a2d4a017c0050ce601d4017801b067200fc0398ad3122d00be2ed801d125624a4313881f139e19cc017899680eb006c002801d0102176c339802f8bea16dc2dc8a3917b608940d1802b8efe30a432b8ac9054e0722002c01d000a02a44b1892f127a25740998949139a006c3c18223103e20ac4e787090d5e0d045088221121a09bc56d8361027a0c0c015870f01a20e74114874b0206061a002c01d011a0014017894500ee2544313882710222ff449b826d10561c24502882113aa12c444280d31082245413783e708be01d419e833b020e04343ad81d100722c641b1813b027e125203ac0770c4e209c40883e708be09bc5fe826d10561c245028a17110a302c56d8361027a02e40e8804d00ea07fc12681cd0e921d4c0c381b50cc1))) (q (ReplayFast.packedGroup 6 0x46006800100260024015857b0c1600bc01b86d90222008441b8a170cba00d4030400180120044000865f104227ec01881130cc62e8c00880010cbe2084018811309c6002407889d508f2009403f40318002197c40f89cf104e204441089fb0012006c0188b650d061a1445d84df00be2b842fb859f152a2b740b484430fae06a2018c00d0022000432f882b0e12207c4e788210f1e27ec004801b0b8205cc0698b2901860174340804500fa26bc19f87c306ba282c1af8adb10f200ca010c0ef0d0500062bd806b00020016083800d0be2081a000c02b002215ec002810f004200f41b3865d104227ec341814310521cec41387b3140a00ac035800915c2207c311801b000220cc0188929120a23c4495804309d600e4026877d0f8e1d4c21a809d090a154c0204021801a15ec0858173159e07143c58a391336042430688d2800b003401580110af6178403580090b822b1c51c857b021606cc5a38ac7011a08ac0ea8109028201a41d3800480230024015803700220082025c06f0019008601085968023003402a80370cbe20a439d801100120334000806d0d0203c40258ba280db00ac01b865f104227ec00480210d0d015600680cd010900de07c800c802300b400880090056197c41089fb1652008626f802880230034010801109110086006817b004200dc1d48988805b00342bd810b045a01a4008c0df0111002600680090cbe20844fd802d074200bc34282ff08120042017c027003100b6004802f0cbe20844fd80550b821a0c08a8055001a17040178009051e0b341208a530cbe06cc41089fb0d0a0bfc097802d055a02cc3bd855901a6034406a87db028202c40d389e880bf00340bd81c10cae03241084055801a00ac00481730cbe20a439d882113f600bc00d828f059a01c407280550d0a1a0c17f84df025e0ab405e81ad061e00b404280010236017c08c8143103e273c41087f7022d017e006828f127e243c02f88fa805b0034166828f055a06fc0e38a0d01e607dc016855b03360f0a02ac00d00560024017865f00e220a439d881f139e209c3d9882113f60d6400d825b00ba01b443c893f12ba252c48780730b9601f434380c705fe1d2c164812f13422b3405e805480db01b402e865f10521cec40f89cf104227ec1ac801b0b86173c49e8875121a252403e80c70e9626840e082c9023e200c47c407380da01741ac801b10f224fc4ae894b121e172c03e80390e921f1c4d082c900e62b32036c06d0b8604ca038c00d104227ec4ea811309c611e4331802505fe032c09780bd0ca601fc036402f801200ac04f802f00e2022c00685c10b2e137c5d08488805f00ac004809f005d004600686dd002100be038802f0117003401fc10715a500be017802b001202bc2cb84df019d00be0158009013e0034013808b010a00ac00483090cba20a439d800100e2120c1ac80d700ba096c03f893f12ba243c47d85cb005e13a401f40d7801a022c05783a90762165406789c50fba1f32067c49d001a0ec419183a90b2a037c06b8069037e08dc156837306e2217a057c00d0fd2271424c408b801a0b8c0e94071801a01c412081a5093101c600681a5093a01c45ca83b1109d01c600681a51732035a02ec5cd0b92257201bc00d0fd20abc08684a080131fbc013800d0cbe207c4e7882113f601c4004802b00d60d6400d80cf00ba165c34286ef09d2138c27382ff129224e44a8886d121203d4187802f006e23d405782e303220a4c4cb405d80d6033c08385c100ba022c006857b0be20562067c0cf023a165a067c071005615ec2e0855f147215ec2af810b0dde01740ea818b021227fc034408983ca1272035c57b0216033c12a806a80230b341a6801101122b12079c00d059a0a3c50680f3170206741088141106a1c6a08fc00d059a0a3c16389e9095e0d2c3d2411d89be00340e086ef051e0b340e1854b0316183408e805106ee066c22d411d818a080a08dc00d051e24f447c805f121900a600687eb093a00a424c4119928a245402f8900822f17dc54a859f05de04a2010c17b00ce079c01040e5801a0b3414780e501250456271811390da254403f894a81cb05ec072410b96b60032084c1b303aa04aa080c00d059a0f040084003801a2794031808700ce11ac0808b2909be05b40014101801a19dc41240fd801a279407e849900c6263c00140f18b1624c2077c83301e103b619e880681d31a6404c40d382f60232065c00d025e02f432984b505922402064c1990b29027601381b504750236569800c80fb13b4188868680e70154245843480e31bbc006806303e601c44f183490a460f8426888930a0a06ec3964071801a070c166806300460ddc033807d112608c44d3403f8622144a013c2990019005e0778056801b005c0138077001a01ca013c017004e038c1228017014e003405580710136040425d4027848a003435480b5077200fc06982bd02be2f5200bc0270cbe207c41589cf0e1202344818027002e249c1228921001a245c04e801b051a2c0410686ab15b5023632f881f139e009c00b8927003600341dc85f51601009e0a5865f103e273c00d800d004e020c039c2bf04e2049432a8b2f007e04244d18050804f0034051824501960884565400d80e6091400686dd004e023c0388555050a026c186804f0026138c34488370f0a) (q (ReplayFast.packedGroup 5 0x1174004808f001a003c0558a9904da038c06083c9002d003e0018033000a00d400080370a4a00ac04b83d700ae0164060826b01c5003600e801b0aa608042d6400b803a00cc01b8007158217e42fd8009000600cc01b8001107a1c2441b87650056025c080800d024a02ac0718021060e09bc02b803900860cf410940098006002409289a313ca007c02881f30576005407382050045001e01980050002000c122802b09be138c0478031013e03f2002c013000700140458005006e006c0198001048a01dc10b804b01c60094007800b0012000c0ce811f01ee006400880fb000e07ac0d98141016e051c0a48026801f09140028001006e00cc00d804b01c601dc10b800f004b2bac055400f8012002c007802d00ce007a00ec005000202a200dc00500660914000804e800b0414019800100ee012c071800501560cfc18380d30036023c433883d0e1200e200dc033006e0004122801d000a02d403b80ab067e0c1c069804b01c6025c004802500ae010c01c879b0eca2a6c0e5801f011a00a40a6802f092e067c0f98131003602b2002c00b000900e6000803715b602aa01bc2450002029a01ac00101b900ce000809a803f007c043400d80ea0032018c7eb001900be3f4800c805b0ad40064027825e0032012c0cd0019008e148800c804316a4006401f80c6003200dca7f001900663bd800c8023206c006400f91460032005c2cd00190026147800c800f071c00640059346000e006828f012500060018001000a009c006808101720a3c0378019024a297c03c85a9000e029404c8085014605843328043104e20ac4088a050e121b64048810301b62a6c02982b7032e17e40e784610eb21d7c0e880ed00f5001606c8003801a00040018091000a0204041806f00f2002400580a3017e2ab4137801b103e273c6298a1101ea01ec3af8827142e28144b8800e801700340378083000e03140058845142e1994164808480170ce44cb85f500c900260008003000a02040418009017e0244041801b01a602942cf8845142e007c074400980020014006806f000e0d240628049094d001e00682cd051e27a401185a901d6072c07f844b01c1001600080030122197c40f89cf0106006c05d801d0149000e2bd806b000a001c00080810106006c01d80a3017e00b404a865f0962209c40f8829044628144e7873b00062b2a003c00d0016028401f4003801a17d4040801f0132011c00180790b0e0b3c2bb8abd146607e40a8817915c5000e0218167186e001a000c0270012000400980030cbe20844fd80190041000e28f802500220004004802b0d06137c00687eb0005009601380190001) (ReplayFast.packedGroup 1 0x6c01b801d0066001401a80030002001c0158097158220dc41c805b10221fec00589dd15ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h61 h64 h91 h105 h107 h108 h112 h114 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u29 Z1022 29),(R Z1901 u69 69),Z2820⟩,⟨⟨(R u71 Z303 71),Z3935,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1212,(R u57 Z2083 57),Z3178⟩,⟨⟨Z534,Z4031,Z534,Z534⟩,(R u29 Z1482 29),Z2363,Z3331⟩,⟨Z739,Z1640,(R u115 (R u114 Z2677 114) 115),Z3563⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,Z1079,(R u70 Z1941 70),Z2856⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),(R Z3207 u122 122)⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,Z1518,(R u112 Z2412 112),Z3388⟩,⟨(R u65 Z821 65),(R Z1717 u50 50),Z2704,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2909⟩,⟨⟨Z425,Z3981,Z425,Z425⟩,(R u91 Z1365 91),Z2280,Z3252⟩,⟨⟨(R u6 Z651 6),Z4110,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1543,(R u112 Z2471 112),Z3443⟩,⟨Z882,(R u107 Z1783 107),Z2753,Z3682⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3907,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1158,Z2023,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨Z468,Z4009,Z468,Z468⟩,Z1412,Z2334,(R u112 Z3302 112)⟩,⟨⟨(R u7 Z700 7),Z4160,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1612 u28 28) u64 64),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3508⟩,⟨(R u115 (R u91 Z942 91) 115),Z1852,Z2787,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R u6 Z1912 6),Z2834⟩,⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1226 57),Z2130,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z550 u28 28),Z4037,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u29 Z1486 29),(R u112 Z2368 112),Z3339⟩,⟨(R Z763 u48 48),(R u1 Z1650 1),(R u115 Z2681 115),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3969,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1301,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3211⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1523,(R u112 Z2416 112),Z3415⟩,⟨(R u65 Z835 65),(R u114 Z1727 114),Z2719,Z3639⟩⟩,⟨⟨⟨Z190,Z3886,Z190,Z190⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R u57 Z2921 57)⟩,⟨⟨Z437,Z3989,Z437,Z437⟩,(R (R u91 Z1373 91) u123 123),(R Z2297 u61 61),(R Z3259 u123 123)⟩,⟨⟨(R u70 Z667 70),Z4118,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1565 91),(R u112 (R Z2484 u108 108) 112),Z3470⟩,⟨Z892,Z1799,Z2761,Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3915,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1174,(R u112 Z2039 112),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z473,Z4013,Z473,Z473⟩,Z1417,Z2339,(R u112 Z3306 112)⟩,⟨⟨(R u7 Z706 7),Z4164,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1621,(R u115 Z2626 115),Z3514⟩,⟨(R (R Z973 u28 28) u52 52),Z1866,(R u114 Z2792 114),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2840⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,(R u121 Z1251 121),(R Z2141 u58 58),Z3188⟩,⟨⟨Z554,Z4045,Z554,Z554⟩,(R u29 Z1491 29),Z2374,Z3375⟩,⟨(R u112 Z784 112),(R u65 Z1679 65),(R u114 Z2685 114),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),Z1958,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3973,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1319 u122 122),Z2237,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4098,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R Z1529 u93 93),(R u107 Z2421 107),Z3425⟩,⟨Z856,(R u114 Z1736 114),(R Z2725 u61 61),Z3653⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3898,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1144 71),(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨⟨Z450,Z3993,Z450,Z450⟩,(R u91 Z1404 91),(R Z2302 u61 61),Z3292⟩,⟨⟨(R u70 Z674 70),Z4122,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1570,(R u57 Z2505 57),Z3489⟩,⟨(R u91 Z926 91),(R Z1824 u52 52),(R Z2775 u50 50),Z3713⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3921,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1187,Z2049,(R u121 Z3132 121)⟩,⟨⟨(R u107 Z504 107),Z4019,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u29 Z1431 29),(R Z2352 u48 48),Z3312⟩,⟨(R u71 Z721 71),Z1630,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3521⟩,⟨Z978,(R Z1878 u5 5),(R u114 Z2797 114),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1926,(R u115 Z2845 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3953,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1269,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3198⟩,⟨⟨(R Z575 u108 108),Z4051,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1496,Z2398,Z3382⟩,⟨(R u1 Z798 1),Z1695,Z2692,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u7 Z1968 7),Z2904⟩,⟨⟨(R u65 Z411 65),Z3977,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1354 91),(R (R Z2244 u43 43) u48 48),Z3241⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1534,(R u112 Z2464 112),Z3436⟩,⟨(R u114 Z875 114),(R (R Z1772 u43 43) u51 51),(R Z2748 u113 113),Z3661⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3903,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u71 Z2004 71),(R u57 Z3000 57)⟩,⟨⟨Z459,Z4005,Z459,Z459⟩,(R u91 Z1408 91),(R Z2325 u105 105),(R u112 Z3298 112)⟩,⟨⟨(R u7 Z688 7),Z4138,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1587,(R u114 Z2580 114),Z3500⟩,⟨(R u115 (R u91 Z933 91) 115),(R Z1847 u108 108),Z2781,Z3735⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3931,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1200,(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨⟨(R u107 Z513 107),Z4027,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u29 Z1452 29) u61 61),(R u112 Z2359 112),Z3320⟩,⟨(R u71 Z729 71),Z1636,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3534⟩,⟨Z1002,Z1890,Z2809,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1027 u5 5),(R Z1902 u69 69),Z2821⟩,⟨⟨(R u71 Z308 71),Z3936,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z538,Z4032,Z538,Z538⟩,(R u29 Z1483 29),Z2365,Z3333⟩,⟨Z745,(R u1 Z1644 1),(R u115 Z2678 115),Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1086 70),(R u70 Z1944 70),Z2859⟩,⟨⟨Z368,Z3958,Z368,Z368⟩,(R Z1294 u58 58),(R (R Z2169 u108 108) u122 122),Z3208⟩,⟨⟨(R u29 Z590 29),Z4060,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1519,(R u112 (R u107 Z2413 107) 112),Z3390⟩,⟨(R u65 Z824 65),(R Z1718 u50 50),Z2707,Z3620⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,(R u7 Z1124 7),(R u7 Z1978 7),Z2910⟩,⟨⟨Z431,Z3982,Z431,Z431⟩,(R (R u91 Z1370 91) u123 123),Z2283,Z3253⟩,⟨⟨(R u6 Z653 6),Z4111,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1544,(R u112 Z2476 112),Z3445⟩,⟨(R u114 Z884 114),(R u115 Z1784 115),Z2755,Z3684⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3908,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R Z2033 u48 48),(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨Z469,Z4010,Z469,Z469⟩,Z1413,Z2335,Z3303⟩,⟨⟨(R u7 Z701 7),Z4161,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1613 u28 28) u64 64),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3509⟩,⟨Z951,Z1857,Z2788,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1051 u69 69) u93 93),(R u6 Z1914 6),(R u115 Z2837 115)⟩,⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u29 Z1234 29) 57),Z2135,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z551 u28 28),Z4039,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u29 Z1487 29),(R u112 Z2369 112),Z3341⟩,⟨(R u112 Z775 112),(R u1 Z1656 1),(R u115 Z2682 115),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1095 70),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3970,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1309,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3231⟩,⟨⟨Z610,Z4091,Z610,Z610⟩,Z1525,(R u112 Z2418 112),Z3417⟩,⟨(R Z840 u113 113),Z1730,(R Z2721 u61 61),Z3641⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3895,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u71 Z1993 71),(R u57 Z2922 57)⟩,⟨⟨Z440,Z3990,Z440,Z440⟩,(R (R u91 Z1374 91) u123 123),(R Z2299 u61 61),(R Z3260 u123 123)⟩,⟨⟨(R u70 Z668 70),Z4119,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1566 91),(R u112 Z2485 112),Z3472⟩,⟨Z898,Z1812,Z2762,Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3916,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u112 Z2042 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z474,Z4014,Z474,Z474⟩,Z1418,Z2346,(R u112 Z3307 112)⟩,⟨⟨(R u71 Z714 71),Z4165,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1622,(R u115 Z2627 115),Z3515⟩,⟨(R (R Z975 u28 28) u52 52),Z1869,Z2793,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),(R u6 Z1923 6),Z2841⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R Z2142 u58 58),Z3192⟩,⟨⟨Z556,Z4046,Z556,Z556⟩,Z1492,Z2380,Z3376⟩,⟨Z786,(R (R Z1687 u105 105) u113 113),(R u114 Z2686 114),Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1962 7),Z2888⟩,⟨⟨(R u65 Z399 65),Z3974,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1320 u122 122),Z2238,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z633,Z4099,Z633,Z633⟩,(R Z1530 u93 93),(R u107 Z2425 107),Z3427⟩,⟨(R Z868 u50 50),Z1741,(R Z2726 u61 61),Z3656⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3900,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),(R u71 Z2000 71),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z451,Z3994,Z451,Z451⟩,(R u91 Z1405 91),Z2310,(R u112 Z3293 112)⟩,⟨⟨(R u70 Z676 70),Z4135,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1578 91),(R u57 Z2506 57),Z3491⟩,⟨(R u115 Z928 115),(R Z1825 u52 52),(R Z2776 u50 50),Z3715⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3922,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1191,(R u112 Z2051 112),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z506 91),Z4020,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u29 Z1445 29),(R u112 Z2356 112),Z3317⟩,⟨(R u71 Z723 71),Z1631,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3522⟩,⟨Z998,Z1880,Z2803,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),(R u70 Z1935 70),Z2846⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3954,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1286,(R (R Z2165 u105 105) u108 108),Z3204⟩,⟨⟨(R Z576 u108 108),Z4052,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1497,(R (R Z2404 u43 43) u48 48),Z3384⟩,⟨(R u1 Z802 1),Z1698,Z2693,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R u7 Z1973 7),Z2906⟩,⟨⟨(R Z417 u105 105),Z3978,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u91 Z1356 91),(R (R Z2248 u43 43) u48 48),Z3246⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1536 29),(R u112 Z2465 112),Z3437⟩,⟨Z876,(R u107 Z1777 107),(R Z2749 u113 113),Z3663⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3904,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2005,Z3052⟩,⟨⟨Z460,Z4006,Z460,Z460⟩,(R u91 Z1409 91),(R Z2327 u105 105),Z3299⟩,⟨⟨(R u7 Z691 7),Z4139,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1601,(R u114 Z2583 114),Z3501⟩,⟨(R u91 Z935 91),(R Z1849 u108 108),(R u114 Z2784 114),Z3737⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3932,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1204,(R u57 Z2072 57),(R u121 Z3148 121)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4028,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R (R u29 Z1453 29) u61 61),Z2360,Z3321⟩,⟨(R u71 Z730 71),Z1637,(R u115 (R u114 Z2674 114) 115),Z3539⟩,⟨Z1004,Z1892,Z2810,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1031,(R Z1904 u69 69),(R Z2829 u51 51)⟩,⟨⟨(R u71 Z309 71),Z3937,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 (R u29 Z1223 29) 57),Z2122,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z540,Z4035,Z540,Z540⟩,(R u29 Z1484 29),(R u112 Z2366 112),Z3335⟩,⟨Z751,(R u1 Z1647 1),(R u115 Z2679 115),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3861,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1946 70),Z2862⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1295 u28 28) u58 58),(R u107 Z2214 107),(R Z3209 u122 122)⟩,⟨⟨(R u29 Z596 29),Z4061,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1520,(R u112 (R u107 Z2414 107) 112),Z3408⟩,⟨(R u65 Z826 65),Z1721,Z2712,Z3633⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,(R u7 Z1126 7),Z1979,Z2911⟩,⟨⟨Z433,Z3983,Z433,Z433⟩,(R (R u91 Z1371 91) u123 123),Z2285,Z3257⟩,⟨⟨(R u70 Z661 70),Z4112,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1549 29),(R u112 (R Z2482 u108 108) 112),Z3446⟩,⟨(R u114 Z886 114),(R u115 (R u107 Z1786 107) 115),Z2756,Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3913,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,(R Z2035 u48 48),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z471,Z4011,Z471,Z471⟩,Z1414,Z2336,(R u112 Z3304 112)⟩,⟨⟨(R u7 Z703 7),Z4162,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1616,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3510⟩,⟨Z963,Z1860,(R u114 Z2790 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1054 u69 69) u93 93),(R u6 Z1918 6),(R u115 Z2838 115)⟩,⟨⟨(R u71 Z313 71),Z3943,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2138 u58 58),Z3186⟩,⟨⟨(R Z552 u28 28),Z4043,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u29 Z1488 29),(R u112 Z2371 112),Z3372⟩,⟨Z777,(R u65 Z1670 65),(R u115 Z2683 115),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1951 70),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z386 1),Z3971,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1317 u122 122),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z619,Z4093,Z619,Z619⟩,Z1526,(R u107 Z2419 107),Z3422⟩,⟨Z845,(R u114 Z1731 114),(R Z2722 u61 61),Z3644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1132,(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,(R u91 Z1402 91),(R Z2300 u61 61),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z670 70),Z4120,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1567 91),(R u112 (R Z2486 u108 108) 112),Z3475⟩,⟨Z899,(R Z1822 u52 52),Z2767,Z3710⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3917,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1178,(R u112 Z2045 112),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4015,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1427,Z2348,(R u112 Z3309 112)⟩,⟨⟨(R u71 Z717 71),Z4166,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1625,(R u115 Z2630 115),Z3517⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1874 u5 5),Z2794,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1067 6),(R u6 Z1924 6),(R u115 Z2843 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2143 u58 58),Z3193⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,Z1493,Z2382,Z3378⟩,⟨Z792,Z1693,(R u114 Z2687 114),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R u7 Z1965 7),Z2889⟩,⟨⟨(R u65 Z402 65),Z3975,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1321 u122 122),Z2239,Z3239⟩,⟨⟨(R u6 Z635 6),Z4100,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1531 u93 93),(R u107 Z2427 107),Z3433⟩,⟨(R Z870 u50 50),Z1746,Z2728,Z3658⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3901,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u71 Z2002 71),(R u121 Z2941 121)⟩,⟨⟨Z454,Z3997,Z454,Z454⟩,(R u91 Z1406 91),(R Z2323 u105 105),Z3294⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1579 91),(R (R Z2511 u50 50) u51 51),Z3495⟩,⟨(R u91 Z929 91),Z1826,(R Z2779 u50 50),Z3725⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3929,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,(R u112 Z2054 112),(R u121 Z3137 121)⟩,⟨⟨(R u107 Z507 107),Z4021,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R u29 Z1450 29) u61 61),(R u112 Z2357 112),Z3318⟩,⟨(R u71 Z726 71),Z1632,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3524⟩,⟨Z1000,Z1886,Z2806,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R u70 Z1938 70),(R u115 Z2849 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R Z578 u108 108),Z4054,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1499,(R u112 (R u107 Z2409 107) 112),Z3385⟩,⟨(R u1 Z804 1),Z1704,Z2700,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1974 7),Z2907⟩,⟨⟨Z421,Z3979,Z421,Z421⟩,(R u91 Z1360 91),Z2276,Z3247⟩,⟨⟨(R u6 Z647 6),Z4108,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1537 29),(R u112 Z2469 112),Z3439⟩,⟨(R u114 Z878 114),(R u115 Z1778 115),(R Z2751 u113 113),Z3675⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3905,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),Z2011,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,(R u91 Z1410 91),(R Z2328 u105 105),(R u112 Z3300 112)⟩,⟨⟨(R u7 Z694 7),Z4158,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1609 u28 28) u64 64),(R u114 Z2586 114),Z3503⟩,⟨(R u115 Z937 115),(R Z1850 u108 108),(R u114 Z2785 114),Z3742⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3933,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1207,(R u57 Z2074 57),(R Z3155 u93 93)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4029,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R (R u29 Z1454 29) u61 61),Z2361,Z3324⟩,⟨(R u71 Z732 71),Z1638,(R u115 (R u114 Z2675 114) 115),Z3546⟩,⟨(R u29 Z1013 29),Z1895,Z2814,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,Z1905,(R u115 Z2833 115)⟩,⟨⟨(R u71 Z310 71),Z3938,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1225 57),Z2124,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z548 u28 28),Z4036,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u29 Z1485 29),(R u112 Z2367 112),Z3337⟩,⟨(R Z761 u48 48),(R u1 Z1649 1),(R u115 Z2680 115),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1947 70),Z2863⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1300,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u29 Z599 29),Z4062,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1522,(R u112 (R u107 Z2415 107) 112),Z3413⟩,⟨(R u65 Z830 65),(R u114 Z1725 114),Z2716,Z3635⟩⟩,⟨⟨⟨Z189,Z3884,Z189,Z189⟩,(R u7 Z1127 7),(R u71 Z1988 71),(R u57 Z2920 57)⟩,⟨⟨Z434,Z3984,Z434,Z434⟩,(R (R u91 Z1372 91) u123 123),Z2289,(R Z3258 u123 123)⟩,⟨⟨(R u70 Z664 70),Z4114,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1550 29),(R u112 (R Z2483 u108 108) 112),Z3469⟩,⟨(R u114 Z889 114),(R u115 (R u107 Z1789 107) 115),Z2757,Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3914,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1172,(R Z2036 u48 48),Z3096⟩,⟨⟨Z472,Z4012,Z472,Z472⟩,Z1416,Z2337,Z3305⟩,⟨⟨(R u7 Z704 7),Z4163,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1617,(R (R u114 Z2593 114) u122 122),Z3512⟩,⟨(R Z972 u28 28),Z1863,(R u114 Z2791 114),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u6 Z1920 6),(R u115 Z2839 115)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3944,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u91 Z1246 91) 121),(R Z2140 u58 58),Z3187⟩,⟨⟨(R Z553 u28 28),Z4044,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u29 Z1490 29),Z2372,Z3373⟩,⟨(R u112 Z781 112),(R u65 Z1673 65),(R u114 Z2684 114),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1099 70),Z1952,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z391,Z3972,Z391,Z391⟩,(R Z1318 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4097,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1528 u93 93),(R u107 Z2420 107),Z3424⟩,⟨Z847,(R u114 Z1733 114),(R Z2724 u61 61),Z3645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨⟨Z446,Z3992,Z446,Z446⟩,(R u91 Z1403 91),(R Z2301 u61 61),(R Z3263 u123 123)⟩,⟨⟨(R u70 Z673 70),Z4121,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1569,(R u112 (R Z2487 u108 108) 112),Z3488⟩,⟨(R (R Z924 u27 27) u51 51),(R Z1823 u52 52),Z2768,Z3712⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3918,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1181,(R u112 Z2048 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u91 Z503 91),Z4016,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u29 Z1430 29),(R Z2351 u48 48),(R u112 Z3310 112)⟩,⟨⟨(R u71 Z720 71),Z4167,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1627,(R u115 Z2639 115),Z3519⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1875 u5 5),(R u114 Z2796 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),(R u6 Z1925 6),(R u115 Z2844 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 (R u91 Z1258 91) 121),Z2161,Z3194⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,Z1494,Z2396,Z3380⟩,⟨(R u1 Z795 1),Z1694,(R u114 Z2688 114),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u7 Z1967 7),Z2901⟩,⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1351 91),Z2243,Z3240⟩,⟨⟨(R u6 Z638 6),Z4101,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1532 u93 93),(R u112 Z2463 112),Z3434⟩,⟨Z873,Z1747,(R Z2747 u113 113),Z3660⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3902,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u71 Z2003 71),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,(R u91 Z1407 91),(R Z2324 u105 105),(R u112 Z3296 112)⟩,⟨⟨(R u70 Z679 70),Z4137,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1584 u93 93),(R u114 Z2579 114),Z3498⟩,⟨(R u115 Z931 115),Z1828,(R u114 Z2780 114),Z3733⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3930,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1198,Z2060,(R u121 Z3142 121)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4023,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R (R u29 Z1451 29) u61 61),(R u112 Z2358 112),Z3319⟩,⟨(R u71 Z727 71),Z1635,(R (R u115 Z2645 115) u123 123),Z3530⟩,⟨Z1001,Z1889,Z2808,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u70 Z1940 70),(R u115 Z2850 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨(R Z579 u108 108),Z4058,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1500,(R u112 Z2411 112),Z3386⟩,⟨(R u1 Z811 1),(R Z1716 u50 50),Z2701,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R u7 Z1976 7),Z2908⟩,⟨⟨Z424,Z3980,Z424,Z424⟩,(R u91 Z1362 91),Z2277,Z3251⟩,⟨⟨(R u6 Z648 6),Z4109,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1538 29),(R u112 Z2470 112),Z3441⟩,⟨(R u114 Z880 114),(R u115 (R u107 Z1780 107) 115),(R Z2752 u113 113),Z3677⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3906,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),Z2017,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z466,Z4008,Z466,Z466⟩,(R u91 Z1411 91),Z2329,Z3301⟩,⟨⟨(R u7 Z695 7),Z4159,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1610 u28 28) u64 64),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3505⟩,⟨(R u115 (R u91 Z939 91) 115),(R Z1851 u108 108),(R u114 Z2786 114),Z3743⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3934,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1210,(R u57 Z2081 57),Z3158⟩,⟨⟨Z527,Z4030,Z527,Z527⟩,Z1481,Z2362,Z3328⟩,⟨Z735,Z1639,(R u115 (R u114 Z2676 114) 115),Z3550⟩,⟨(R u29 Z1019 29),(R Z1900 u69 69),Z2815,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
