import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1153060608667254972) (lf 155655) (lf 155655)) (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 15369674949) (lf 6376087639)) (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 5436448837) (lf 59930162274341)) (node (node (lf 100615985504407) (lf 1105960) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 51132995624981) (lf 15906726091)) (node (node (lf 14832607389) (lf 123155503644696) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 15101272217) (lf 62129722695761))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 131956428636256) (lf 22542605918217) (lf 22542605918217)) (lf 127007486173379) (lf 1843297)) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 8707854109071898132676) (lf 57731273482311)) (node (node (lf 48932092846103) (lf 15301927012) (lf 48932092846103) (lf 48932092846103)) (lf 11511308765289750265880) (lf 118761551593620) (lf 68727060930605)) (node (node (lf 14966579351) (lf 15704342568) (lf 14966579351) (lf 14966579351)) (lf 12819308721) (lf 999920078253801626) (lf 141303419314353))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 15638077577) (lf 123710025179297)) (node (node (lf 46732801155093) (lf 12080685108) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 16040714439) (lf 62129454243941)) (node (node (lf 7969714099905612644488) (lf 12080783412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064487963) (lf 122060287959190) (lf 139104127590605)) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 1153025970829459616) (lf 68725718556749) (lf 8120893496))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 120410416455883) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 15436128358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973625493) (lf 132506252353741) (lf 136905372803301)) (node (node (lf 1286173) (lf 15436226662) (lf 1286173) (lf 1286173)) (lf 12685107381) (lf 14564384981) (lf 61030076833839)) (node (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 139103322218701) (lf 1925307)))) (node (node (node (node (lf 548899) (lf 141304224686305) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 136353804124246) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 7315497029) (lf 486444291670442020)) (node (node (lf 118209782145171) (lf 12214919222) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 48933972254741) (lf 68727060930667)) (node (node (lf 2214846487) (lf 131951596797976) (lf 2214846487) (lf 2214846487)) (lf 4228309023) (lf 1794139) (lf 4169459615997977296944))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 57728185999399) (lf 128658162139236) (lf 57728185999399) (lf 57728185999399)) (lf 14027382981) (lf 53332555800657)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 11215841098488869093392) (lf 5302214727) (lf 4058752127208773959718)) (node (node (lf 48932092846101) (lf 15704580202) (lf 48932092846101) (lf 48932092846101)) (lf 12416639129) (lf 52232775720983) (lf 132507057873125)) (node (node (lf 53328528793625) (lf 100067638165556) (lf 53328528793625) (lf 53328528793625)) (lf 17248542881) (lf 68725987057755) (lf 8892402629997261095088))) (node (node (node (lf 237585) (lf 3211543) (lf 237585) (lf 237585)) (lf 10994520702001000833058) (lf 1044953874094915720) (lf 141302345474265)) (node (node (lf 86321931657363) (lf 12483338298) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286643) (lf 62128917192783) (lf 62129454243881)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270248416591036442) (lf 1777753) (lf 9298240007368015970476)) (node (node (lf 3422871587) (lf 123157516910646) (lf 3422871587) (lf 3422871587)) (lf 1597507) (lf 123709890978005) (lf 141303956185273))) (node (node (node (lf 385041) (lf 3260715) (lf 385041) (lf 385041)) (lf 7315365933) (lf 129207314784459) (lf 7181492323)) (node (node (lf 47830433718291) (lf 16107217008) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 6107603027) (lf 1117024664621465828)) (node (node (lf 4093878293) (lf 16107315312) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 136904298930391) (lf 132507192090855)) (node (node (lf 88255274414894044026257412) (lf 138550948364346) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021443) (lf 8265136760400524181660) (lf 68726792364093)))) (node (node (node (node (lf 1597573) (lf 17249018097) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 12027736550504384708614) (lf 123710025162911)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (lf 12819243183) (lf 14832738507) (lf 128108474179749)) (node (node (lf 7896026202252887867526) (lf 14228185172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 414377900465750036) (lf 59930565189709)) (node (node (lf 10805829787) (lf 12214255656) (lf 10805829787) (lf 10805829787)) (lf 12819292335) (lf 423388948615282762) (lf 141303419363565))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 57727112224777) (lf 128658296356966) (lf 57727112224777) (lf 57727112224777)) (lf 14027382921) (lf 436900847076114464)) (node (node (lf 10403111059) (lf 1187845) (lf 10403111059) (lf 10403111059)) (lf 16174686381) (lf 14027448523) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (lf 16711622837) (lf 423386749323591702) (lf 139104127639781)) (node (node (lf 10805829785) (lf 119858847760436) (lf 10805829785) (lf 10805829785)) (lf 12685025441) (lf 51133398294557) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102815948431523) (lf 58829979623499) (lf 141302345441489)) (node (node (lf 117110136283283) (lf 14362386518) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 14027448525) (lf 66527500738601)) (node (node (lf 10404224882845128286226) (lf 14362484822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504365) (lf 66526963769431) (lf 7584211051)) (node (node (lf 11476967587) (lf 131953610063926) (lf 11476967587) (lf 11476967587)) (lf 6644342851) (lf 121510733455565) (lf 140754200232120))) (node (node (node (lf 647215) (lf 3211577) (lf 647215) (lf 647215)) (lf 12684992683) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 47830836371475) (lf 16912523388) (lf 47830836371475) (lf 47830836371475)) (lf 279253966913945638) (lf 5839151171) (lf 59930564976683)) (node (node (lf 10537361557) (lf 16912621692) (lf 10537361557) (lf 10537361557)) (lf 12685058205) (lf 136903762043033) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 13758931139) (lf 1826911) (lf 68726725247036)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 138553095848026) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14430101703) (lf 1008928926708973726)) (node (node (lf 1712273) (lf 3342685) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 15906513101) (lf 127558718357668)) (node (node (lf 18143619768341) (lf 14630838362) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119913) (lf 119311307415701) (lf 68727060930661)) (node (node (lf 10671579287) (lf 14630469672) (lf 10671579287) (lf 10671579287)) (lf 12819341497) (lf 14967087323) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 3837138962656239321096) (lf 131957099724906) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 15638077637) (lf 123710025212113)) (node (node (lf 46730922074131) (lf 10201636888) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 13893198023) (lf 127558852591782)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 122610110881943) (lf 132507057823949)) (node (node (lf 15100813469) (lf 128654940913716) (lf 15100813469) (lf 15100813469)) (lf 17248493745) (lf 68725987057749) (lf 2039929))) (node (node (node (lf 1286277) (lf 3277089) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 15033475168) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524986900) (lf 16174948559) (lf 15638257893)) (node (node (lf 120407194837147) (lf 15033573472) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 53332287332377) (lf 7584211023)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 5570650179) (lf 139103053766813) (lf 2072811))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 5436448843) (lf 59930162520133)) (node (node (lf 84023517438318590189256710) (lf 1187975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091751) (lf 1744981) (lf 495455339819909162)) (node (node (lf 12684894365) (lf 102264782405656) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 16711885013) (lf 1080995317913796782)) (node (node (lf 1026919682631049348) (lf 136353669906516) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125907840311491) (lf 6510338135) (lf 16980484317))))) (node (node (node (node (node (lf 286727) (lf 141304224751857) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 125908377247941) (lf 6376087631)) (node (node (lf 1695903) (lf 3162439) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 6241787981) (lf 486445941139456068)) (node (node (lf 118208171548823) (lf 12080021511) (lf 118208171548823) (lf 118208171548823)) (lf 101167352037526) (lf 46734814781461) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 125354526933016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341807) (lf 136904298930329) (lf 62129722499121))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 57727112241189) (lf 136354475212896) (lf 57727112241189) (lf 57727112241189)) (lf 127008023044291) (lf 53332690051161)) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (lf 26941189365801) (lf 1695823) (lf 56631493189671)) (node (node (lf 18143619751945) (lf 15435874311) (lf 18143619751945) (lf 18143619751945)) (lf 12416639157) (lf 120960574849172) (lf 68726792429645)) (node (node (lf 14966841503) (lf 16107044904) (lf 14966841503) (lf 14966841503)) (lf 12819308705) (lf 1810525) (lf 132506789224625))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 138555109113976) (lf 32438613270563) (lf 32438613270563)) (lf 1044953874766020804) (lf 141302345490641)) (node (node (lf 46732801187861) (lf 12214255621) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 16040845519) (lf 66527500755045)) (node (node (lf 7969822190145161576596) (lf 12214255633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32439015923739) (lf 118761685827734) (lf 139104127590573)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (lf 1153025970829394080) (lf 68725718556701) (lf 66527433523256))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 129206509478091) (lf 7181475939)) (node (node (lf 7822230220957885309060) (lf 15704342533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 16175079633) (lf 16175145189)) (node (node (lf 1946378261) (lf 15704342545) (lf 1946378261) (lf 1946378261)) (lf 12685107373) (lf 136903762043093) (lf 7449960527)) (node (node (lf 55528894308389) (lf 128655343566906) (lf 55528894308389) (lf 55528894308389)) (lf 111063963566275) (lf 139103322218653) (lf 1794235)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050865) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (lf 4058562945784431853606) (lf 7315628109) (lf 486445941139210276)) (node (node (lf 118209782210711) (lf 12482723847) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 414379549934633028) (lf 62129722712141)) (node (node (lf 2080595991) (lf 136349643374616) (lf 2080595991) (lf 2080595991)) (lf 12819325111) (lf 52233044189211) (lf 508967238280806448))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 14564253893) (lf 53332555735073)) (node (node (lf 3025491222364862709779) (lf 3219847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702701) (lf 6375989319) (lf 468430992672604198)) (node (node (lf 3246879172297385738248) (lf 16107044871) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 16711622839) (lf 47834326425623) (lf 139104396091627)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 12685090993) (lf 53332555816989) (lf 9445818464107209818288))) (node (node (node (lf 368657) (lf 3277079) (lf 368657) (lf 368657)) (lf 10994736874783114616866) (lf 1044953874766020744) (lf 123709890961569)) (node (node (lf 99516071190675) (lf 14227767301) (lf 99516071190675) (lf 99516071190675)) (lf 31339638579237) (lf 62128917192781) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 14227767313) (lf 50031738724379) (lf 50031738724379)) (lf 279255615845777434) (lf 53332287348821) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 125356540198966) (lf 6644129827) (lf 6644129827)) (lf 4765294659) (lf 123709890977997) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (lf 3984766962290204688420) (lf 120410416439491) (lf 6913024067)) (node (node (lf 30238650343447) (lf 16643981317) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 5704933443) (lf 1925227)) (node (node (lf 6241361941) (lf 16643981329) (lf 6241361941) (lf 6241361941)) (lf 103916399665309) (lf 123709622509721) (lf 132507192090831)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 9298167940976811278492) (lf 8389492828)))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (lf 13893165251) (lf 122610245099727)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 15906480331) (lf 130307497435301)) (node (node (lf 7896026205551489900678) (lf 14362001415) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 414379549934518292) (lf 59930565189677)) (node (node (lf 10805829783) (lf 12482723880) (lf 10805829783) (lf 10805829783)) (lf 12819292319) (lf 423388948615282714) (lf 132507192107217))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 131956831289446) (lf 57728186064937) (lf 57728186064937)) (lf 15638143175) (lf 436900846807679008)) (node (node (lf 84672462880915) (lf 1089553) (lf 84672462880915) (lf 84672462880915)) (lf 1080961229026328720) (lf 14027448519) (lf 130857454854342)) (node (node (lf 84122774184073) (lf 16912449543) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 396364601467912214) (lf 130307900350669)) (node (node (lf 123705863954585) (lf 123157382692916) (lf 123705863954585) (lf 123705863954585)) (lf 17248526513) (lf 68725718605901) (lf 811059))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 50033081278531) (lf 123709622460577)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 123709085573325) (lf 66528037642281)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 53332287348761) (lf 7584211047)) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 139103053766869) (lf 136904768684216))) (node (node (node (lf 9961593105864873607174) (lf 3227961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 1053955576194228418) (lf 106993846205060452603936802)) (node (node (lf 47832446984211) (lf 139271) (lf 47832446984211) (lf 47832446984211)) (lf 279253966913945622) (lf 5839151123) (lf 58830516477995)) (node (node (lf 12684861595) (lf 10200875032) (lf 12684861595) (lf 12684861595)) (lf 16980091061) (lf 15101272277) (lf 131407411994831)) (node (node (lf 810742502000967812) (lf 126458065109076) (lf 810742502000967812) (lf 810742502000967812)) (lf 14295802051) (lf 53332690034775) (lf 68726725247036)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 125359358771296) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15503843527) (lf 1008928926708908190)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 14832738501) (lf 129757741613220)) (node (node (lf 13745439023113) (lf 15033171975) (lf 13745439023113) (lf 13745439023113)) (lf 66524279119897) (lf 121510330671253) (lf 62129722662989)) (node (node (lf 12819095707) (lf 15033172008) (lf 12819095707) (lf 12819095707)) (lf 12819341489) (lf 14832853195) (lf 132507057856689))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 3837174991453258285064) (lf 136355146301546) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 15638143173) (lf 141302345490653)) (node (node (lf 46732801122323) (lf 327685) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 119307280490633) (lf 327697) (lf 119307280490633) (lf 119307280490633)) (lf 34638710399019) (lf 119311441649815) (lf 132507057823917)) (node (node (lf 15100813465) (lf 131953475846196) (lf 15100813465) (lf 15100813465)) (lf 17248493729) (lf 53332555767837) (lf 66527500640313))) (node (node (node (lf 1417349) (lf 3178789) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 15301640197) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 252230719546621972) (lf 132506252353743) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 15301640209) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 66526426865689) (lf 7584210991)) (node (node (lf 55528088969251) (lf 119859250413626) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 123709890928845) (lf 2072795))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 5167996997) (lf 59930162520101)) (node (node (lf 84023517546408279781031942) (lf 10200743943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107859607) (lf 51133264076883) (lf 486447590205374506)) (node (node (lf 14832378013) (lf 116558433779736) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 14564368537) (lf 1080995317913600174)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 6510338127) (lf 16980484285))))) (node (node (node (node (node (lf 286739) (lf 141304224751841) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 128657222615126) (lf 56628003282983) (lf 56628003282983)) (lf 8412670172895966150788) (lf 6376054863)) (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 7315529805) (lf 486445941139456036)) (node (node (lf 118209782161559) (lf 12080701492) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 51133264076869) (lf 1941613)) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 16711884953) (lf 508967238281003088))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 138553498501216) (lf 31339370061863) (lf 31339370061863)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 5436465227) (lf 495453140528414790)) (node (node (lf 48930482233365) (lf 15436144742) (lf 48930482233365) (lf 48930482233365)) (lf 101717107974297) (lf 990910679573102740) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 16643981352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248542905) (lf 53332555817045) (lf 9445818464107210014928))) (node (node (node (lf 9739988966106397196292) (lf 3326229) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831877675) (lf 972891882010476680) (lf 123710025113761)) (node (node (lf 83417800140907063963435012) (lf 12214902838) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279256166205636650) (lf 999917878962077846) (lf 9298240007368016167116)) (node (node (lf 6644080675) (lf 117659958689846) (lf 6644080675) (lf 6644080675)) (lf 1153025970560958624) (lf 105180088500219139439820828) (lf 66527433523256))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 120410282221763) (lf 6778806339)) (node (node (lf 1237015) (lf 15704563818) (lf 1237015) (lf 1237015)) (lf 103366442524836) (lf 8855446076609906966672) (lf 16712016101)) (node (node (lf 4093878299) (lf 15704662122) (lf 4093878299) (lf 4093878299)) (lf 12685107357) (lf 119311441764505) (lf 7449927759)) (node (node (lf 55528894341157) (lf 131953878499386) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 139103053717709) (lf 138554170359994)))) (node (node (node (node (lf 1204357) (lf 17249050849) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 123159932829786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12027664488512300269574) (lf 123710025195679)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (lf 11879702699) (lf 14027432139) (lf 130307766132933)) (node (node (lf 6715326495144419672198) (lf 12483354682) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 414379549934632980) (lf 62129722712109)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 12819325103) (lf 51133398278219) (lf 508967238012370992))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 136354743648356) (lf 57727649128485) (lf 57727649128485)) (lf 15637995717) (lf 436900847076180048)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 7449731143) (lf 495453140528185382)) (node (node (lf 3246879176145877778440) (lf 16107233392) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 136901614297241) (lf 423386749323591750) (lf 132507057873101)) (node (node (lf 10625473221738958618640) (lf 116560312827956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685090977) (lf 51133398294605) (lf 9445818464106941382832))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (lf 102816082665643) (lf 1044953874766004360) (lf 141302345474257)) (node (node (lf 99516339626131) (lf 14228168788) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 12396644407632502292496) (lf 66528037642341)) (node (node (lf 50031738740763) (lf 14228267092) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 66526426882133) (lf 1957999)) (node (node (lf 3615787041520735256611) (lf 126456051843126) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 5033730115) (lf 139103322218715) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (lf 11879686315) (lf 129206509461699) (lf 6913024035)) (node (node (lf 47830836387863) (lf 16644087928) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 5704933395) (lf 59930565173323)) (node (node (lf 6241624093) (lf 16644186232) (lf 6241624093) (lf 6241624093)) (lf 139100906021045) (lf 16711885015) (lf 132507192090799)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 11953868503918561476612) (lf 9298154428528259072156) (lf 8389492796)))) (node (node (node (node (lf 1335431) (lf 17248952545) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 131956025983066) (lf 127005875364007) (lf 127005875364007)) (lf 14430036163) (lf 122610245099679)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 14027432133) (lf 129757943210180)) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 121510599237829) (lf 68726792478797)) (node (node (lf 12819112095) (lf 14227767336) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 414381199000682522) (lf 132507192107185))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 2066251531580122365960) (lf 136354877866086) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 15637995657) (lf 436899747296051232)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14966989007) (lf 130857454854310)) (node (node (lf 101715094462613) (lf 16912539772) (lf 101715094462613) (lf 101715094462613)) (lf 16711622809) (lf 423386749323493398) (lf 130307900350637)) (node (node (lf 15100813471) (lf 125356405981236) (lf 15100813471) (lf 15100813471)) (lf 17248526497) (lf 68725718605853) (lf 679987))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 58829174300739) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286613) (lf 132505178595533) (lf 132506789404901)) (node (node (lf 87421711769747) (lf 14630920282) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 66526426882073) (lf 62129856897103)) (node (node (lf 93469629776035) (lf 138550679928886) (lf 93469629776035) (lf 93469629776035)) (lf 5570617411) (lf 121510733455517) (lf 1153058409375531192))) (node (node (node (lf 1302673) (lf 3277113) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 47832447049751) (lf 1187847) (lf 47832447049751) (lf 47832447049751)) (lf 252231819058266134) (lf 6107586627) (lf 495455339820105802)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 16980091053) (lf 136904298930389) (lf 131407411994799)) (node (node (lf 1026915284114751620) (lf 128657088397396) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15369543875) (lf 6510338139) (lf 17249050861)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 15503909063) (lf 1008928926440472734)) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 31337759301653) (lf 15033491552) (lf 31337759301653) (lf 31337759301653)) (lf 66524279021593) (lf 120960776315076) (lf 62129722662957)) (node (node (lf 14966579355) (lf 15301640232) (lf 14966579355) (lf 14966579355)) (lf 12819341473) (lf 14967070923) (lf 141303419347121))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750325256) (lf 138554169589866) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 15637979273) (lf 123710025212065)) (node (node (lf 29139004497941) (lf 1089576) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 16040714443) (lf 130857387475110)) (node (node (lf 119309428007061) (lf 1187880) (lf 119309428007061) (lf 119309428007061)) (lf 34638710399003) (lf 122609976533143) (lf 139104396091597)) (node (node (lf 8264866511433774596240) (lf 136351522422836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295642878112) (lf 68725987057741) (lf 8121024600))) (node (node (node (lf 1679493) (lf 3227941) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 15301910628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270245118056103956) (lf 15101206733) (lf 16175145191)) (node (node (lf 837756402579759250) (lf 15302008932) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 66526963769369) (lf 7449960551)) (node (node (lf 55528894275619) (lf 123157785346106) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 139103322218709) (lf 2072763))) (node (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 6241755211) (lf 55531981545509)) (node (node (lf 100615582834835) (lf 10201653272) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 48933972369477) (lf 495454789460115498)) (node (node (lf 12684861589) (lf 117657945423896) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 136903762026649) (lf 1076488969238724782)) (node (node (lf 25841275035683) (lf 119861129461846) (lf 25841275035683) (lf 25841275035683)) (lf 14295867589) (lf 6510338079) (lf 16980353213))))) (node (node (node (node (node (lf 548883) (lf 17249050873) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 6376054815)) (node (node (lf 927837191354318982) (lf 3227975) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 6241755205) (lf 468429893160960036)) (node (node (lf 100615985488019) (lf 12214255623) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 51133264076821) (lf 62129722712165)) (node (node (lf 2214846491) (lf 128653061865496) (lf 2214846491) (lf 2214846491)) (lf 4228309039) (lf 9150593986187843240088) (lf 508967238281003056))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 3422773267) (lf 3252619) (lf 3422773267) (lf 3422773267)) (lf 62125695672361) (lf 5436465223) (lf 495453140528414758)) (node (node (lf 48929945329673) (lf 15704342535) (lf 48929945329673) (lf 48929945329673)) (lf 136901614297269) (lf 1761367) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 16912449576) (lf 1318945) (lf 1318945)) (lf 17248542897) (lf 53332555817037) (lf 9445818464107210014896))) (node (node (node (lf 684626317392527492) (lf 3162391) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831861283) (lf 1044949476048404616) (lf 141302345490593)) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 1712209) (lf 66528037642343)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279256166205636634) (lf 122060220711062) (lf 9298240007368016167084)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 1153024871049330848) (lf 105181121517887267174711324) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3244331) (lf 253969) (lf 253969)) (lf 7315234853) (lf 129206375243971) (lf 6778806307)) (node (node (lf 30238247673875) (lf 16107044869) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524820) (lf 5839167571) (lf 16712081641)) (node (node (lf 6241361947) (lf 16107044881) (lf 6241361947) (lf 6241361947)) (lf 16980091067) (lf 15101272279) (lf 7449927727)) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412128323) (lf 139103053717661) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 141303956250849) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 125358956118106) (lf 100617059360931) (lf 100617059360931)) (lf 12027736546106338197510) (lf 123710025162959)) (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (lf 11879702695) (lf 13758980293) (lf 130307766132901)) (node (node (lf 7895918115861830975622) (lf 14227767303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136309) (lf 396363501956268052) (lf 68726792478821)) (node (node (lf 6375596059) (lf 12080021544) (lf 6375596059) (lf 6375596059)) (lf 12819325087) (lf 51133398278171) (lf 508966138500743216))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 57728185999397) (lf 138553766936676) (lf 57728185999397) (lf 57728185999397)) (lf 14564335815) (lf 436900847076180000)) (node (node (lf 10403094675) (lf 1089543) (lf 10403094675) (lf 10403094675)) (lf 16174686383) (lf 4058707078566841499718) (lf 495452590436827174)) (node (node (lf 3246879176145877762056) (lf 16643981319) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416622745) (lf 3468384250458863616022) (lf 132507057873069)) (node (node (lf 10805829789) (lf 117659824472116) (lf 10805829789) (lf 10805829789)) (lf 17248526521) (lf 68725718605909) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 1663051) (lf 123709890896033)) (node (node (lf 117108525670547) (lf 14362001413) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 12396716465226540220432) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 14362001425) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 48934106603545) (lf 62129856929895)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (lf 5570601027) (lf 123709890977949) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3326257) (lf 647199) (lf 647199)) (lf 11611234469) (lf 129207314768067) (lf 7181459523)) (node (node (lf 47832447000599) (lf 16912449541) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 6107619411) (lf 59930565173291)) (node (node (lf 10805813403) (lf 16912449553) (lf 10805813403) (lf 10805813403)) (lf 12685058221) (lf 14564384921) (lf 132507192058063)) (node (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (lf 11953940561512599404548) (lf 9298167940976408625308) (lf 8389361724)))) (node (node (node (node (lf 1597575) (lf 1157563659344281824) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 136354072559706) (lf 819750800901554310) (lf 819750800901554310)) (lf 15503777987) (lf 1008928926708973774)) (node (node (lf 1450129) (lf 3277149) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 14832771277) (lf 129757943210148)) (node (node (lf 1253401) (lf 14630469639) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 121510599237781) (lf 68726792478765)) (node (node (lf 14966595743) (lf 14362001448) (lf 14966595743) (lf 14966595743)) (lf 860289795624386718) (lf 423388398255423514) (lf 141303419363561))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 3837174995301750325284) (lf 138553901154406) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 14564335813) (lf 123710025212121)) (node (node (lf 29138736029715) (lf 10200743941) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 119307817394327) (lf 10200743953) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628740248) (lf 423386199232135190) (lf 139104396091621)) (node (node (lf 10805813401) (lf 126455917625396) (lf 10805813401) (lf 10805813401)) (lf 12416589985) (lf 53332555767885) (lf 6577340466))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 15033171973) (lf 117110136316053) (lf 117110136316053)) (lf 270246767524986916) (lf 15101206735) (lf 136904835916005)) (node (node (lf 102815008792731) (lf 15033171985) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 66526963769429) (lf 62129856897071)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 139103053766861) (lf 1153058409375531192))) (node (node (node (lf 1433745) (lf 3277117) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 1679437) (lf 57731139264581)) (node (node (lf 84022336846697872777953286) (lf 1105937) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 279253416822489110) (lf 6107586579) (lf 495455339820105770)) (node (node (lf 10805813397) (lf 100065759117336) (lf 10805813397) (lf 10805813397)) (lf 16980091037) (lf 123709622493337) (lf 1080995317913796814)) (node (node (lf 1026919682161262724) (lf 131955623329876) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 117111747289283) (lf 53332690001999) (lf 17249050845)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 128657893703776) (lf 31338833174565) (lf 31338833174565)) (lf 118211393151171) (lf 1004422578034032798)) (node (node (lf 1812111379) (lf 3309923) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 15906611405) (lf 1892455)) (node (node (lf 48929945346069) (lf 15301640199) (lf 48929945346069) (lf 48929945346069)) (lf 11511308765289750364184) (lf 120960776315028) (lf 68727060930637)) (node (node (lf 12819095703) (lf 15435874344) (lf 12819095703) (lf 12819095703)) (lf 17248542909) (lf 14967070875) (lf 132507057660081))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750308872) (lf 136355548954736) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 15638143185) (lf 123710025179345)) (node (node (lf 46731190542357) (lf 12080021509) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 14966972615) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 12080021521) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487979) (lf 122060287959238) (lf 139104396091565)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 1153025970829459632) (lf 68725987057693) (lf 8121024568))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 7822230218758660702340) (lf 15435874309) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 270246767524872212) (lf 16174948557) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 15435874321) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658617006051033448476) (lf 123709622509781) (lf 61030076833871)) (node (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 123709890928797) (lf 1925339))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 7315497035) (lf 59930430971941)) (node (node (lf 118207768879251) (lf 327687) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168998) (lf 51132995625029) (lf 16040960235)) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 16711950553) (lf 1974385)) (node (node (lf 30239321546787) (lf 123159664394326) (lf 30239321546787) (lf 30239321546787)) (lf 15369609413) (lf 52232909938767) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad25c5c1b90bc619625c4c6c9083a28d25b2c42516c92e1e24f80650bc61d2a0acc1590b412e162118b830d66151c3b8876f0216021a5c1c01d08461acc35c8771042d2e0624d840496ff1dc43d64b7d812a02644a889590ad219725bdc7db0bea285a5bcc193033e0f0a2ebc5d90bad2dde2c0865c96eb0dcc1734b7388361aca5b8c5650a852dbe307865496db1ebc14987a496d7073c1724b69876a0b925b3c60f083215125b2c76f0d652d8e3828694969f15345844b4d8be618ba5a5c4010a492d160fd86b496630c243e84b258b721faa575c8eb15d60c245928121116e2ca62c287d2964f16143e84af58d2a1ffc28e4aeb91d6048445b858515ea230c57587d301ca2c9c1814af595ea2d8a592c6bf0dca1b7c5924aeb824222dc57a88bf004e00941968aeb11852c6e2c287d695eb048445b833301ca16143e988bb15ea1b7c5948b1b11852cbe19987d0965715cc28f47cb86361f02090c7cb11d6048418e88ba82431f2c09088ea908f211c4548854962f10742254aff8052009457f4ac986c20b92090c1210f811f2e0728ac901de230c3e58121162e2d3a58cc355068d2c5e58b8b0916312c5e58b8b4c964b237c56a88da962f0c243e988ad16062a9414d839f05ca073c36f82188f97039456480ef11861f2c45f832b168e2b1c46347cb959203bc46180e502421f2c195811716952c2e27785f30b251f2e4618b250f96201c5a388ef118e2c2c45f8aa503f62c5a592c8c3100e0cac4778b47118e2c2c45f8af50fa52c2e0138a9e95eb1afc0138023154a07ec5854ac9919e0394564856d06121f4c08b86df11760c4418b88c315ea22fa564c8cf0ada2b243e686df1682237c45d88c3040e2caa564c8cf0ada233c09080e500520094409880711ae23bc598881111ce0a0c2a184bf080e107456488de963f0c9c3e94121968a048258ec73900c92b0e36587be82432b0c47588cf01ca156c4658121155210745924ac3919e04842a480e515862d04461854901ca04845618b1f16552b0e2a4881310222cbc46b88e711962b0c554841911be101c564c7531592230c58e86ad0d9222ea564c32b15921f4c593c6bf03f62c9a5b1caed117d2d8638287ec96bf1cdc5aec4010d292d6e39e873f02ee01925acc73d0f5d2d5e39c87ae96671cf45994b558ea62d4e33086a496a319843554b4f8612045c5a58b4d917e0c5c45d4b4b954a2c0c59c83910f9e2d2c36f88de969722b4010869f043200640e782e505d20dc42bc80dc969319843a986c10d4d2d1e1c58300968b03bc46185490aaa154c47588d71687204c5a0c32b0fa12cfe20e86b2967b0a6c0434b3b8db61f3259cc3270fa12cde19887d0966b18242a04b1f963e23ac2ad8b1d11952cce39f8064963b2aa420e8b1c96632bfc4654b2f8ab6156446b881311d52cb637387cc96571f34594c6bf164f009c0118b0a964b237c3df86cb11752b0e2ac8ac28d5f1d743574b2387fa1472590c2bd05e12c7e0fd8aa116392136454884c963b237c10388ba9637081c46f412f804a008c097484f9156213a58cc57911952c5e195802700462c2446588bb04762c5635f85790fa52c4e1fd8b1188be0f8a587c37306460f02586c2e30d352c2e11d88ba961300a40128b04960f100c0324b0589ce143a581c32706010fde1fb851c96031d0c0324aff8b72144a57ec1d104a92bee2b48af990261f3257bc5630fa52bd619588ad00422a94574829b043200640e782e505d20dc41cf80dd15e7158c3e84aab805200945554af186621f3a577c56d0f992bb6013802515d70ad416d4ae986460c02573c4e30cb92b9630a854695c715a45514ae186ea019256fc8070fa12b762b687d295b719a456cc75d0d492b563308ad495af1c6446d4ad58052009c3434ad38b521fba568c6610d0d218e4538862959f201c566c32b0f9d2b2e15b82da959322c4456832b060a0e4c1c88086958f0adc562c027004a0b6a561c8cb158310745544abf8dc62af6200844c95771b5c3e64ab98af21f3255bc331156b20443e74887914e221a559c6690f6d2ac6200869a8bff13bc2ff840b0a592abe1918aa6955b101c3524aab89d2143a554c5610a852a9e1b983c6954b0c9c1814aa3901e1f32550c41d0dbe1ae2434c8a510d12a7e15b835505ad2a7615a830b05b52a6e33086849533034428f4a97880614641758371152b0dbc0324a9389d21eda141c5630a810926141824895231a6434b849d0e760192545c4c115152a3e33187070ded2a36331870f0de92a2e14f8086951303d40798a84950f260406089b2950b08241058a6194c2002a541c0b50a192a060eb869a94ff0fa43414a7d81de0bca53dc20705e1207e40f80bb103a002a535c00b03ca29aa2ebc5d700c929e62b7854294ef20e453ac051103e20b2539c74f0d4d29c640d80bb14df20640054a6d801629ae0288819115220aa534c8a91031299e366868494cb222c454889094c7107429f4a6180e62074455883894bf20e40394a5d820a150a52dc6c70f7d296636687be94af29143e04a5581ae1482529c6c70f7929464db86c71375293e4f986c713ed29362a48a451497100428e4a49949228b451a86c1147d29265248a270d8e28aa524c6c30d9a28ca523ca010aa2286a522ca45148e27ac2a889ee948f155c2a689fe948b27e4504854b1445) (q (ReplayFast.packedGroup 6 0x2e42601cc2d12d230a44b88c3112da168c04c80970f821efc35f8c03187f1ebc61ec7050fd5300e2a48c3112da18ec4ac8c030aba24e2616cc2912e230c44b685a3185a18ec61a8b909877252461cc3550fdd30de36987be986b0c243df8c338da624f25c8c097012a2e443f74c2d80f201d46164c31822a01e403a856306561f44617c63b185b166430d4c2b86561f4a614c11500f201d42e985dd0c35309e3a786690d49308e05a8c22984b04145b84c2387ca1482610c1e31535045602b8053022a16642f44c1f83c61a1a60ec5570f79306e04c80970f5a1ffc3d44c198dce2bba60bc6cd0f7930563828682982710744b04c1192c2303e04c8093181b107436f856d08952fd60eb8bed81820b6a5efc6bf0dca257449e8b398cc218de10386a6822b04544a685a30c6e18ec304895509d22fd44b687d10f9a301c4b08b3912821b945ef896112ba198435f8bed128a302e15a87b697db1d4c04c8093065a24e4060851117da1a9259ccb39128a24f460586e512b9302e10386bf0cc22f7c3a986a6980f1b7c3e64bf5929a0454304895509d22fd44a08637180e251418787bf0132024c35f844b083a2584604c6cb1279301e2d18c03127230162ad8bac980702540498c01820a2ffe194814697f7156c3e14bf9812a024c184831b17f52fd608a860912aa253431d863717ea168c5fc4bfd812e025403b8075155e0e5c1e14bf989d22ffc5fe8bf897ff025c04a8309154d2ff604c809501261efc35f844b089a14f41f28141016a14425fdc939020a051a5fcc7c10ab624e2557c097012a2aba5fac11500ae014c2f786090bd9045603c80750c3a18dc08a4be7840e24f208ac94d12a22f9c4b681150b462fd449c89510a9a2fde5d487c097eb153404a8093028202d45de4be780f201d45f3863b0c392f9e5f387d097df0d3c3f74be7822a25444a685f10b4602540498053116a2f9c31d8bef17ea24e40a080e100361f3404c809300f223e402b88b50dca101436f842708892fd65f7894117e7153c5d74bf18dbe2582568c1e315a12fbe2738b390666251449c8beb81de2faa5f6c3e517d3101c2224be780f201d430e411580f201d430e80e5129a254427385f1022a2fa44b64115929a17c431d8be701ca2544273811512722fae2a78530822b02540498053116a045407e832d01c2052208ac095012601d447c8115015a0cd40a44be7812a024c03a88f917ce2fac4b68b3902260ccc0a44beb81ca2f944a84be98a9a14c25f3c0e512a201d447c80ad022a2ce44b68be58a9a2f8e273853097c303bc2984bdf8dce25a25e4c4e70a15299e33187070d09145e223836d87ca143a05cc0b906da145c4b88bc912da15fc4ac8a670fd52f662fc862c977b139c2864a678b722ef228bc0b506da299c28b87db17b225525eec2130d792f6e10986b897b325942a480b912b22f544a686630d0a2f1c5ebc57912d9145e28b87db12a9145e04c809500f201d42c48bd70a2e157c30f865a97af162405a85490132025403c8075129a13a42b3861f0cb6168c2864a6792ca0db405a80b90cc61f6c4aa8bd712b22014404896d14ce25a25ebc6630a92202c4b48bd5129a15e4533896c97ab13a45e7c5a50a190db64b2870f0e0e25c44b4880b0e0a259438389690132025c03c807706d92f264b286630d0a2f1e368893c978b139c2dc850c97870af41794bc1843a1e1a5d3c32705c920ae36187bc90371afc3de481986460f1a3f8c3090f8104f636887bc817302e44b68549127a1b445e7813c83b713c4537413d827a02e44b6893d0da2078c4a081d70a921fc406b82e8827b02e44b68bc9127a1b440f1894103b607844b28549129a2f1c09e89590b021fc65e1893886db2e9c3d586dd0ef904f6331894d09ce149c0eb85490c42161c1b6850b0a1a1a0405a82e905d604f41a787f112e10db633184e70a9223d445880890b7216ec4b880511056206c40c813d178a0b941f4836d0016252416287b6827b04f419282eb178225125e9cb2512b12f46404880097932f244a84bcf86121f0a5e6c2070d552f265e4856f12712f2e27584ed14d92f2649e80b912da1b442a48bc2978f198c38883eb0d052f0e18e87c4817324f40f1894103ae02e45e18bc70ada25425e3c549177a2f16273850f016a0ba25e1c327128a15e42b6894d12a2139c5e14ba78132025c3828707174d2f0e4b286630a92143c05a82eb069e2efc4a4836d12e202fe38787ec817324f40f1894103b607840eb89650cc6152447a88b10112014c45a856d12a215e42bf8585129a256449c83eb07d2139c05c850d0b760144415881b1032002c04d80dd05d20c9c4a282c10f6d02e647a88b1011202e405f8a6c97830db44a48bbf857a1eda5dec57912992eee2a487c09773198c38386cd0d052076455881c94ef29dc0394bb7817a0b62582c0c116092ed63ae86a69767139c2fc852c976320ac0284baf89ce2eb6060850c975715243de4ba9863a24f2537c81b14dd2e9e3d78968974b1df43d54ba381820b625d0c245048e164c2c8814b029e11642288a6c94f3041453c4b9f8cc62e76387868294cb299422d488b9152222a5cdc3df091e10125ccc1cf05f60ba25cbc6610cc628d43b48a3a972b0b6c16e8b9386122e461a783c696af13845ab4ae186ee2b825c7c499092a1a525c6c7710422) (ReplayFast.packedGroup 6 0x14e0298579153a25a43958bcd00a6149c5f4c6e717492d5638787ea953b1cac5e6896112e2014c54e852717d230ec4ae86610e322d5432483e50d052d565e689610e56014c54e852716aa2fa635f8ba48c9302640498be880a725c408a8099012a014c02b85ef0c9215fc32e46498e562f342938099012623e403c85a30c92203c4b48c6b18922572635c6e5089a112c1fa842698bf1a54623c4e70a96314a61dc57918bd2f365e687df01112f3636f8b7d0f9a20444b28b7d179a25c44b48709183f168c3f54bcd8e56022404c80930b9a174c4ac894d09ce152c2fc8c72953b015c54e4b7d80ae312c54ec0530afe15e42f7472b81121f6c39548b183c62a72395c8b10e5625b44a8805300ae158c2b485ee9163168c0448971116225043f18c3a91632df4395896d022a25442a088b10b46311c290853f179a2512608c811166d2f364b8840706621f4c1748bcd0d2225725bec1150e5625b404c809500a6015c63585ee91631cac4b68115116218844098b7c91632544395896d022a014c02b85ef0ac622c429f4c038cc21b1460f48b18ac60cac3e888111822303c4b4840712c22d5462f895c8e57254408a805300ae312c4588c7f0f7a1cac2f78c0312c2320e2b08a628e57045404c809518121cac640c81512d131fe04481150a92150408289390aba156c63cc9590b922532458c115013202540298057116231fc63c89610f7e1f0460185490cba17ba63fc8b1128a045404c809500a6015c61683150bde24e42b5865c98f325c42d1872b12d222c43f58099012e1c143d587af0ed21b5463f89649813159c32e48b1928a31e4604811511621f0263fc70f12b930264a28c79181131f6334875d0c6d31e6395896900a6015c61688150bdd30264b08c090f7d314635f8c1c98971f6c0444c038d8625742b08c5091631524531472b8e56158404487db11612f5e1c082f291631cac02980570ace17ba395c11518261cac2a08105127222c44a6855b0f7922c604485c912b215743de472b982625143df83131279022608a8099012a014c02b8bd7011217a42f6880d0cb90226601895d17ae045462585dd12b202244b6872b12d21b3463c89610cc21d4c4584c7994c62fc44a8472b97ae04543958c7914c6254263dc1e305b531e639586dd011225b462585dd12b215444aa85f309de2f5c04c809318e714b4203844a974b026404988f900f2112c22683f3084d1cae5d2872a97e315443de4ba59016312a395c08912da2584601895d0cc21b0c62585dd12b22f5c08a872b11631a943de84070aa214fc4a8472b8132025c3a6875d0f561cac4b2408998e6312c2ee8959180625745eb8955022a168c2fa87dd0fb21fe43e6894912ca1afc5d2896917e21d44383866311ea02244588b550dee101c5d0853f09de25425d2c099012e01dc03c8b3b174931de2778c758cc21eda639c7f7189531c63608b5498db1b7c3e94c4b980625745eb81150132025402980570b4625c42f5865d102a312a60dc099012e1c1438787a90ed22592601cbd71836014c02b85eb0bda300c08a8c6d12da3144638894117f21efa638c11514c625b404c80950cba20544b489610802148406b893d12720c7452d4bf9985a2fe44a24c6f873e0b92636c099012a31ae409865c98d31b5c35a4c0397ae306c02b80530bda25544a884ef0c020264049840118ce111435f86e5080e25b449e852d0f7e300c18c894098bf1b946334c518d7e319a60dcc5f18a225a43718c1a98a331444068c689827026404986bf0d8e304c2254c6997ae014c02b8c690bd1314662f8bd7022a026404a805300ae19742f48c5112d231a66348c6698a3026404b8c5098d31afc63486d912c131a63a980990126100422284070d4a19a43ec896498cf100404c80930899317e62f87d900ee01e43bd4c658db21a52631c6d916b9317e5eb81150132025402980570e6e317c2f48c618dc62d7262fc8090cb9317635f8b5c98a70f942854bd797ae314c2bf896c954f025c04a8331154d316e37187ae98b3198c3424c5785e62a24178483b907601ca629c54918a61f0262ac6d50d29314e5eb864918a62abe557858112712abe18a831b128a2abc4a04c5386122f5c32485a3172225c25ebc95500a6015c2f48bd70a2a15844ac85f50a9225442778099012614b4203881b088d314639b87aa989f0e045e14c4780ea23e406b80d10219310e38487ea987f02d416c4c2f83ae1a12614c4ef17c1300e04a80930a92155455ec93901ae0cbc0a44a69801629a442a4115957a045403c80750c3a172430f4abd822a30bc55e8c4315e625b255ecc2f180630a44b881150b460c24623896d0ac230fc4b48a59157a257261fcc3f189b1afc3df4c3f8132025c61f4abd8132024c3df86bf1579311e4a285630f9a1afc6238543080e2f344ae86e10dae25a44b0893d0ea6081c3564bcd8d7e1fac38c89690db624f44b086611799311e2b187cd061225140728c4712ba1b9c625c96918931c643f54c478d7e1b8436b896912c224f43a9820705ea1ecc3534c4580ea23e409a80ad021930be03c8075185d30464088969127a1b246084c439806251408a8c2d0f821efc2a48c41927a30c604c80930d7e1b44226840112b930b604a809306120c3c18a89411272159406b8148980730a44b885a300f201d46018309185e))) (q (ReplayFast.packedGroup 6 0x16943db850b0cee1ef26adc319135a26cc4da8d598da230726abc4ef0a6135566aa8313063226a26aac98f061e26426a9cd53141a18044ff4d538bea17e44fe4d5196f6288a6a7ca230b52285a6a6c4b5097e112a6a5c7c10f7e291c3688d499336351e2a889969a8b23ac511892f12d628fc4c5862f0c5a06ac0d48d438996132453b4d4181b234fe1b882e69a7b03bc29a4d3b9a76264418e89769a770c5418989729a73273c38789ca9a6f065c0de4d358e8e0194201869a9a670a6414e81d48423084435e4d318dc61a52697c6dd0d6534b625f84bb07c534ae021803f0a8511d625d84749a5312fc2134bb58cd22ed2693ca1f0b52284a692c74f0de9348e63f8b9c9a43198c3414d0f9a1e28e43878a2a991b00bc6464d1f8102187230cc02f005a0ba230bc6190106185a68ec07f00f6187268dc1a1021d34661fe84449a2f0fcc222492d99f624b268ac6cf0da628b2689c5210a3e126c2f5817b1a2310f40a44d0f8e121c645144d0d91da25b40324d0b934a279c4de891d1459342650d855d130533fe4988cff0e32341e50d85a9141d34164e5891d135133f64fe85a913fd33ee67d89ff0aaa2602480c90119fa1faa681c52102fe1472680c109060133fe4988cfd8fda0d544d985a9136133ee2a8855d12f924d6459855111f1246600c8918926330e43f58719136924b65118a090aa6262a494c9b3135e15444de492580c20572490c04300821af2482c1d1120924760f18a9e9233034448ac2e905ce09e40fa490192021faa488c57918d924362bc89098dca1f4a482c26f03e524064ee85a913b523f60f08a9a803f23a400f48f991a2243247bc8cd121123964628904916b23c448048b391b223f2456c8ed11f122ae47288f69153230445648a7917222aa452c8e11151227e46e88a6913b22f4452489b9192227a43cc8d5113921ce45a889a810f22cc43c403d805600f2019c8af006500860108872808f00ac0234023811600d40114017802e021a00ac015010d004e0098086803f24b400f490d922a007a484c911003d2416484801e920324d400f48fd923a007a47cc931003d23de494801e915b241400f48ab91fa007a454c925003d229e490801e914b240400f489f921a007a44ec919003d226e47c801e90f323dc00f407d80fa007a03dc07b003d010e021801e8083010400f403d807a007a019c033003d21ce456801e80ff01fc00f403f807e007a028c87900a1002e43c800a90df21e4437484590f22112412c89b1049209e4528826904722944114821914e2082432c8a710e52176453885c9083229c420483f915620fa339c8a90ce520d645488648ce722743394831913e19ca028c83500a120be4178050904f20c4028400b904e002a412c8250015208e411800a904320840054cf98d8e33de36589a2952f00c454b4b85802e2e125c1c01717052a2601b8a88950b00e45424cf594ae288a679c31b17f529363dc8a4c97fb0dcc5fe4be98af22fa2357c6690d5d33c636c8c9c98430ca46474b8b8d8a30825c4c6d317112bb64068b8a899b0c3c57640f9806e03e20d6c08d0359031e01280c68553023c15441e9804e07a20f3c02703cd03ee01b80fa81ef00dc07b420d80720832206c03b0819104601d8410881f00ec20743ef80520fba1f6c02907d9011604884cc8047008c02244cf8122133a062c025018933be3728adc99db0cc45644aa7900e2a9a5c0c0311701109e021842689cb026427240db805a036a06fc02d01bd037601680dc81c300b407042b3812e0aca023c03d008d092612d8248837b02540de4a8b80862a2a086c03f0219043e01f810e822700fc0894111807e044210dc0410435085e020821681c700b407141f9805e07e210cc04104311016018840483eb00bc0fa41f7805e07da0f9c02f03e531ae2478c6a973700c45cd4ceb8aa21f02674c7a7096e1eba673cbe112f533961868a7c99c710742b3844299c3159c29f4cd18aba1f2a41cc16f078120b62aa87c080e733543b18073107222ac4168cd10e2e1c540284cdf8aba1f0266ec3f507c5336e1ff869c99b313bc4f54cd78e5a1cbc0324837906e01ca66ac5bf19a70d743f74cd18fda1fac1ae835b0b7a014205ec0bd06ba0b62667c16b05b120ce028889b106533363008ccb89de14b2664c5a913d932fe15a80ef197d331e2d48c42998b06e41e14cc38cc227c240ec81d0015330618487be90ff229c43f487d915621f265fc30d05e932f62d487ea997703bc4bd4cb98e121fb265bc4dd0cad32d624c844499670c3c3df4cb187ea1a52656c407195932be52287bc995b131c2224cab8e321fb2654c7b10d4d11b623683e2994f13bc4f64ca5902a138c3d64b1d87fe1a523a3c73b16391d163a280630e8d220e454888299471a14345866507d9328615e8381068d327e1098306993b106c35c4c9b8bce17940324c998bc2178c03245f78bee18cc253852c992f0ebc1cf82fe886b10d42a14c958a962f22649c6c30f7d324617482e502fa0372647c39302020c02646c0310d312cf60208b3c991700b4018852099130adc15a89c0990f158c28f4c859262021a63fc6610cc628c241bc8a9106d31ae1ef8472979b15e450b4b7d805a00c42914649856e0b5a029cb7d0e56022402985d30b9a25642d1894d09ce152c2fc852d18a6192254ec1191779) (q (ReplayFast.packedGroup 6 0x19bc3388854908b19d46a986e50fb22bac4dc89ad136626c4273854b0b4a1434285852d0a6216442c9862f013a0f2c228814b02320fbc062884511012bae3ec82b715d615246038dbf09ce152c50f8dc1956628726dfc9ed13e627d42778ab295d70adc3ec8d531b7e13bc57589ef1236235c4ab8a1f0f9e0c243db85310cde19c419a8981018203a45de82d914de16c42d68351176136fe15b89ed09ce1f3c184833512fe03046d4c50f05b60f940eb869895d70adc3ec84ef15d62acc4d08dbb159a273a575c6751aa636fc60385850cea36fc27782b70f7214b4298840715d6368435c829d0f6e0f5c6d48acd042d36a614e803b191a00740df81cf1b521a5c40e87310e6e22143bd84a3081d36fe27788df0a5a00ec15b89f30b4a12043db46a18cee2ae43504dbd93aa36ee1c0830b1b73081c5904ab98dca2ae26dbcd8f12e936d637086969b672d044e24db18a9236be37287cc9b5b0cd43eb4dab861629ea6d4c09b01e603a4020821312ed368e3ec8a309b431b5c35946a18cee1a8451289bf1486282c6d089a68d431a844c789bd125220ee41d89bb1ab71b4c3de483b90362d7a350c6a11412265c18c87bf0d7e1b4c2008d5b140d1a866a98da30f6220ec4cd89a50aa214b43e587bd080e25cc35f86a10fb2267c35986b9053a2d7c3bd84b7080215ec221483b9aa6368c41d8a231b4f0c643df8c370d7e2d7c510483b9b4225b447687b11b0219a43378671146a20ec2a4892d08021b6434c86950e8209ec6868c9b1b4b0354292483b946a0adc296853101ca20ec36c8407146a1ae40fd8da517b6274c18582f09b4b101c51a86b90d660a743ec892f11d62d7c3bd84a3097a3694456809b1ad520ee20387d912d624bc475837f070a0e041c189d3193e1b6435c86b3042a2d7c3bd84a3097a20ec410809b115a36961fd83e29b470adc6d18d931331368e15b87b709de283450b8da18aa2363618c87c09ab71cdc34a4d4b8e6e1b545ae46779aa60ce433b8d5b145e286c4da8a01141e0adc2778d4b145a1edc3ec8a290cd2289c6c789830aa62f846c389ca9a97352c4ce4d5b867219dc6ad8d8d137e290c6a589a69b1b363450489971a9626ba6c6cd8d131e26f4494813c9b1b36346cc89991a96285a6cfc385070629da6ccc2b71b2713bc3db4d8d8cc636443318d4b1b031f6451d4d4b8632352a6adc4f91aa6356c5058997119e253c48989fd135e27fc0f182b70fb2281433187b709ee13d46be89c507020c2c17882f30c920b6c0ff835306a22084537882f107a169c0638119023e18ba6b6ca07065635b45014d5b89f2356c4698917133226c450c81e3056e1f6450986630f6e13c42798d81138e0e0418582f105e6192416d81ff01de0d4c0638823108536063dc832b179a1f426b6c6db0f9d356e2778d5b0a9235b44df82b7180e35de63a8a369adb15242778d6d1366154c4ba8c07136e19846cd8bbf135135b62778d770aa60adc6c687b69ab713bc3dc8d811b2626fc499896f11de269c15b81e30f6e14c433286671ada16ac2d38d5b1b1e26326c9c4ef1b2636643db82bd1afa26a26c9c4ef056e1edc6c981e30cce199427787b91ada16ac2d3852d0a62360c01d8aeb1ab636326cec57d1b370cb43e84d8d8cc6363c6c64d998cc6365e3ec89b89b2b053c5364d938cc636463ec89a09adb199c332866109de14b429885930b222bac0a78d6c9ab70c5c0748d5b0c91363e2be8d6e9b1b1f644c34d8b86560c026c4c841105d361e19589109b0b15e46034d83812202343194d81944a35dc4d94d7f8cc61eda6bec32b1af715e43e8495592aa005c009801510f135a62968481890218b26b2c3ef00162202240c3d7094e143428580bb0902359233ec2b70f6d19de33b8d530cfa27744eb88c71216277c4d589db13b21694274854b0a162ef42c9859107d2030c05d852d0a6235a40c587b702a20ae441088508cfb354c33e89ad131e26cc4da88bf120624fc4d889af0b4a13a42a5850b0b2616441f583e90296053c29684a91ad21edc16188211ada223441786c508ba1c4c47e4d698cc2199c6b6467d856e19f44f889eb13f627b427787b70cc6359e3ec89f48cfb0adc6a9867d11b6247c50d8a01141e1694277854b0f6e142c5de859107a202ec23d852d095235961f7887b110629bc336840e8cfb0adc6b284e91ad2266c49d88bb11fe265c2d2854b0f6e142c330867d133e359c6b14d699ad215246bd89ff0ab235bc4be4d7b8a92153c2a589811adf0cd43e84d6989d2354c6b48d6f1af328946bbc2b70f6e198c6bac7d9143d359e1848d66908f06240a5814f035a211c07b4d73835a35c641388589adf169427482b70f6e2aac5de85910cc2199433380bb0a5a35b601d84a91ad7103c00588889ad3078c27489ff1226253c46782b70f6e358c33083091406359e36f87ce9acb28344cc89fd1aca0c2418b8b2712fd359627381e30a96254c48b88d31ac70adc3db82db0c92199433380c301760d445378bb11ac316dc1f5850a9abf1174410888c9abb27bc4f685f313d519de6a986769ab70d445364677948a19dc4fc88eb144624bc5168a1713ce26f42d284e9056e1edc28686650cce21562c9862f013e058c0608a6f029a21540d646778cee27744eb89931ab2277a33bc7c11ab6266c4ce8995131e265c4cc82b709de) (ReplayFast.packedGroup 6 0x380e2b887cd0fa21b5c1968a1d1b7627221b6c7d9143e2acc50e86d706da1a626b1c1e31ac537de2d28d6789d22b6241dc1bf0cee20ec6fb8d669c0316ec2db8a749bff0c646e4c2b71b9137de41d83191bf637da6fec3191bf7155c3e04df985b6140e3d885030d0d37de41d831913f637d63df87c10d7e1b4436586d30aba27c44f989f712f6107459f87370ee21ae434b81cf14f2085a6b3cd6713f6286452185f50b4a13a44778933056e1edc56c85910b2626340a5814f029a15c423c8dee9b2f0f441f74bcb83b2077c5e54d67856e359c4fc88eb125e25ac50b84e90b4a17d43db85930b22052c1edc14f029a3604151c3db174219c422884570dda20745378bb114be0d440ef82a304d511e61ed86630cce20740058857111e06b43188479094a11726b3cd6713da365c5078df38ada36ba6f8c4eb09da29ba6cbc2b71b2e198c3ec8a129bdb15c46b74d9783c61edc2b687cd0fa21afc18486870a060b6a6b3cd971bda359c27485a515b215b46f7c7cd0fa22d0419a898312ee1b5c6dd89849bdb15b46f64a6994d206b26f6c2b70f9a1f446f684e90b4a2acc56c833513061b5c4c24ded93e21b5c19589f31b76270a6cbcd971bda0c242b687d09bdb078c15b8ded0ada198415b82db0fa237bc0608335180e26126f7cc0713e537b63db84e91acd365e15b86630f6e13a42b681e30f9a1f4435f832b14ce270c4fb8dbb0db627ca41dc995133213a42d285f5107626945d6c5570a1a1f043e5862f016a0c246aa8973034e15bc579c105028520ee4cc89950b4a13a441d87d1066a25cc56cc559175920ee2a485710a1a03044b941bf8cee20ec0df8a251336286c4d98ad91bd6288a56cc5630fa237746ba86bf0612158c15b899b03c6198c61141bf907619dc0df89b5137e365c4c7866315e626f436887bf0f7a355418e854912ea04142a18ac1080e2b644db4dbd9b8e1edc6c8c4f710412bce2b187d106120cac4d482bd07020bcc59080e5040e150c20e89b6837f20ec33b81bf1b222bcc6de8deb8632378a6f0c2db016a147c61185a30f62164a579caf31b7b28bc6d1c7d914512bce6d186bf0d8a1b3c6ee8af29b4736f46d18a431bc228da6d1cd811b4637862b18c069b7b36ec6de8a4313aa158c5a04dbd9b0219840f182b70ac637843e84d91837e36444d341bf907619dc0df899d1b7a1afc6ee89a50d8637644cf4dbd9b7a26942b187d11bd6301c4cf4deb8612158c33182b70eba1a94203854301ca2f5c19589909b7b198c6de899f1bca1ef46f4c55d12e604145604de59aaa1efa6dec75d0f7a15242ae89730d4a1efc2038a5d1aa906fe41d8677037e28bc6de86bf0da237745214dbd83c6299c5208dcd1486158c59d87d1146e0cac6de4de18612308a0dfcde1037e1afc6ee8a2d1a2a1b145794ddd8ac61f32579ca3f1bba28d21e7c95f124629da0dfcde11bca078c5338663056e1edc34383cf15e60b6c05181be95e70c24185831715e6274c4c58565020a376c2a184bf1842186a0dfc1e30cc61a1c01486850e261c4438286eb056e0ce461186490ac615941a7835311da25b4497896b147e200441785e71936208415881bf048e07340fb81ff04fe274c12b80810722379e0de83c29bcb28b42b187cd0fa21b7c5138dbb0656272a6f1c6d10f7d37866e686bf0da21b2c6ec8a269bbf078c6114ddd8dba3762611c68718460b6a6edc5651baf04142a04dc78cde369e27a87b6955b08141008a609077371c41d8a251336288c6d389b29077371c33b883b137e269c5218319155a2b0c51b4dcf8e523182556c6d90f7e1b4c5208c8315822d946eb483b955a263c4de87d9137220ec4db86cb0eba19a43de855d12ea1a943df8407184a355241dc6d9107615242ae897516bf1004560841d0a4204cc224483b9076263a556cdcf155a2d7c4b688ed1bab10042b08dd496bf2d7c2a48c8b0802319c6eac51d19361d0c34a4b5f8f7a1b2c3638b5f13452ab66e786bf1baa1524556896d134a36ec6c089d30eba19a435284070a7e150c0d081050c36011c25a840108892ab62a486bf0f7e15743718d55063225cc4d187d9020a1d4c4d085430cd22ab26eac6bf0f7a26946dd8d8113a61d7433486a5080e10042b08aa91a061484084810501b5373e6e78dd51bb2152464582b7146a267c4b08319080214742908c9b016a1d0c16d81d70d3937566e78dd51bb3320c5608b3f0986375e0d0861a9bab28d46c6899e9ba71a6434a8dd184f607ca6e7c6bf0db228d44cf8dcd86321efa422c8450a3d372e08283009b930d440ef82d69b8f19dc6e2c5631b5d370e01c82b7158a080410e88210c920d4c4174dbf8f6e16442c98ab30cd611e4252814b08ba35a64458bb0908b147405a868d05b21a861a788008cef354c33b86750d4221144fd8a19144a26fc49988ef1416169415b884695d71b9456648478a96139c6b487b6908b211452288471412265c6c689ae908f21145228d5315d626b44c789b3137a26c427385a50a621f042c9862f063a0c4c4234aeb9aa621145228dbf15d6266c511831919e936fe4cc8d8d142d2bae15b8675090313bc3db852d00762bac3e08319132a22ec2404aeb807627e4475848090ab1ef44de44818b4a1202422cd53108a27ac467891313fa26bc4ff84e9056e169437287d9140a1f342a487b70a1a)))) (q (q (ReplayFast.packedGroup 6 0x24746e48649158a0e0c1c0838518721fb42de8e571cc60d2456280bd0b7a2ec441b85fb106a209c42585a303b239bc12587b700e61c2437884f107aa03ec257862b025a088411886a91c96321c6b689c49c97270c4f88e4b13d539c62c48e709ce7158c2be897c9ce30d5432481d9056e0b646e48ac507060e1461c8cd50fda16f472b8bb1104e20d442180c701461edc1a48e6f8dde092a736c90f1b1e23ea728c9c312f639444f54e6b88021a72734c54913f228b4733c4010a411046082814480030e0c1c282b706aa30e466a87ed0b4616f47328ac50c92372416c891d03b229d44198827016a22144218e670a92188c31488310aba031c00380a30f6e00042088a5e9063147c4fc44118f7e15443658411106201cc37684ae9ccf0adc1aa82d9016a24743e089f916be28b2732c35512d6252c33b895b0f8215245254e638c923724730c1d914d9397e27980a50a6139661fd851c9caf0adc6e482d9104e027c42981529cab06b42fb4e43856e048c1aa8e4307ce235c4ab899b1caa39640368e57056e0d5472f82d918720d1c06085010a0e062c4c085311bda27fa72fc2b706aa39760c783469cb339544cd8589056e0d5472c8317130237b44ff84e70f6e1fb41a286ef1cb71f7c50f4e5992ae235c7274e57862e26046f689ff09ce1edc61c87ed068a17042e186ef03960984419886b0495393e15b83551ba2372461c83470b82393c4268bb09cab266c511831919eb288c4cd895911b213e43df87c119ea1afc36586d30ab6287451089811707389c5b286a1167e040c07f8b830ee2005401f4e5381860b72728c5711bad393e15b8dd105b2392605d81529c87048c1c08e4307ce266c7248317139238544c04e49856e0d547248ba31301393637387d49c970cac6774e49933638ac48e8a1a9c8f18142964e45968225da6d9cded1b65390e72183e71335390e1c084f907ce272451183190f821efc67a855b0d9626043508a1c9c83092c1a443e78b7230e20dfc83707ce297a091c1bf024638fe3ed89be9c7b26ec3a989b69c7726e43a889ba9c6f1b7459f43e797620f9c40e4e33883a151a716c5f917c5048e0df81230fb628926b1ca1d0eba287a565ca210ea2287a091c1231c5a269c6b1898d1c662b2c5214e3589d613b440e4acb862e156456581e3145e38d457589d51c6e282c2fc8e3989ce2f8271bc1e3145e2bbc36b8db9146d38d61c08aeb13a92b2e18b80c1159538ce2ac87ca9c63074c1294d63934e358c18c8a4306122c9a6b1c9a71bf6290c19a8d6303c628bc717c6e50f9d358e32489a71bf6290c1a8835311de25bc49982b71bda282c2fc854b09ce38bc3db8d630a6214b4517884707ae1b942db8acd1762275417881ff01e629ba717cded1416139c2a588ef12de24cc1c089d5159a1b946b18a2e9c5b1f6c0df4e2b8b0a36ba714cc171345389e2b7841d0a8538762f885f91c39389610984251c05388e045808f047d388627680bb0a190f9e27583e70a15387e37187a69c3b2824082856f0a81386e2a58bbc9c33231470a88b89c2f15b46034e158b0a2d02709ca2b0ea228a2708c54b09ce14b401d88469c1f0cd419589769c1b1e1c3c282a51a85382e2758e098cde1eda703c4e70f6d374615b835301860b62091c1bf02461f6c6e84e05832e0f0a701c017002601026e8c9fb1123269c52183191121371634c8695039e37426afc7291131344639a869a96bf100429148998daa1a5a448c7bf0f821afc36886cb0a9215442ae8a2f146e282c5af898c90771c6c26587848cef078c324448383c61a2a151c2d90f8202d42a4851e824706fc2c487db13f6269c15181230be217e4505856305061f4407282b706562f5c4ea412393f6269c1518123090628ba2e3ca410ea628da241c9fb056e371450586e5159a27541c082f31b1e03bc4c6412393f6269c09182a386160c5c4ea8d9d1319048e4d389fb0906078c15b864905b60d3c1a983510546069c091837f07020f0419589d4890715241b6cb4113aa301c6dd8a36824702d44d381a7024626342be83350a4234443eb42a391de25bc31786330906014444c85c682470adc0d3812302320bcc4ea8acd06561afc1e382a1047d06fe33b81bf054626b44c789b306da26f42ab8c1d0f821b2c6aa831d136e25d4350c41d14f10db64d989ad0d4226b44d989b106da37cc4da46a18a9215643e8833512e90db62fa893f120622fc1b682c505861694274850b0b26164431683e907d60d0c0a58341094a29bc4488bb1099e078438e82a704d50db62fa8903117e169427487b70a16199433386630b26164431683eb029e12946af42a3837e19dc41d8a2506da288c4f7899b141a37ac50d831909d21a8415185f11c0a14342a4855b1c062602702c5f113de266c6f58a1b063203044c087c10a92380e4cd87bf0d7e1b2c3698a1d1442107459f87370ee21ae42a28697039e041410b42a393de28344cd8deb14361a8418c84e9056e0a8c16d81d7189a1a646d8c3e50a210a8e4f7899b1bd6286c35089ef0176030c50684e912ae235c48d82b70f6e164c2c8814d054635d2350c99b056e168c18c87bf0f821b4c2838a2105b21cdc3504d798ed21aca1b6c1bf107627bc50684e9133619dc1b68309062e1f442b8898086db28944cd82b71af2286c7018981018236c416d81d706d9) (q (ReplayFast.packedGroup 6 0x6240d64e9d870226a41958383070a0dfc2dc893f120622fc3f787eb069e0d5c1ac83c1034e3a742ac8ea914ea297c2fd862e9d531c8c38f89b51cee26ea74ec5b912ea37b44d785f90a9618ba6bdcdfb1365353e59089a8817b04643174073817a048c6bd8073062e0c6418580bd0246353c50689c9144626046ce8ea89a9f01cc18b830b017a048c74e8d4f0316271c6ce897e9a9f01cc18c8123017a353a664c5b91991353e6a78c3880e702f409180731af7266c110c18b133101ce05e812300e635ec1108eab13de0adc1aa86491b920b6448e81d703b202d450d8a0d12ae235c48d82b706aa0ce44808c390e0a122c2d185b5105e321c4ff84ef0f6e0d1c34b814f0dae20843358a1c9d573a9c5064221941a288c1108ea89af728341c089c91d560cac7538d7b13dd3ab620086989d570d5432481d9056e0b646e48a230cee28344ab88d712360ce44808c39091616d4419886b1142390c7318dc7186e1c9a754c9ef1d4f16bc61c4073817a048c74e807303163a8450b818b1cca3a72750c7c10f7e154435f86cb13fa376450840739d3a3a840c5838109f2245c4a989c71b3a0cac4bf87d10a9201ca750ce9d03163a82752c3291b953a8e4c189cb14021a845134ea18442285a74fc6bf0d2d23ce22e888f00a223cc0054e9d87ce27b40c5c5a9187102960c580a502a53a5e33086c50d0d3a560c68e569c87027c05183490f6e0a2473740bd9c86162409180bd133627bc74a8e971d37255c46b8e99856e0d5461c87ed091637247498167068d3a564f78e951d2f0c6418b8a231b1e260274ac381139227bc73e8d7d14453a4e2e28827112d39f64f7822186aa0adc61c85a3054502f67218589056e048c1aa80bd0442265449d88bb1cfa0c2461c8cd50fda0d1c1a285bd04c220bc420885d1d1a35ec4d24e8d8612265449e8d55063625cc74687bd0aa2265c6ed8dcb0c2a184c1c8801700263a4600a889c9d1b098474780c705ba070c7464e8f800a027c16e8e8d8cfe079a73ec8bb12760adc1aa8cd50c920b6461c8347068a09740e1809f0b7a20bc419882710ba21ac42981e702a602fc736c06d049539a6216853e84430adc1aa82211cd20c241858319062e39f41a383450b120adc1aa8c3919aa1fb42d185bd04c23a1c73687d11d1715242be8e731b0622dc41788271082214c7414e878b12274c475892f12d6262c41788271082214c7438a091d0615245258a2d03c63a2616e809f018d3a1e4b68ddb190b372c30a861307223212742c015115939f62fc82311ce61f42118c9d30462262a734c2210b1233542668e6599aa0adc1aa8c390fda168c2de8dc9187e2b1432482d9068e0d140ec80b50a3e15246c18a751066395c449886b00da01bc0c3824b0e1239f261fcc390b460adc1aa85f9158a38bc4a78c3f190d38be66a8e40899b38bc2c482b706aa30e43f685a30b7a372473284cd158a192416c8347068a29d4417883303b2027c72b8893108221ac036806f0316061c063824b05e61c244e9855d1cf9133672088eb099a230a717c589056e0d5461c87ed0b4616f46e48e651c5e2b1432482d9123a0d1c1a28a751762209c0ec80b5013e395c4498835108601b40378187018e092c3848e7d0aba39a273ec4cf0c6538be61c85f10bf2188c3138e41025e233c6ed88b68443162415b83551196252c4878b831c5e0c2c18b89c312f637b44f585f9187233543f683470b7a39f45d88827105e213442182211d07397c063815305ba062c0ec85350a620f544104e2f9c5e270c740ccd51296232c2c482b706aa0bcc61c8347031616f472b4e2f923a0cac71789f09c8317f415b8355187216f472b83469b1336240634b83919a25344fc83190f821efc2ae8a450d7e1b2c369897b13e62e0c4fb40bd9c86048c1c080bd132a26447208d7d134939061c0899106fe3a04184831b12e639041c08383070a0dfc41fc995132225cc74288ff117624ec15b8355187233543f685bd1b96265c73f883f14ea099c7414e858be217e46ed89969d030e044c8837f19be25cc19487c11c8315446e58996817b390c09180bd1c823a041c083171afa363c4bb4e8385ba3a0c0634e81817a0c5c1c0897b1bda27ac74082218a920882741c09d09e614c2740c5f90702270c4a588cb1cda0e0c1c28355187233543f685bd1cfa29d473fc84910ae297c0d686330bee129c27980f70a6939f6392872113e227dc73bc6e1159939060918e43017a0c5c18c8e411ced39d62a48a4b1cea28b273dc2b10f5d39e63ae8a349c8315244fc896b11d60e0c15b8355187233543f685a30b7a292c51681e3017e1c944138bb1108620d416e80c7000a027c7204e778246390c6b680bc9ceb078c16e80b50a3d35b618c838113a60e0c1c2837f056e0d5461c8cd50fda168c2de83170632262c4fc857b1ad939c60ef82dc9adb0c6418b898b12d624bc47583091b9628246b681e30e4a0b7453a882710ae297c42181ad018e13cc2fb4d6d863227e4354ca4b145908c62f885f91bb6282205ec001046202f2315c5a3187108c61aa82b705b202d42a48381044214845a084011a0908865a089c2817b0e0405e894b12860cac3e88563129e03ee2fc8d82817b0e041bf85891ce201cc01b80350072241c096832b034e0f143e782a10d7e08f2039c355056e0b6405b80bd016a) (ReplayFast.packedGroup 6 0x14b45f187b707ae06b442780a50c6a0d440ef834905ba090c40f46359c0206222d3c11900e608fc4fc896b125e23ac52189a5056e37442d38d7d142e13a42d287b707b716441ed85928b4f01cc08c823f0fb6290a289c105065225b44768dcb0a8e308418183911c491206289850f0b6e2f2a11fc23f134e37f44fd423f856e08fc4ca8c1d0aae202c4d186cd0fb635f44cc848109d216945d68996847f0c646c685571bea291208cc11916e22dec52141258fb6266208cc07311222dc44d28a43142e04640928a351b76274c52182b71016262c5218a3f0d921d4c11f8ab31b0108fe3d884ef0d4a28242038c24846f1edc2fb85931b7e19b4335814f029a29a4318412580e6202c09241fd8daa1cdc34b41258232262c4d282b700e628fc0928a0903fa269418586a113a507f671386a10b4d04964c58125142e24bc47582b709de1edc11b85490bee07f42d18593047e16422fbc5ab1d8d11e651d8663145908fe0a7814d08f228b436c8af4846f13bc4c5896b12da23b44758531046e07f62bd81fc846f168c76385a3193609640c441fd949628b43ec81e314ce28ea0d6c857110a103c0378e54831318bc3168189035a132c6b841258d7e345420086990af61a5413d87ff0e8236946864119942e25ac47589a5056e01cc18b8dc9101628fc0fe8a350d9204642a48ad10b461ffc11b82db016e049c092823b047e18c46df84cb09ea370a11bc1d703c62ac45164119856e0c5c22a8dc9147e1d4c08c86c9022e25ac475856115a2168c6a2862d040a32a46df4119947e1b2408b896b125e23ac504892d09de14c43db80e901da19b4335811914de0a945d884cb0f1907f651f89a5062e25b408b8047142e0adc34f85f703fa2b0411b85a781ca2f5c4e942379582107464185610342042430d84b50986345c5ee88ac83fb28fc18b8dc908aa045c49788eb056e282449684ef0a621edc29680e901da0f5c08c8071054a35ac0ec81fd046d046651f8317022e25ac49788eb1a8a350c2d386331762046431a8a6e8bef1a7c18b8117142e24bc47582b70d7e34542008dd90d2a1a64504892d0e62075c2778a3b1b320b6c298852d1b8e19c405b81190bee35aa5b8c89116e2269c18c8d8d0f7e154435f86cb1416376451b4b719122334467d80731d723b346f4899f0d8e296c6f287bd061215242a889971bae04146e58b71072612fc30d4de99d9637a2766c80b134537a66f287bd0aa237a44cb4ecb917a24f435f86cd133a15ec20086990d2a09ec3ff87411b4a019275cc073063236343df85510d961b4c75c8ecb101628ca765c6bf1bb13ae63698eb895eb100457a4cfb92e60c646c687bf19f61afc3658dd9130922463ed889095a3147452583e515a228b2764cc7b14593b1e0a585929d8b0adc16e80c7000e053c22e85969d87078c3308c229d83085435e4ebf87ae14b275ec20f05fd3aee0b880af01b53ae64058a069d3b1f6c50b4ccf856e333a726c9d11bb6281a6dbc6d9167d35f62fa899913da37f450b4ccf86a6333a5dbc1ad1a8618ca3eac24b069518d60ec82da88ab0adc1a98bb6837f024404686348247375c4c54073824601cc4c789b3037e26b422a89b10b523a744d981bf135a263c19c89bd12021c1418f87bd0f7e24a42ae83091aaa25d43b1c7d51bb604145548391072612fc757445580e6048c0df89ad127e240c45f89b3131e16247268e9d0b7a16fc6be89a9057a0e0475b8a751762213441a8db706220bcc59080eb01ce02940ff8203068e0d2c5378a5f0fd2092c337876308aa1bd275bc3570fda3ac613083449afb35f44d64ea9870a0e0c52f4e9d8fde0d3c74e8db71d5226bc2a9862f034e3ac46be89a91d6b0af4759c31114f93ac61bf838107823aae19589a89d53158c6ee87d106120cac4d483811642081c4db8b3b0dae24c44dd44858c5e18b40d684851ae123f639288fc9d3b17c42fc89af0ac60a0c3e880e506120cac62789a89c9b01cc09181bf135a26cc4c789bd1d52168c7268975063a337a726c9bd131e39343de87bf12520c2474e8d549c9b1b447264ea9937a26cc4c787eb0e0a0c7c3de87bf125215741848d5512ea3a763ea8ddb07220e4c3098eae9c9b26d4575c57b14951f566e58928863f1afc3688b5d136906fe4d985b9131e06fc3ea89bd063e156418889a90fde1fac726834f06ae0d64575431f8faa26f40df89b30b7224fc45f8975063e26a43f787eb06ae0d646f689af0bf2152c2738c950a6218bc24480f51ae50c7e4de85b9127e22fc17787ef0fd60d5c1ac831f1d5229d443847d5837e26cc2dc893f117e263c6aa8557063a25d43de87ef0fd61b2c1ab8359136e1a8475541bf9366263c6bd89bd1d3a16e449f8903117e1fbc3f5834f06ae0d643ea8559037e18bc316848517622bac4d482bd05e62c8408c81ff1be21432575c8bf127e16e4316848514ea224c31781a706560f041c883931d5e128c5758931099d3abe4a08013002e005445441bf9366263c6bd89bd0faa15642dc87ef06b20d5c74e893f120622fc2fe85fb1c9a26a415e82f31642039c0ff8203037d39364d985f9135e16e41958cef126226ec2b68e4c8fab16e44ba83351d5e15242a589af19de1f5449886e713753abe4ba85b90fde0d641ab87eb127e22fc6f68eab935e17e42738c950a6218bc244882710b2))) (q (ReplayFast.packedGroup 6 0x188e18b8ba28a270e0440886230be217e42898c390b723942289c5fb0a260f9c48745fb929616e42ac81be8a2730e42fd85bd0b72232c28946238702188c7078624906f21f471a87b71b2e1442313c94b0b722b42312c383070a0d5461c8cd50fda16f42dc88cb1296243c4fb87210e32209c4f88859176e15244844623856e0c5c66a838306aa30e43f685bd0b7216a4465894b13ee1c24390883310d6120654f8e9516f508de37387d2835b13c4296412f800204641aa87e7056e01cc40882370be217d40978d53142a158c0d6888712fe1f4c6ed8d13138e02d418582d8835b17d44a9891711a617ec18b8cd512023902097c5f5102204bc31181ad09020c2c61f44819c1e30e42fc8e73106e17c431384810bf617f41aa82b70b4616f42df86250a3e02d453482d905ba08ac3c64a6986aa1d6c3a98a5f0fa61fb4390871914d229d20d6c5f90bea17c44738967035a0c2c71746238bf239cc2f883811c1e189c3118c38962b0a9c390878695eb009401382dc906f1afc3e9462791f6241c6ed89128c470e041bf85f90b7e17c424085fb16e23aa2240c9371286376c4a741ad9c9a2622097c5f5062e30fc61c8381062e045c2fc85fb0be2168c2de86230c4e04bc2408513120e06b448945138a263aa2240c943035a253a11bc119000208dc41b8481110e243467f4ad1812202343184901867230e466a89010b7a16a439088d312a6367a443c335031625fa240c0730002046411b8811090120de1aa82b7062e335416c8ac5187202d405b85a30b7a16a4643891712a633f4731855309e23afc3db44818316285211bc00100e6204408c83550b12120461c8cd50fda168c2de82370e322e0c41b88fb123e15f4525483786aa1fb438c87210e1230e42de85a319aa162427c82b7106e39941a3834506163a2c28f80b505ba009c117821f0456076456887530d5a1a9c3c6866b01221324314882f110e208472f840c95a3168c28f80b505ba0764013858909f21f4c568878d012218a441788271082214c7418b1495a31d6c125886b10661f7c4b1483786aa1fb43908c390b4616f466a82b706fe0e141c08383106e39cc568851f179602d416c82dd045e08ac3c687590ea62bd241bc38307020e141aa82b7175a147c05a82d905ba009c1158bcb045e1e343ac8753106d2f2e0488d42975b15242be8d831cfe22dc53a4b838612383c1c08e64846f0adc4738967131215f419a851f016a08dc16c82dd106608bc10f81e3114228ac3938bb50fa61b5c5194b7b869207641254b718b4616f428f8ad1016a08dc53a4b158dca3a8a57ace730fa60d5461c8cd50fda16f4390871915a20f3c36b89831396372c5004ad19186233c6e588b694d3236c36b88de906f0e0c1c285791222237c4af88371212289c1aa8c3919aa1fb42de8725176112062c4800100e6204408c8355056e0c5c66a8a9f158a0b646e48c391cca1fb40ec80b5016e168c2de83850706147c64385491b06395c5d88349106a39bc12587b70e1224ac50384f11cc5046600080730232201c4d34119800201cc08c8807090227ea448c5710fa512064088a410902263419a82b70b0a215c51b8dbb13aa24245178c710cc2101c3db84e714ba282a42bc3350485213e0fd8b48907f152c40fc4e70a591206477896f12660adc18b80c10ab2115416d81d703c6120451783e50cff1b9434c46358dbe2cfa2d3ce03020e0c02266c32d04850a0e3ec8a3884871614636423f8ada298a08cc001099a01cc08c898d066a15f44088a41056e244451b86c9121a28bc0f186610ea60a0c6114119862e0adc08c838105e636ec07280ef048504662bc8119162a08fa289c31708aa372453a44cd8002201c0394473889a1a54224849907b712cc272428391de24cc27c8911121a28dc517866118e220ec5a487b70d0e0f2c112820107da1e3443d84c9110629bc279840c8487282c5608a36847f0c5c488890d146e3b0c5174237856e0d4473842318af2292a0d6c563050614fc0848563190e147475d80db07ba168403087df097211ca08cc32b009f201c4ea4001809e046400089f907ce288a000c119009e288c00081ac84431ca434a40018232269402780010616288c18b823109f20c241aa82b7187233542d185bd04423adc74383468443046402789a5000230e42d18a2306aa13e415b8e751ad90006511800107ce27e2000ca23134a00040d6c18b142d0466027811913360c640d68cf513dd06b627c83191cf904660278119063206b41f38994835b046418c804f044213e418c88bb12760c3c18d8d5506120d5415b8c3919aa1fb42de81ad1d6e0d1c1a2882f1082217474641ad89f225cc1bf83850706372c6a3883e8233013c1aa8dfb153e1efc3f681d70cfe1afc3828119132a39ac4ce41199bf62e0c0278c390b523a84000ccd509f20004266404f80e6013c512899b14460c643df86d310162882027c073023208fc4d28a430b4e0c24185831713a6262c4058e1d147e27e44b5892f11d6269415b81ad146a1b243a987db142e13a42d287b7156616442c982370cda19ac0a7804f054e002c3c6888f099211720d6c9f912d624bc47589a5056e06b450b84e90b4a1edc2fb83da835b1a7c4c585890486291450489f9035a16ec0618bbc848725b46428512835b27e44b5892f11d6269415b8a0909ce) (q (ReplayFast.packedGroup 6 0x36dc20e86d90d720a743bd860f09ae1972119c5cd0c121962116c1e9063e0adc35489f909ce262c2c0896b125e23ac31087b7004619d43ec87db1476285c3a88e0b156619c413588290dda114422b86f3045a1e1c3c282a5008a103c44980c30b6220da116c22d046608bc3c58c7b008a21860288894845b139c6e88a711b3e103c1168223051520a62cb8591029e052c2d68a6c84d70d440ef82a7048a1c341354023931606ec4b5892f12da23b447582b70c4228b468a81e30cca1984333871b14e20c2c63d8cfd14ea2ec44148861112629bc01180bb172a0a8411c820d19ff01c40228b8299fb0964153871d19321e3c263865e98f70adc1a98e52881f29d45d8888514be29bc20780f10a6d29c615b8dc91ba20b6c5388bb08e370fac38d848287a30adc0f48117062e31ec4b680471b9211541e88a090ace33ec4fc80c105b6078c51687db0fb2285c51d84e9156628d46db841d0db21ae4225829d09ae1dea67dc5dd18da03e46c08a2d1a2a33d61f28ca98cc63216383868287a325ac49788eb062e1aa44fc80c10a9e2ebc2738be305b6143c3db80e903b20f442438a6c8d5315cc2ee8d810fb6285c27787b70cc61aa263dc317186d23a651f8a4112d223a418c8c7b0f7e363435f86cb0da215245198a2b190a262465489f70a9a281c20e86b903f62c8435089d0995317742008b5d0a4a1d043a180d500c932162ad855513ee31b45034c7b91d225a41bf838113a231ec4c481bb0b020ca41e0837515c2326426e865e98f70c64474896918f6281c3df8d8d0d7e1b442ad8a2b1baa27da63dc5551b192e165c281e898db159c623c5dd149530fe0608c7a984703042874bd78ae62ede2e48a4a94c7159c5314b85901a1d8e5218a41063f0c6461b41e980e60c7c408831f000226cc4c789bb03d217c42fc8763135d2e0e3ad82a50f192a862d38825176216f438f87ea904b16fc3ffc3590fdd1d8e2b6853f080e10744db86c90ea631c435689b5040e3aac67741e98ffe00044dd831f136607a44c745a786ae121639087ec83d324fc48188bf0b4e2e143b18b15090a26a415e8aa1136e21f41038bc10d5a1a9c5c18b2105ee26d41eb831119de26bc07a80f30816209440e885f1052297c0f48023054a08e2550c2bd176e0c2419a8b8305e625d40fd80ef154226ba242c7630b4e2e141958bb7136e2f044da890d09092a7654e8be297832d2438c8bc115352ede36f8911135a16e43f589310e0a33bc34a8c47135d1d8e2d386bf0d9226dc3b18309066a0cac5c18975135207ec15e82f30d7203bc20e89ae970b1d343a989b70dbe18d435a86b3135e07ec2038b83122220fc4d64b8386120cac6a745a7927e240c45f837f070a0e041c189a906561d8c2d38b15170616fc2dc8e0d135a1c6448689b497071fbc49883591212350c2a4862c8b4f2504460874d0ea626dc36f86b50d66084c10a84170836169c02047638d921b3c4db89b51222121642c890919de26b44ba8549135e16e405ecbbd017a2f8a18fc7ff0fce00044d98073102e0c7c2f885f9135e26f44d98485131e1b2c5c289b71aaa320c5c1431f863e12164de89b3131e1efc60e87bd0612355418e876313590c7e4de893f117e26cc4c786cb136e2edc3c887710ede0c7c75789ad030a16e42ab8dfb0fde1fac18e835706b212125dbc98f137a1b2c4db86bf167e24a43e08d55063a25d435a8d2f042a106c6108eae970b25044c786bf0d9626dc20e8b8517b6151c08488a88fff000403989bf100e1ffa5d6c0f70a612e8e36b86968fff00044de89b3137e1ffc4d6898f00e6202c4dd86d318392e0e6fd89ac90fb19b410086a68fff00044de898f0ffe26d436887bf0f7a0c246aa831d0ec71d8c4ba485590fa29d40f08ca28fff00044de898f00e61ffc1848d55063a202c4ba89bb0da621543b1c76312511ffe000898f00e626f45c187ff063e1efa5c1c9bd080203e449487c096f713a428546fd880203e22fdc0b50a4503e62b0851c813b027407c412f8b2e1ec437e400180e60004408811900e600044038a251336288409785fb13de0d544ab88d7056e30e43f68347068a3adc2d785c10b861c1438c88271066286c5b8c85310d618940eb82dd017614040a987b700da221e0e58e6e8bf7221c2f88b71062e0c2c4c089c91bb6354c1aa85fb0fd92dc644384f906aa3a6c568cc390b170adc2c58346910f13e41aa895711ae246c15b8c390fda3adc1a383450e0a1c7c384871902ce3a4c417883300a2286c5d8814f0b1e2104435888f0f6e072c1258a6f00e219ac50e86d70d2e075c54f83171d8904be000811914420e044e4832b025e221a534c35512030adc3114887823200040398807144a0adc1aa899b13de188c4c087ed0e32286c42cc58512111206419886b06aa0adc24046278e3e1e122fdc7091cb504be00080730232201c1c089c90656288451283550fda1c644868a1a823304bc08c800100e617ec40889a28bf7062c289c99906aa1fb438487df134104be08c800100e604bc289881107ce17ec31385f90be2062c4f68e5106163a02313c355056e2bd461c8cd50fda0d1c75b86270b7a16e4382882f13ee210438c89f10c4a075c74446258dca1a5a2fdc18b062e17ec15b8cd506aa2bd43118a9f1b9230e43f68347068a27dc0ec85bd0e1220cc72b886b1cd9) (ReplayFast.packedGroup 6 0x49418f8123109633fc568484b863e212c5584ad1863e212c4b588eb06aa0adc3108e990c46393c4c586070ad6282244bc6231661212e4b5892f11d60db46a286050ace28221b6c57313f1048e092831f0be2048c44b83170616262c4e9836d0c02212a1b6c125063e0c2c4e98317131617c46eb8a090c0e181450b8317131606ec4b5892f11d60d5415b8c390fda169c2d1871f0e32195c51684c706da170c4138a7510a62e0c11782dd1c920d1a44bc123112e2ac61aa8ad0912f049418f896b11d60d5415b86211d32171672e8e4e8247049418f8123062e262c4b5892f11d60d5461c87ed0b4e1c642e28a2d0702274c4b5892f11d617c41b68d430c0a212e6eb8a088247048c09245c5942e180c689436d976e27e2091c31f0c4237241c089d312d624bc47585f106aa0adc61c87ed199e1c7c4138d9f112e180c30285c51412188c0914125947e0494111c5491b19049651f812506320d5433b8a2b0be20adc16c80b51cce27dc3118989045a281c1118dd713a1088e18c8355056e088c16b41258702274418c8355056e0b6405a812513ee188c4c481bb06da08b4503423380460d5415b81e90c4208cc2a4884b063e23ac497896b156230e43f685a7068a0d1c382871f0e12059c53a8bb11092213457983170616262c2b58577141227e468680a517c52ac618f8ab119ff0c5c598c58113152ac62b98b309097363451f483183760db2119c02306aa0adc0f486210466212c4188c390fda169c1a283470e0a1c7c38c870915e60c6418b830b141228b44c589d3037604141b68b35016a285c16e85af03ae2ac44fc4af382ce0adc1aa8af506722a7c61b81d703b225ac6858a751762224c41a869704961afc67f483186fe0e04418830906320c5c50489d31b96262a418c38306aa0adc56282d91b9202d461b8c390fda25ac2d18ccf0e3e1c2424085af1061212e0f4802304660d5415b8af306320c5c18588eb125e25ac4258c390fda169c1a283470e3e1c240b38a75176228ec4248d0d0fbe285a686c4ef029a053c3db80f7039614dc1eb8a6e90970e0c1c28af306320c5c4b5892f11d60c2c1aa82b71a1a27e42738c390fda169c6a285c30b821c243ac88271066214c425886b175a16bc6a382dc975b139c05d85071759351e15b822f03b208ac125878d0692129c05285369a8b30e42d38d438b8617046cf4d0d95e60c6418b896b11d60d5415b84f91a1a285c61c87ed0b4e16cc2da87050e322ec44138a2d106a210c6a182dd018e00147214d4383ae2ac2689c5b30b6a367a686c31919f602d416e81e3176e28b2579c355056e2b1416c8dc915e62cc461b8c39068e25ac4fc85c30b82140428385af176214c442680a496632cc461b8c390b5e27e2598c3831b920adc5628355186e30e43f6896b13f2170c2e0870909012bce15b835505b202d419c8c371872342c2d18b4a8c57053c0a580c6846728fc1198a07024a27dc18c8355056e2a7c16c8623016a26240dd836d13a20e04111cb2104461efa1b6c32915e508ce119812586320d5433b8a2b056e0b6405a84010c561492011c1e9004604944d3836d0afe201415b8b4113220e045988805168226442f880e51a1a15044cb4d0d8be21804077899912e6173467ac1bb0cb10db64d18805056e1f644d0836d0a92160c2ba856912e626544cb84e715662f843db899f1322198c67a8acc86db20143ec89a1056e2d044c883811a1a265c57d87d10d7e0c2417980e5166a26641b6899509d22acc3db899f0cc633d636b899c86db20143e883090bba0db428e8cf5133934364028b4113223434598cb3105e534364028b41132203bc6b7897299fb139c4ca436d900a0db46ee4b839706297a67dc5c90a3d2e563678cfa908b101c56d436d8bba2112092c02303d204945ca857f10260db267dc1e314cd31b62748ab2972b204c2bf8c07170a2d045ca81e30d9e1f6463f86850e0e28c46dd89ce972b289c6dd89ca970b204c2bf8dae824b204c2bf8c07146636ec5a089d08047008c4d381e9134626945c285f1024a265c2b387d9134214fc203841d133e1b1c56d4125934e18040924b898a9a1ef25c2c9a3056e07a45c28997171226545ca899d0d9a1f644d086630f6e2ee427e87bc980318443078e02972b159c3ec87db134226642748ab3133e36dc20e86d90d720a743bd860f0a7d2e262ee8c6d01f21f644ce83e5177226825c2c2b7170a2654273854d182e26743ec89a11566267c36c8be30a5a1f043e580e5080e0c246aa897317b606ec2c08dd302860f9405a850e970b15cc2ee87db0fb226644d084ef0f6e198c525899c96030244047878c94e31d0458048e992f623560dd832907811d8e3ec87db1425045608a8762906f00b401888cd0bba149208ac0950132045432f426b837615ac600402383d2008c2f8826b063e290c41b8a090ace1f6451d853f080e2e2420e8adb146920de3008e9c815713a415b80bb029e02aa3b1c09501321972354c7db11a9103e2ee851e87a300ec01b853284d717c4520826b140e0adc1e889f70ace1f6451c87db0a7e285420e84e9156628ca1e8c5dd18da03e46418a2b07ca300c519426b8c021f6c50a423393ee08b62a68d8c80472e140f488e90ec60adc0f483d1063e262c0dd8581045a282467d89f90466285c27487b700461f6451d8ab3146a))))) (q (q (q (ReplayFast.packedGroup 6 0xadc0f480f712de252c40485dd0fb6254c1518319056e0d3c19e88010e6e256c0f186d11bc103de18c838106fe008c0f480f70cee0cec4fd894d119a270c4f888090e6e1f641eb837515c23264270865f0caa0eb41d882ff16ae1eac358829d09861df21ebc80906a7200464c82b10786193c62687ae86770c641c0837f00460adc0f4833906760a8c4ea881506a626340dd8329078a09d41be85df01aa197c32c8dcb19f6050c26d81010c3d0d4e18c8677145e25c4106c11704190a8e2ee82a286770c6433b838106fe0cec1a885dd095d0d464ea898d102a235219dc3190cee0adc08b82d9016a103c4b88a2f041b011c08d412f85621eaa08dc4e3157d03de18c838106fe0adc1a7835306a20cf419d862b1b1a1efc35f86cb0da203dc4a683d713e6045c2aa84e3008e2c5c4f540f786fe180c07b8589025e08342aa811b0bba177c04488f1146e28bc3a38c628237046c257c809106e045440087371666147c06a8982825f1d34257812f0ce611446cf44af895e28dc3b48a3c895f1774257467388ae04ba106c20d146e28bc6db8a0a841b20242ee88010e6e289c59f8a0081ef03dc094880910021f6c106462b86322b12301c8af11ea24cc48788090bba2004599851f0b8b05dc2c5c3c30f3e197a257c80910021cdc6d143d793f625ec4e1880911a9083639b8a0e825328645db8a2e8237292c51740f78bba172450c402383d2008c03889a301ee04a408d857f134904a6094820d134a22ec49d8355056e30e43f685a7068a0d1c2d785c10b861c1438c882710662dc44ce420d825208342f888bb12760d5415b8c390fda169c55885c10b86209c419885310be0f5c6aa831b12e6375c4cb86070a9a1ef41a38e8f02a50f5e16c85070f81083609488bb12760d5415b8c390b4e0d141a385af0b82170c4cc88271066214c42f80a50b16355418d897317ca0832094c8bb1276188425789a50b8a04a20e5c1c304ba092a094c99511fe22ec49d8355056e30e43f685a7068a0d1c2d181670e3e1c647498827106620bc2c7814f1086217c3db81cb03ce208454f82dd07ae02d43158c87023a04a429a8996895f22ec49d8621095d162e52c82d7038609740f344af86aa0adc61c87ed0b4e0d141a3871f0e32059c41388331d26210c42f858f0f6e072c0f382d705ba0c6c31540f78702264407b81278afe2d0a07bc9a501ee046c09389a289031b344ce4127824e17c41c0899111fe22ec49d8d450c0a265c6eb8973038b156c3e54127932a23fc45d893b06aa188461c87ed0b4e1c7c38c84af133a16d409340f7934a03dc08dc5490f820c6c2c0897281ef26944d1811b063603dc49d88bb12e60e044c8838506aa0adc61c87ed0b4e16bc2e085c30e32266453a88331092217c0e2820d932e18246eb41c589ce2eb43db82dd024707140f340f7932a26944d1811b063625cc184838113220dfc1aa8c390fda169c382871f0e321c244ce89a10246372c4cb820d07060e041c288ff117624ec2da8a75109221b41548d1309de12043dd878d094e129429b8597029e03da240c5ff18c6267a106c995024f2edc4cc412391fe22ec49d87591a261f7c4cc411b86aa0adc3f687050e32267416b87bf03ae3a7a038c02303d2048c038811b0c0615fc106830b19fe049c1aa8cab041a0c2c5c183170b160d5415b862118721fb42d38ab10b82170c384882700a229d45d88853112a2284303860509ce297c3ad82a50f6e0d141a3878102a6001c33986c90901162e2c5886312961e0c49b458b919622dc2c588c290c718842e2c355056e30e43f685a715620d1c38f81671d250836431820d18722b1c1aa85af056e1712106cac7041a218e48e895b1096257c4098aba90971b243a98b00841b188410646038afe046c301838106aa30e43f685af0e12204c4318b410fbe273a301c07110960e0418b86030be230e42d1881319e9212e038884b0235228630188131b65218e5a189c690970e040938b8319fe0d543108c390fda169c38f8ccf095d1e0e4098d8e8c07204c72244af9d26180c6cf411b80e224ac4738967023612bc2c18575131227dc18b8782895f259c473892b095e212c3c1c35518721fb42e085c31b9220cc4508783123a1c9a3c1c2b71c160b6405d8e62895f27dc2578317061626244e8858b90263672257c62112ce239c106c3551872162c74c411b8afe2b42038c57f06aa0adc579811b15ea30e43f685a7068a0d1c38f87190e12059c257820d00e11e060ec81cb05ba14043db44af80ce01a4035812712b6204c6dd8abb079d01c615b8355153e07640b38af50c4220cc53a886b1126092c038875b054a2be435f8481808a1e3208dc11b15e5114e33587b682370d543f687190236083618b88131bdd046e1c0811b024f2d0c4a1411b86aa1fb4384871f1872168c2d38381123a33fc5c18383056e333c6cf8827105e20cc3ac884310c621ac54f82d90902076405a8e430b5e208406384f508a61edc1eb866b095e08343c08783047a049c08d85331c96321c5a189c499ff2d0c4614b839686241a579c355056e188449588e712ce2b4461c87ed1d6e0d141a38af310970c2c4254af382ce122c41988a1105e0d5415b891d153e0b6439381d9013e1bbc4108dbd1c163a4a568c38110972d0c4e8423387820a3c092c2750565048e01181e90466) (q (ReplayFast.packedGroup 6 0x1ce007800d0022141c45a8da3100e2314339807311912df61c082bd14f919ce007800d0022368c45488c907020af46dd86731b861edc007800d0022201c5be87d911552df6331866911ba2aec47046a9866a00aa339c67309d21aa2339c011001e003447b8575106d141e46488c516fa141c46086731ae223b2339c8c50a0e23046cb86730f8136be2e087ea8ce715240168011001e003401782e919160cbc6d788cc8a0f0af4008800f001a0d546dd8dbd115a1f0416c8c390a920044007800d0b46141c33988f69b7b36ec1c082bd0022003c0068dbd1b8715a42c188d114fa229a6dec813058e0e04008800f001a36f444e80710022003c0068335114e1b9c6dd82bd15f636fe53e88d09b7b1f5c3738759858e008a015c02d00561d626ddc02d00560c24186830f117223b46d9c5830eb12df64648011001e003446c8db311522df461c4db3805a0044007800d005e35c417488ad06120cbc66f88a687330ba41cc82ea90ef0f3422d435f904e21dc1af4d71805a00bc6b84daf8ab6229a6d2c313186d368e016802f06e60baa6cbc309061e35f630c88c09ae30cc41744d6f85260aca0a0c02d005606ec2c081409adb15345de4b7d8022003c00685a30b722df447b46798cf21faa6b5c7691c6d19e63db86790a15353e3e088ac9a8f0c6445e4d4590262cda6a1c6650cce29ba208c02d00561042646cc8d003d344e3738cfe9a1b196c3e386569a17204c67fc57f0f9932ae36f88e0991b218c4524c59862e22f2611c4e717d52f063008be0975f081c5a44bad8dce1f3a5c1c031005601741edc44907b611325b8c54b175d2dbe2bc8c8a96b7218c00f4b3187d60fa45364b178a9638e2583c31d0f812bd62af851e95e7079462c4ad18e6a1ccc0324ac786662afe06b82e68e97018402f874a95631b9c2264a958812102c5304a7386f20dec0324a6b89ce153c6114a6989c6112a213c3dd084d257e3678d2090ab011442a889291eb1a143d982d691e30c9c192892c91d311ec1f648b392b2005400988b291ab077453548af86b6228639287ec912f199c15c87b690db0c9c17f48638ea61b04330871915361a0c56a8b4917821fac3f68b010f0e0994243828502da29d443682a88f1b0d5416c4783833204323c0c0b705760b6233bc8111ced18ae28f852103022c1a1b6cd4115290cee3348a7284471a3c34884a082370ff407c40f781ee07a408d822306762cc21a9c015002e00fa19dc355056e188c1b6411b804607a419c80f70fce046c40a835507020dfc31583530cee0cec4e943538c56008c0f4833901ee1f9c08d881506aa0e041bf89cb06770cec1a98782867718ac19d47598376052219ec18106f9046e07b835500460adc0f4811b067a188c1c0837f04461d6219ec11b01ee0d541c0837f004607a43158a69067a19dc3ac433d902a0cf23acc8150f0118ae07b81e90046205408a84e306aa30e43f685a30e0a197c0dd80470c55046e0f4875902351e0e4c589830cef0c6433b47598a9215cc6c689f88c071da435a411b804607a440a80f706aa0e041bf811b06760cf43ac8676867707a40118815022a03dc08b804709c60c5c48e8a2d0f7e1f0435f86cb0aaa112c513841d1401046e01181e9102a0e041bf860302360cea3c0c9d311aa262a3acc30906320f040dd898a8ce700b40188524867723a44e1411b8dc6138c40a8115023600ac023833b03761ebc32f82b10bbe176c032465989b62dba315c815022a138c371844b0cbe1ebc3d28697098206d415782b1002a07ca301c023062e03dc1aa8a9f03ae180a19dc815022a1d1c2ef833a8c071b8c5b0869681ef008c0f4858b01ed17162ba8b408b1715fc4078b2c85472acc4f940f7804607a407b82a30b16290c2b989fb038a16044c6458b869e0adc11188ed12da2b842c585c48bf71b743d245c5912e27e22c5c73d056e157c2bb8d810fb628244c58a1709de0c5c5598a35095e19dc51644af88063152151c5490546363452142a387020dfc15b82230ae60a8c4fc435187ca17ea106c601140103de1c0837f00460adc0f480f7041a23b44b68a4310120a8c1a78ae10bc2138432f81bb0c46262a151c9d3101223544c580c1062e3b244b682a2841b0e041bf8339041a07141a889d5131a20541a9c1bb06520f1413a837d0302138c32f435186320d3c0e2867707020d44404811511ba260c1ba8353037632641ebc4e10cbd0d464048115038a0e041a885e106a72b84015802d118a22e40dd832902910d4618c8809022a1efc35f8c8d15c213845ab83b10cbd0cf64e588d5130508361c0837f041a0d442ad8d8c8677205419d8746841b37ac106433b8372162a106c809022a0832151c6e310121cdc4008c8d19320ac41e1864f0f5d083618c83811b1a1efc2a6855b0d7e1b2c751837f0e6e32341eb412989d2164a07bc38106fe008c0f480f711da25b452189f913a620242ee851f02522b841bb84e10cbe0eb40dd8301015a036a094c8091002171459940f7804607a407b85f1025227ec4a688cd10122bb4599820d0ffa2b842708654841b2024466894d06320dfc1a941298be20c64106867705461efc3658129146e18046418a0a854720242ee84e30ca9083618c838106fe378c1a785f1054625c4517820d06a10a8e40485dd106e103c08a865916b6200207bc3190046) (ReplayFast.packedGroup 6 0x392649c814901ae3abc18c893c884f112c213844c9c8b1b0c3de855112b2045440a896910c620344b84afd87160c8c02f8e4302e205dc1a683bd0fc20a3457e82e49c870c8c1734e418e0e1bd271cc9c118fa278a71ac30300ba0c02717c01b01b9386617482e502fa3862712c2e506d30da41b580649c3b0ba417286970d3205f424e8e1984fa0192701c7eb0fde1c7c1ac8bb09bdf0ccc0234da3808e111a6c8c5630a3935f624f818100c91aee27a8d9082df16843f1819102de0572156c4e30dba251420e856719c6368c1568d7d1bde10145cd849d0d76380c6a386110cae064c2a24e038ede183c26246bb8ee21aec14787a89bdf251436e841d0ace35f41568ac1190606843078d47171a23946eac0ad0a3d0ab66d189450dba10742b384e319c635f424d8b810bbe2b046418065034218ec3078d47055a2dfa6d1c9450dba10742b384e3089636dc5b287711a8e18442a28103008d35f600e86b30a7e1ae43b88c009a9f138c2b986549a8f251400a8013002e239269acc83158206840864d2b89c6205432f4d1d8052009c3454cd78d6a1acc20b8213008532ce65582bf1041326e02888a30e4d0f2e49c8015002e004c453436d899616dc5ec41ad879606b2006c00d06d929ce0068a72980300346004353801a0d4a538c00d14e12b460068ad08c5700343154c99801a3892648c00d1c0532360068d3480fb003403e4c8b801a347203dc00d00f500fe006803e80ff003403f4041801a010262cc00d1a55010e0068042924300344904b87801a326a3a3c00d0e8d2cce0068c9895c3003466b4a91801a3242476c00d170d23860068b3291bb003457045d7801a175a46cc00d15210196006806491ab05cc0ae48d184de094a303c00d0c0d233613982b291830c4c3e048a986e60e8c45448bd82ee0f0a45cc7dd072d22b60bd81bc915305dc17346078e9a1d4c49088a48b8b07d4175413787d60fa446a403189c61b74223402f81da181c298402d83ba0ae416d402b8afe301a008c57f046d003e0858300801b00b4008800f001a00c42a4802b118200bc1938325196622b2017cd7d005700c42a4802f0612351c47681371172322c46688bd0056236209bc13711a2351c476802d0022003c006854f0aa623dc46c84119026171209bcd4711da0c24008800f001a104462c402f805e2374008800f001a04dc4568de3113904de4548031117a04dc46c48bd805a0044007800d0ab2152c45c88f9065a104209bc0310a9204dc458c8130fa122a60188549001a00440078c8c8d5306640874031805e23740188dd5005a0044007800d065622b444e86198da21f1202dc80519fd01662da87ee8063016401788dd1baa00b402d8011001e003444e86a9003e1c6443188e1117a23b430c88b1122222a4466891d11360e2c5a382ff042a0acc0188813164a236245ec011001e003444e802f11ba1aa400f86cf1c311aa601788dd00b23754008800f001a22f43548d4e917b0044007800d114e0164008800f001a22f44768619046e22a42bc857f0ada233446c88d10b722fca02ccdd50022003c00688b500b212146a74059801e00340088da3115200b470e88ed0dce201c44e87d10ada16140388059113637bc5a34e1d8d7e38666ea87c49beb0a3c1e247a187820ef43d088169bc313bc6f04def805a016c007800d021e0bf4040819304320f1436d82b280b300b400682ff06060e4c087403180b200343eb83c5032600c26f4c4db0f49378630085309bb313bc2f9853098b331644534c8b8afa322a208c02d0ae210426eac00f001a004418488bd11da1864454802d05de227418b88b91baa22d44038e189bab00bc35488dc9b93101c2bf8448917b22f4017813d11b9370e27385329b7f0ca40828b469ae304142b58b34890b201c3e74137865600b202ec29b043100c609b810f0ad206f2017c00f001a004424288ed1ae222a4018802f1b7e2274038889b00ba1a6a6dfc48511da19dc0164dbd853a086202ec05b00ba1f843ee87489b770ca40dd83bc890b0044007800d113a121418483191af9365e3a986ac99db06d432b4cb3914e156c6464cab858213b43db4c8d991623da5c1c5af0fdd2dbe27485af0a1923264078b3a8cff159429041df90ba079a039c1df1cc100b6008800f001a01cc01687dd116900b6007800d002200b4476867f16de23da458c011001e003437386df191919fe01688ed11622374018802f0cfd23162fc8b16916300b447688b111721aa619a8011001e00342c286a9046e007c5c18863195522c6462800f001a00440178073005a23b467688a9062a227241bc8130afe1f5a18ac0c1116100b6039802d005e0c54460836105d5141e10b86bc862b2314008800f001a0c52242c7bf006200bc2424315913a0c5446e8031005e32cc242c6bf0d310c563688cb282831c8c24184870fd504661ad848481d70e2407582f280e72314464850700e60c5445c8011001e003445688b51b4622a418781191bf6050446c46738a9a1f020a0c00f001a00446d188a9061e0e0415e82f301ca050208cc00f001a00446d188a90ce6046446c4673801a004400788f70aee20da18ac011001e003445688b507020af418a8d9711ee19cc46c88370abe36fa6cbc00d001e004445a8da30022003c00688ad038a22a2339c011001e00346d18cd11151))) (q (ReplayFast.packedGroup 6 0x30dc4b440558046257402b81ef012a015202bc0930046257443983f500ae025635f8aa712da2af43de40578046257402b869481272a9c4b68e49127a0c7449c8313128a0c2404a809301fa04fa02bc055154e25b455e802312ba1a4c61987bc80ab3924184802312ba015402b82e50d2e0dcc6228c1b0e912a9e7248309004625743728cef12a22a9c62f89709c93008c4ae8e49154e1b94198897119de317c4a84e4992da2af43e04c338046257434a8c45186625a2722c5b91929317e4a087050046257434a8c5f0802253255ec02312ba02244ac8abd12da30ec4a6854b0ab2254449c833319dd2af604489590aba2af449c4c5f804625740448959128216e43828c5e9c5b00640f78a909b6316e42738b62990317d42d4862c9837008c4ae87050e62306a63cc105064a0c0a625c01901b53116011895d0e0a1cdc60d4c319522399400c8e34983725044b84c0f8dca2d8a5fec6e1156d2fe62fc884697d303945d44be786aa1fca5efc0c1061a0b625e9c32d10b125064a0894d01122f4a4b0c3550fd9250649e894117be25b461885490af62c1c49c4941927a2f7c4b68dcd12c225025efc023187625725e3c6d70fa52ede4088dac974b07440fa4abd811225642a4855718f239344a64a678032073c5484965803a1012430c2b505e902e63668a66804701e403b807501723abc011896d0112256443087bd183a1efc2a48551129a2fe44a848a186ae2282430c02310c102e6011896d178e008c4b680b9129a25863de808912b2025404985490aba2af205cc0b912e2008c4b6808912b2155c2dc8c4912d21ef441587eb0d7e306c4b040b9804625b40448959012e02541b980b9129a155c4b287f1077925965d2802312da0dcc62588010fb2202c1d2896512d20b9433187070d9a30ba5c8c32f157d02e61b98c4b176e2e945c887d907ca02e42914bb786e6312c28e83e517222e963ee87f517f92e46625802312da20043ec880b12ca2ee44b4426b856a3392029c01b01b5008e011894d00a615e41358961172225a4431875312e2201c5a08945174a37746438d910fa231142168aa8974b25842bc8bdf17492e464088c1917d109ae011894d0af202244ac80990126303c48886df12a20cac19a844b0bf2251449c84070aa634f2011c08912b209ac4b0802312e22edc592402384d6258403b807500f2201c5538eaf127a008c36d8b910f9d008e403893d00f201dc03a8aa71d5e025c04a80231723078c184832b066a251449c82b517d909ae03b807500f22e444b88aa71d5e09ac184832b066a3202135c26b00f201dc03a8b9112e22a9c7578807012e0254011c3c706ce008c4a4426b972225c4403826b175a0cac4a2893d17ce1b146094b918112256403b807500f2218c2dc896910222e44184833106560cd47578c81928a24f449c8c3f856a30fa135c099012e1d343a98969102209aa61ac74d0c6930b60878e34982719843534bb78e3225a436d8c1a9753152c7164aaf8e1e198c05f8685069e075c172472b839e07d2145c08903d109ae37387ac823b198408ac6c50c6d022608a8089102625b2044c0950112026408e894d0ae6195c049807500f2395c30f828b185a25141358ba8851704744a685730112025404c865700f201d472b861f14962574145841d19262582145c11d129a15cc04c8093189a112a08ac11d129a15cc08a4089823a25342e48088823b0a2c08e8099012a01dc03a807909ce13a44a8872b12aa15ac3048656851704742c08bb7023a2abc4b88095012601dc03a8079022a204c40a896d12d20a2c3958e5712aa16bc28680b5186a05225dbcaaf12e2047404c809500ee01d403c8549022a204c40a896d12d20a2c63c89510cae395c4aa8c130b5e13a46608bb697ef170c3f74bb7813202540498149028e02d429e8db108892e4e19982428a2f1b5c3e7411d976e026404a8bf71726196c2f8811509ce24e42a785310a5a101c2bf84e71272153c04c809312da1f043de811d0d7e145a5c9caaf12e22edc5fb89390a9e025c04a85a300a625b43e08b930fdd31ce0f782ea97ef32045db89390a9e2fdc35f87bd12da1b9436f895d1c9225825fbcbb709ce24e42a7809901262fdc4b680530afe39146394bb792a239b44b68813176d2d8e5b1850a9ce31c647254e6f8ab61f02736c9390ab61f045d4cba9127139ae0eb8a9a955f203408a8e6b12da2abc735896d17760452735c57f0229395e04c80950cae182472b4e6585d202b45484e618d86307272ec1a90c5d04fe065813e9caf0a2c4a84c7981121cac2a8854d18f1395639187ea9ca71c3c3424861978e25b2267c861099d394644984ce9c9f1c643414e4b8b5e1faa724c80510c625c2620c5b918852ede2b4811485172edc2a6894d1882392a101c3870eb60a94101828a98cf0f9434a4b6387ca2d8c3f54bb7976e1afc7254bb7976e02640498057089611341ee840518ce1f02722c099012a17c42fc865712b1319e04a809300ee01d403c8309175239225dbcbb712c2026404986d918ce112c226894d080e0f942738099012a14b42f885f912b2195c2d1850a976f149c04c809500ea01e4727854d0aa225344ac8e4512ba2edc30f80890cad393e29387bd0d3e026404980790d7e109a726c0d70a3d392e04a809300ee01d403c87bf0f7a0c242a68555129a) (q (ReplayFast.packedGroup 6 0x267463e89ca9eb728f47accbb5146d3d5e5228f570f7a290a7abca450f7a3cee4fc8f3b14453d5651789bf1bd6269a7a9ca090bf2288a7a8c7bd14593d3e51c8d2114553d364318a1c9e9717e450d4f498b72286a7a3c4cf14413d165208a43147a2ee45174f4393e227d44fb8bb913f13d065048a01140e2ee45024f3d9e7a3cfc4bd855313dd3cfe2a5854f13013cf64ff89eb0ab225f279dc5b90a152d6e5ad889e9e7328dc2d78a109e6f0184031837c9ce720547394761840a1d8435343d7902a0f5a79ac4950936197a799c39107893cc61df83c3065206f2797cbc90a1613a44fe448d87e2111c24683e29e5b01947768ef49e57126c7764b7789c62dda794c5731e453c6e1f28f1a9e4f1594726467f81ae19fa6cac14b1b293c9614d82169e471b647464f2193361b4c5104f1f820a0ca41824f1d86aa32e273bc5611ced3c6e2d1851c9e1b10941c983911e193c666418561096a345a78bc2910f553c561c9807706460e4455383029e1b00547864f138eea1dcc5534f118ede1dc45534f0f90ba20ba786c423084a004c0214f0b869e0b9a47cc0170026005447c4f09842a32642a34f078da6267a782ce4908953c0e03284030a392a4654880dd00be07d2780c6b5042a025a77fc5771d32147a77ec2e905ce24541118eec9df707c470c869a9df30a3c1594ef786522d1a77ac0d305cd3bc62c08ef09de71efc3de8b89183a0c242a48a011436267418989cb1de331e40828dcb18422d9c03b4eef8f7e2e2460e830f0636280450d89cb1ae2260a776c37106de0192775c1fb040e31e44e54ee981aa019262bc7b70cd6315a773c81118313b962b1853e9dc71b7c2424ee18f6e0cfc37b4edf8eb226ba76ece4908893b6e1b2836300c93b6636c80969daf28046f189969dab1b2c4cb4ed387160bfa768c30905d23552767cecf133a1b2c5134ecf8d861b444cf4ecd945e1b444d34d7d9446169450b4023804635f26f7c0231bdd38660118e189c4b008c7124da38046368a70ec0231c390036011800c94e7008c5394c01804630021a9c02306a529c60118a7095a3008c568462b804618aa64cc023193132360118c8c802b008c00a40138046004a00bc023002d2e1e0118b868e8f008c3a34b3380462cca570c02315c123b601188ec91c3008c47048dd804623722ebc0230bad2a5e0118a9691b3008c46c4a8b80462a2a032c02300c93b2e134835e9d931b743b7841b0d6d3b1e01185d50ba20192729c6631ca53b1613d82ea9d0b008c00b8e849d8712fc2618bdc9d7f008c5c387489d73203c60c436980460da2755c27d04f60bb2751c0d31d430cbc173404780461b7c22384430b0a011a74fc53f0a8e15bc0864e918046005c748495d80460c0c35c895d0d693a76056810c9d370a7410b4e998046176c2ef80649d2b008c00a8013002e226a747c54b1b613a36011840114961a5434c8d03093e09ec0324e8b89720f842384e8982120c1a743c01b021d2ab60cc8aac9d071c244dc4e818daa1ad273fc6d90d6939f636189b69cef106429f4e75977226e261dc1a3187539ce0dd865c9cdb20d45d84e6585620f1a72bc0230f4e1e9415884e1166623744004bd986122c82267c5b90bf2152c2738bc9177a14b43f587ef17b20fac0b4840b0e4a133a724c023008d39061c082bd05ed38c60f489aa9a47218c4dd4d05804619140dc8ae10f55332605381509967058c479424184821bda648c2150d69317e2dc8b549767152c5d94c458eba26e261dc60b1d5d30ce01186e709c615fc11b8655066a011c558844b07ba2e0260dc9ab057a26a25fac54b0be618b25b9c9e513be264c4a689e0967b277c0f1899295e734144c84abd93ca1c644ef4aad81620572553c02300260d4a54ec6610d4a1b1436089a2952b33244f785af141925c6258848d09c925b6081854092d3008c00a8017002622d24afc44908961254202495d833e2a2a4acc29d00e92546085854080eb008c03a494d8e322e2a07bc2c701ed2526383895e80030b1c00049458dd6348a3bcc71315e51dde3bb80850ef121560488854905313a441441899b0606224a0c7b3196524f62a98be0826f009c09b493980762a5247ec54f153923a601c8aac879f237c1e748d18cc63902257c739095d1c6e367871a914b155458348878d8a23f2207c55f081d21ce1e688e88f07098444346a9852a38c234ec1d111a10a2e0588782827f1124259844c8133008c00a8013002e229204bcb7300f1025605886a880f3008c0098017002a248203bc023167901d600a8c9080af155c3e2405593f62ea4505402380f201dc03a80551d5e008c4ae805712da1b9404b809912720c344a28acd012a201c4b8409580ae25b404b802312ba0c2404a4099812e0c24011895d00ae21644b6409780f201dc03a80551d5e008c4ae805712da30ec4a686e5012e0cac19a894512720ad404c897112821c145fa869681331f744a480550515025e011895d00ae25b43728097090a25c204bc02312ba025667789510dca317a049c5b916c5015e02b893c8113075c1f2869c80af015c0498971011225644a08705012a25342ab807900ee01d402a8d8d1d5d02560118b5d12b9024e02b8095012625a204ac099012e311440587ae812701e403b807500aa0c7c757405780f201dc03a80551d5e0c64011895d0dc6) (ReplayFast.packedGroup 6 0x3d146428fb31f820b4c4de8e751369321e7d68797072e021430e8c8b1fd2321a645cfad0f2e0e5c042861d08763eb43cb839707e601f43748dd515811e5e7d683e507223f6c3cb84111f0d1e5e21d8fdb1f5a3f841f287970656147c36f83f31fe2322a59ecb3d13551e5e35f8f7b125a1e5c72681e89fc30e447f68fd89fb73f6c21d8fad188a31ac25883a89fb70e447d683e50d7e3f6c7f38fe1065610ec622851f18d60f7c03f8ff1815a38d27f0cc7f1eea3d7c3de8d0f0d06291a7edcfad0dbe0f943cb8fdb18d60f7c03f8f99123207a27ccc309064607a47ea4c459fc21682455cfad1f3220544558397053e0a4421c87aa973f31144db48ab9f323eb425d83e50d7e0e447f8860b002e004c4b4889f173e22aa7f8c59f1f363e627f7c32312293e662cf8fad09763e641cb8fdd08763eb41cb80850c3a147c7f4c42d07e62aa4056807c9f33167c7d684bb07ca0e447cc843b1fd13fb62a483910c26158c2b280131e2a3abc1e587cb1d093fa636e8fd91fd23fae4088b409fd31afc7cecf750f7a24b47268f9d12513f663098017002631627ccc6e71f5a3fa47ec83e51f12168463583df00fe03447cc4fe987223f9e21d8fe58a8214fc5538109083e010a7f1c9e50f1a26ea7f0cf890a3d3f7e1848c849f5b020c7d64fdd8b3e02140408c6b1fb716847c48fd98876147a7ebca391ca628aa7eac9df13ce29644f2459f8fc6167a7e9cc8b087631627c3c60b1f0d3f460fb827e9f87004c00f4f87802e004c74288ab113e2ee400f4f6d840e0cea642c7bf1ef124960f4879793c6277c4f38bb913c9167e3ed8f6d087210b45cd84bb07ca32140cd859f087610f449284c50f2e1b9c36f87768f2f167c29f819b072e3e243cb87770d623e1c18180b102de3f0a7c3c3091f8a0c8c79d81e913ae37ec4ee4925802e004c49284048f2f14fc1cb86dd00ba3e1c26287970caa3e641918efc9f0f2a9c3be83a1060532167b68b9b09760f9435f85a103460e5c642843b1f0d3f3e5178a3d0cc63d7a642c1a3072e10e41f286bf18be005c0098077154e3c5447b88ab113e0c0c21d86631f8a31646428f998d7e1b747cc4c5f8c26182c52287bd13f228b451d8a4318be288a7e6c80b0f553f2e63f8c859e822e245168a3b190a28fa7e2c3a51f893e260578f889f930af47e3c4e715653cee52289f9148628242738f3a9f8702c40878f8902913db614d829f085a1f6c35e8f6d07223f0a7e2c3a30cbd3f0e1f286bf1f613f0668787ec9edb1b9c216829b053e1af47b686e89f7f28d44318a3e9edb0a7c14884390d7e3db41c88fa91f553ef64fd8c1d14493eee4fd8b8914153db61c88fbb085a0a6c14f86bd18fe0f9435f843907420b940eb8f6c995f1afc1f28f7505220a7c216843b087214fc7d48cae9f770a4414f8eed073e12543d54fb982de195a7dbcef313e13ed65c489f49d8707ac13f44bb89763b0c7d6801508023ed27d6c1a303363eb42d04fb58fbe0a5c14d83e50d7e3ed40ea81d718fe1a1c1c88f5c9f6b0a7c21682109f5f343c7d78a2e9f67343c34587ed13be0d544da4ec38fc63b0a7d8cc7f1eba1a0c6878faf947a1c1c5204f6d8d0e3d72761c4bb1eda1a447618fad8fbe31aa7d5c1e91bca279a7d3cde51f4b26944f3807113793db625d842d087600741f2840517363e8c0308ec300c600640ae85a10fbe005414f81d700321afc3ed821118fe0e447b681f906622cdc409839f0c3a0b9c7d280dc9edb005410881d700321afc7d38c7f1ed93ea640a87aa9f4f150c0868c7f03ae1afc0fc8fa58d0e28a44ce8a271dd62ed27b6c68713e228047b6854d1ee93b0e7618fa38346066c2d04ec3802a01dc14b81d489770f943f184bb087610b420083fd0fbe020c0428ec3072d3e7600089931bd6277a761c08300321afc3ed851f1f123b0c7cb8f9d0c26182c7cc86e71f413e7628f8f970fb614fc7ce86e708223e867c18f9f83d2277c4f0886313c93e7637486bf1f323e6e40a8d4e9f331f6c58c8f7503d227642a889dc9f2f3e4406c81eb00c93b0e5ee8ec3097a16827c4c17102b93e0e0f489e896331ef40f489e68c4b0adc58c44bb8fc6021404183e50d7e3e0c3488f8908c212e425884bb0c4a10ec1cb8f910a7e1f6c7ab83a98caa0ea432b4145828a051c0bb80e09f2b19a43534f9393ee139c5034f8b93ea19a44f94f899f061a4431287e31f06020c04283970d220f9435f8f891f16184c30583ff1f221f6c7abcf5703d23e327c8ceed1f1f0c8c1724f8d93b2139c4eb4f8b8db21f7c3bb842d08721312734c43b1cd13e263718f838fc6021404183e50d7e10ec1cb8f831f0f1b9c36f87df0fb62d0463f88131ebe343c7c2c6830fd63d267a489f09f071f8c04280831736006400e840500c205741cb83e50d7e3e0c76185a09f071f7c3ed85a10c26182c7c0ca451eff1ef47ba4f7d8d0e25144dc81e313413dee3de8f79947628b45cf8a4287430e941d087aa9eef34ec3e24f75947628b44a28a429edb31fc7b64e799cf228ea7b9ca290eba289a7b8c7bd14693dbe0fd87bd14762ed451a4f6d8d0e3d427b5ca0b0bf228927a5cf4b14013da650e85f914053d9e50385f914413d965198bb514713d8e5148bb5144d31fe63f8a290cd2289a7b0ca41145e28dc4d38baf13a93d7e5208a3d190a28ba7aeca29144e)))) (q (q (ReplayFast.packedGroup 6 0x8447dc860d0c1600521d7c2e905d60ebc1d6865e9f8f10b421d86e907ca1afc8058fc700323edc7a74fc7885a10140308b9b170210f421d83e50d7e248406e8211201e3f1c0d081971fbe051a7e3c3e50d7e39a47e3500f9f1200542d086131e9d402e374842d080a01845cd8b8107ca1afc806801920163d3c30a8e68a01b0f9435f8fdf1229402e35e892102ba084400a81cf0b42184c1748a450fe23cea1a9c7df06a5402615e8e06a00f06d46954ec381b2034477680651d8601ea802c1e913ce400e4c98dcd13553fde1aa83489f6f150c0568c58823b04746a34f7f9f120baa60dcc891835083e18082ff007e083c5534f57865e051a1a9c7db06a50ede1c089c286a703841f286bf1efe0d4c7f3843b08721b741db8f751ffa32147fd8de51eae3fdc7db43b787ca3dd47f3860d0c160eda800c1bb1a550ede40a8d2b076e1eac4ac8cc105fd0ede1db82af1fff2a9c1804ffd9ef232147fe85771a753ff66428d3b1c9a35527d5c6130c2a150c6808aa71d7a31621a9cf7f01c20f9435f8599087610b436e83531ff63dd47d587bd0f7e393452283091f7a150c7f081310f420d3c7fb8f490fdd3fde7fb8945062626827f0cc7f1fc23eda7fdcf751edf34ec3df43538b320d4c53c8edf1c9a0c945228f6f05fd0d4e1f283531ef724b47bd43538c2618542a1810906a600fc7ef8ebc9ff3288c4c5855913f13e764f4838113a93dfe1f286bf1f3a126c21d8b811fce10b429f86dd1dbe3bb45c8892d1efd3e767ce88151fe710ec21c86549f3b0f9435f8ff308761b747348f9c9fef272c4e78d391a413fd67cb80d1007d3fce1f286bf0dba39a47c04ff193be278c59e8fed8cc61a1a622c5a10cae06446224fe983c626fa7f3c5c917013d5e52189a713aa0c4c7ab4fe1928a1a1c51d89a103ae3b446f14fdd971228027edca3b13ea015c50f4fd99fb21d4c3a88a309fb328cc3ae8a389f9b0cc41734fc9852e0a4413f4fc7948a3d0c7a08f51171228ec6548a3e98bf28b451d866318bd03863f180e09edb28ec4d28a35147e3db44e94fc5939e1c244e840e18fbe03827dfce951f4a3e9e5c488aa8517173c03240e181c216641454bab97560e44309801497ff27ec2738a0a898b18240a485ee874b30e44dd8c4313710e6619782e4829305fc7d340e182921004070439781060e5a071c9d901de25e2070c1490d220a2c21d843d085a10e436c86e30fb6126c07080e302fe17bc29f839907523bb4172439987460e9432e40e38a7e0e641d440e1893613140bf85ef1f22038407180ad03762ffa262c77707220e4c2624fb39f4a1ef42cd8e9593ae1d644d6459b8ab615344be44c58b360e642628e950eb23aba7d3c18105d53e8e19282e882931f7c0a44f5f957a1faa5f8ca2517e2282a45ac89f116a312400f4f57946e290c56189a69b731efc4f389a5146a36e44e94b9d887614fa0a4cb9d051605242e9851b0b92126c2d18f5e973b0a2c0a485c90ba6146c24d85a307ca1afc64283091eae2e7278bc29f1e2d3d7e5ce83311eaf3bb41734b9d83d2278c4ef8b5513d12e5e3de8a2d1476290c5cb8b9c9dbf07a44f189df13d22cf47294397810a0e5a727ca250aa2282a62fca2d1486393c51f41498fb6052261dc807168118ee4038dec87430ac47e641498516126c21e843b170210e421685a307ca1afc1d081a30292005c76f8c5e8293168c35f8edf0d7e05245178a3d1e8a198c36e8a37134e2ed4642821f0d0d0526148829f010a068c2d181490c3a18ec3d58cae82930a6c14f86bf0c121af42f7817f02f63dd4642830902920e4469d43a187ca0a2c5cd842d08722e0421d843d0b461afc61d83a11dbf1b9c36f8c2d98fe39d21d0c53f0b461afc71c8caf003a006c35f86dd07421df404183971eea1ef43df8a45061239cc61643a1898a005c0ca819f1eea1fac1c983a11eba051c3878d3b13ea19cc5024c3b851610b41f285a30d7e0a7c14d86bd18fe30ec3738e75995e3d7a61dc43b085a14fc35f8c3b1c7327ec5058b89148530ee14585a3187632be7d787ea98770a7c216829b0d7a32ba145c7df05150b4e5168fbf14850a2e3f187db05a61004145400d86460034172428b85a61b941454797947a275451b8c7d134d167e3f785b913ea32e44fb43a98b3e0ea44d7459f99121d6425dc9e31f1a2acc4f043a9935626a44dc89ad1f9226da145cc3b05a60a2c1d484bb0d7e3e9a25dc6bf0daa3eac3048de50b3d0ea625d82d318760a2c3cb8397010a1a4421d843907fe0ea4776861d1f8a0b921d4c691087610b41fa8c590a8602b41cc428b8f2e0e5c0428c6b0d2216847c4839907521afc216828a9633278471c89928517151c29f828b0a9215ac58c4c3b85a61b941c8879709760f9435f8e7517563e8c76f8f570c1630ec3ac8e949f5b1dec03c4fa39e2a3e1e3058f4f948a1ef479d4bab87221afc3098fd900262eac7424e758f2e0b4c3488e751cd20ea61f286bf1eae10ec21c83a89dbf1b8c1694e759f220c8c24782e91f1216826eac7591379322e5108a1d143e27247b6899a990f3bb41754a9993d21d644df48ab9dbe27623cbc08318d63e8a2cfc9f913ce28ec5048a35137a0adc7e342d38fc61f6c2cf8fad097622ac3cb83971fba321c169857510261f4421c8fc485a73ebc1f286bf1e9e10ec1f9807d1532) (q (ReplayFast.packedGroup 6 0xc1c7a682fe8f431f8c7d98ffd0d7e0f943ef83f50dba40141f983f108760f7400e80e11dda3e0430a85430f423de453c8fef02ee34da7bcd0051ff63de43cb81311fc13ff67d987df07ea006c07083e50d7e182c3068017087610e436e860d0c12182c40a82af1a561eac0dd8959021e0c1c7fd47a18d7e3ff43d086dd200a0c8c1978ffa9ffb205430583c3055e005a7f8c9ad03c626527f4ca3b145a28fc3838a3b1a4228b27f3c4b509861eaa7efc99f0eba2682777ceef13e13e1e3098f869fb71d443c34fd7897e130c35e4fd3856a27445ca89909f8f0ad45594fb99fd2269a1ccc39913ed3ece3f180569f5b0d845c84fab8b7227d27a8c687148a3d427a6c3251d852e6e4f9854d1405015e3ed80570dbe2e6a761c15b021d2e6e02b86e71735347e0428d1e97373d346d58fa117360ff402b8dab06623bb448c8ec30a363b1c17681eb1f4f01f403f807b12413b0e5cd83fd1dda015c198843b1e9a038428f8e4d01b20194172826f04e60ef476181bc9ef7218c4ef4f4d80ae1b7c7a64f419e823fc46908f758eb226d27abc21505fd3d3602b86e700ae2e6c2ba8dab1fce10e47a688130822197c0dd84c49e9b2e6c02b8db98aea35125cdcdab00ae1b9c36f8db91f4236e402b8dab0dbe1b9c21d84391702204c32f81bb1686131660d8b9b16e613126dcc0571b561b7c373840501c21afc6dc83e500c637f43ef8faf18fe3e143cb4dfd86620f94436872b05ca0d3c3ef8fc11f9d36e602b843b1a8936ae37280569737306c51b89a7137e27547ce8daa96e71d644db898f12ea26a4526c207062224961c082f0898b2dcc4d5443d80f227ca216cbb914150e6652085b9144101e64928a3680af1f6c03c86d900f21b8c02b849b00f20e644f386910d7e3e947768f9113a60e046dc830905c90e6602b80790876126c34886bf085a10041cc843d0a7e18240f49002887b1314734439997363bb43de83990b350ea60808aa682b3265c5c4899480af1f6c03c86e300ad04d617f8135060d044e2bb8e4c80af05643ef80791bfa1a4435f86d91eda044c1d480570f7e0c241728d548753182473441138d7e1b642008f6d07fe1a441d48eed087a0e64089443d88021b6435f843d149a1ef221ec3a9087a10ec7a681bb1ead3d3635f8cc10f7937f603c80e11bfa1a4435f843b085a0ffc7348fab06123e443df8fa49e8b27943ac89ba9e83278c3ac89b8816302c401f4e839d0626ea6fec0790d221afc20083ff1f223efa676c1e913b9056603c86e302b1086e4f489dd0b72275a0acc7df00f20384200815882b706840ad41d5939217e44e2415b833216820accdfd010631ac040869107ca1afc21d84390db20ffc10d8ced102e015c0ac86151e9d05662d0815902b60644032807b078609b40ea4dfd8d2210ec21c83ff19da3e4474a8fa503d226ac4c98dfd13b93bf613a837c80af1afc20083ff1dda3a540f48fa5132627744d5831900ad3bce304853e99db18346764ed1868a06340a94e8994062f844c24d83940a34d65f089869a6727bc4ff89b3160a2602660c59b141227e42a7898a8b37166c4f5855512f5092e1a483470512092a41cc9d9177230e20b9c1731071317e21d84390cad22f60be88bc988b360c4ab4bb993fe16e44f540798fb601e25b4c2bd13a524e6079893896b702b401f49499396273c4e98bb913a101e63ef8078924b16e450e427193e209c44fd4921802625a404c801516b522d650589fb137e2c144c6468b93ca30e44dd459d8e3225821ddc9cb10c627421a9c961136509c64fb886313e5084635f8f431e8a3dd460e80db94363d34510407986a6038403c8439085a10ec37483e50d7e08441388fe719f6036c35e859d188a18247fe830705fe02b409a8d1a81b71ba41f286bf01b618343058fad042a3ff206dc439087631147f9865718d606e41dd80850376036c00c80ad0602085a138c925042301e41fe843908761ba41388fe719f60364068806504221ac42ce8c450c161dec14c807d03d607522cec4bd18d5084621c842d0876248410881eb0b3a3fcc32b83bb16d109c603c842d08761ba41f286bf04e2166428f8e4d01a21a2c4a486b109860c1c17f877b007e0b84699468b9a6a3dea138c079085a10ec37483e50d7e39a474485a30a363b1c62f868b0d6209c4660891484e307ac0ea827105d51a2e3458fdf12311a2e62f88b5129207ac3454e8987ca1afc7268f7a92932f74490468b9da2321203cc40500c61afc03c868b03f225247df4b9b9f4e3a524a4c6e90d6210b421d83e50d7e39a42a186150c263eb4699803f1d1203fc7bc8d3b19091a2e03c874d17362e047d783e50d7e1a2c4a486091e8a3d0c7a08fc109ce2e244f38a2d1476198c7704949887210ec7f985a10cae3ee41dd8019015e3bf2345c6e900f21ac4216843b1f66130c3bd8081053218742a1868b003202b4806468b887610b430e854307ca3d0c7a28faf0d7e3f4c0ea81d7129204347bc868b1de5252610783091fb63f5c3df8a2d129226927d9c3e50d7e0ebe7348f4e80f32e0421686e907ca1afc35e83af124a3ecc306860b00f208547d28d5519093ece21c843b0d7e195c73481bb1f6524961f28924875f101403186e9085a1af43958b9b170210e421d83e50d7e3f1c1d782110032032c7db8f431ef2166c3de42119242) (ReplayFast.packedGroup 6 0x68c7024d05855e1db46824edd8c8206ec76e4f518e7e0dd440048b3802e22ca7a7cedb071a0f0a6fccdf90f6d3bbe00c80dc9dd7276415b89ae8a1f277415b89b285a30b442874a8d915e2ec210fc17f00c905be0bf82ec82b31f6c10f8159145a1afc2c48a430fbe28d451d875d12d623ac546816e9dc31d9420586a49d2307ec734c32305fd395668487bc88df11bc5cb421f8fbe087a71ccdbf135538660f489de9bfb004c74844a7894e1a926b4c4df09411ffe2e187fe9a1b31144a5855712ad34065c4894e982b3bb41e04bf78646106420a8f151a02083a5d5c2050ece304a5d2c48b0d052cd62e584a095ab00ec01c86aa867f0d745fb421f8d7e0cfc10f8b3513421afc3df8309063a261c7428ad5157d2dde2de8e5482931afc1f28c1502912cd659a89a0967b09bc5d24b3593ea1ef43df8e691bfa15242ad8313130e375c4e748d587d61c8c341421f867e056435f821f133e289c46a87db146d23564a28b5507ca1ef43df8505063a27cc7428984843f0cfc0ac86bf0b121d7446a821f117624ec56d8a8d0fb6269a546cb551ca6251405f8a8d090e09940b684a91ad221da10fc7bf0fb631fc18e8bb5043e394c3438797131a0f947428baa91ab05644ce833f0d7e23543df831d13062e447428ad59dda12740a448d593e21efc18e8983176a3bac7ee48a7902a222e0dd8b7690f70d9c400487389c613fe2b38654867f1f6c35f88d502b21afc19f88a709fe13e463f85890eba2cd47be8e5315aa2d5405f8a8d090e09940b6887310f62204445805100d621da59ac99d1b9a26d219fc33f145226e46f589a0914f26846e689b8867f0cfc27fc99f136e37ac513433f98fe1d743f188a70e1e3df47298b55017e1bdc7f88b3d067e13fc55948a79dde26d221dc1e31ca505663ed87e30fbe1a3435f8159146a290c51d89e70dc628fc38489a51eda1d644de83231df610ec5eb8e851d8e262c07c85231c3202d47ed8bb5044a089c0fd812b01ca0c0a21dca43147628fc38489f9164a229c21d8a22914f28ec51f8709146a1d743348a0909ce13ee7708cb888770c8c2b38ef10c122cd429f8e2d0212105402141598d1a1f6c3f186e30fbe343435f84fb06463bec0ac8bd71d8e03e470c87bc82b31f6c3f186e30fbe343435f868d09f60c8c3df8e391756229c7348159188610ec4f9860900f139a66fe89f50c12307450f4bab8646269c7de8fbb063a3bc44c641598d7e1b8c34687df0fc61f6c68684fb0f7e38e41918709114e3f6c5da81fb044a0bfc0ac83931755229e3de85490f7e1f7c3f187db09f6229c18e8e691e9e3862453c54902b2265429f85411bae156c4534e698f7a15243df87df063a39a47a7c53f0a82375c453c415021238b44534e39934627dc71c831d183a26246b88a209e9b3c541804efb80c63bea7a1c9e10eba278a7a0c0d10a453b7e2e185c117613a162bd8a549ceb03f401f4e6997ae10ec71c87530f7e37f43848787044a2ed271cca07171227da70cc549148a29544964dfd9f6a2812347c68f0e6638626d5c66b0d4913ee7ec87971b4a1ef43df85491a7629546d587ed0fd637f44e789cd138619a427d8ee09bfb0af4189899f1342265427d8ab29b573f1418989a30e1226826d2c9e5132636944e044338a8e10cc2a04a8192c22a7c3828a809a1b1afc7a28de51a1a1d640f489b7131e2f5c7df8d71185a296a686cf4513c2264c4d5831914b52e7606c8b9c91d302dc4744c5f86aa0adc1a24c2d86320c744ba41138b92044a346c68d0291135626a87aa973b3b1c2914b97882a0f8a46ac9a71b9a26fa3d0c6bf1bc90ed632a83b50cad1dde1978f2c8bdf004c742428b8b960a2a283c38d0f410f76097806482df28d456d8a3a80af052436f805681c30cc448a40578fb605240b780e10b461f7c3f1805707ba1b645ce83f30d7e1b747d787eb1c7110ee4f98b89140505263ed80e10eee052437383e50d7e1f7c2d18c2c82931ddc07085a307ca1afc3ef8c7f1cea141c070849b0eee1f7c63f816f1cd21f8c1f286bf087617bc76f8f5103ae052221dc6bf07ca1ddc28387df01c2126c0b78e69087610e42e788151ce601940978cc1172d1dde3f183f51b5518764cb8a03140a27141038f948b8b193c1e1450787e63eca1efc043007e15121d7c9a3146627441038f6484232d544dc416f8b3203860708fb3003600741ef82110fbe1f6c1d785a10fc61b9c1f9816f07ea1b7c3bb8fa10b8a0204283416f82de10e468645c582ba3e2446a805f0b890ebe3f183af1f661f7c10883dd003a006c07083e50d7e317c042808107e63d0430e83f508761b7c2a18fb1020a3e841958dfd00be037448a4f4187ca0fd421d86bf1a8a3ebc7a04c5f98be32141f985078d7e0f941fa8fcf003a141c36f821910da3e7a642c4c30ef5317e305860d002d29e64e485b9138525267d58a1e8a0f0f7400e850707ca1afc3cb83f51f5e31fc7c247a1855e0f0a1d7c6e704233ecc1f286bf04221f6c3d083f3075d1e8600d83df02de317a108c7db0fc63ecc07083e50d7e1f7c3d083f514f20fcc7c38f4f0c2a005c1088f4312923e647ab49499fd225246428313183a266a108c7df042129e61fa87df07be006c1f286bf0c161824306801707e63d0c7a68fbf14f23fa44a48c85062605627a6c6bf07ca1f7c7e54a79842a))) (q (ReplayFast.packedGroup 6 0x24f44e84b29865a2ca225dc6c918f9062665d89ea82e300340c48afb031200340b8832b06623dd425d87cd0a7e20442038f4503d21d4c4e08993040e20de36486ac897715b40c44171831233bc0b84189801a12ec1988837001a05c425d833115fe06245128a0b1ed601540728f831c6a27527c1c9fb09ce28942a58be110b226320c4cf83031240ce2168a07188636c63ef8a04831300340b884bb1f0606245e985c386621f4c2a48aa109ce1f7c7ec85c31b62287c4ee8a1d0cd213ee38484fa9d131b244cd4db18fa615246d845c394420e647b380bd1311062600681711f062a840c48e8f13b9062600681711f062a842e1800d02e23e0c550903305ee045c273818913920af45598e5a99cf3cf46734aa193e627dc3a989eb13de243c4a588cb13ae2a843ef89f51f161c2437b824709f6076e27981da95ff07bc70e41898b4e16e42a585f915fe20940c442f789ce3cf417b89dd138225e42fc8be085ef3cf427382f7139a3da474442f79e7a0bdc15e8977139229e481342f789ce1edc5b18e8f14f226041c080ef0a661a8c17b50339d1e28827c1c00d156e12ea78ec49b0d2912ee00684bb159a204c7c1800d09762b34409883902e212ec5e9800d09762b3419587d30a92204c78e89ad136625d42dc90278bf202f278ec00d09762b344098f1d13ae277410d8f8d204d3c7600684bb19cb2b342e0c81303d110f621e8c38897700342e084c5097627a450589bf13aa26341868b7c97bf081c4304bb798362dca25dc00d098a306c3ef84bb13d627644e289af12fa0d545ef44bb983612ec00684c518362edc4db89cd130a0e046724bb7801a13145db84e718363c74818cab313713c7600684c506aa3c744bb862313213c76273800d098a0e04672901a8b8317047c14bf99d1e27622e1ce8f143917060b886750b821f7c2e140a587020d5405245c3983612ec2e18f1d11be248c4f9843d17f2287278ed031135a27dc78e89f4a063139c5598949074940a65018a07132e1b2430e45c1801a17025fccbf9136d17062e081e912f2275c4ee821b1f1a408e56c89aaa03f10dc3d74bb7935a270c1db826b12f5170e2168c39135d17062c28bb6814b1fbc2e185c1023225845d8884d106a029280dcab3130d36b613987ae92630ccc42c44c59026160c6d6417182e2204c0068acd02e2204c498800d0afe1f5c19883350989029615e8ca10f6e0d14052878304163902619c3270f9d2ad620384c7088524c60b88919901e30ca0b8c1711f0a24c40b8891902e22ad406dc0db14493e161988fa0926305c47ca468b92621a2a55acab51f0a27a44fd8a2f1416290433084e70f6e01545a482bd203d3e160b8901a95df3e144f84ab5801a2b720b8c00d102205c455a830906560cd47ba8aef144a286c4ee89b3123a266a577caef203a408c2dc9028956b003455a4171801a2ada06ec0af02e20372817c6c51ca52a0e3da8a8305cd40b624f84970f5d408e8118a0aa05727bc4d989ff17e62602814d01d03d23e344d5902795b225e2811cc1b145e1984703501d83d2275a7eec1091c6900363ed800c9eeb07a44f04ec38cc22efa006c00d0dca0562006cec3001a27847ba8759136d3dd60068a37144e056435f87df14620cc45574f4186160c5c4bb400d82b21b940064efb98362dcc4d54e8580ae1472006cec3001a24667a28a991ef6218c7ba47c78ea62902346c753145510ce7ee898c801b05643728ec3001a1afc3ef8f5d20463d82006c43302b20c9c48c868d1df63b1c28e87c7064e3bec763851d0afa3d046c88b9d00ca3a140f7869b09260032742c3271c6a405c087491982b210cc76183270fbe1d1402b85791d0a147429089190ba23e5c71a9017021e2fdc772501781020e4c10c886c9f8700547e1443382b21b942198a2f1d86290480e875302b215b429f8407153910ce80e901702b21afc3ef856d08663d7429f810b17ed40965ad8914a02f3b0c3ef86bf202e408e43190219472268c63e89d0a02f3b0c3ef901702b1407680e81591a8b15fc6a250178d7e405a80ecec302b21afc80e8a2f134e19845128a410ea601545a48637203f03940fd8aa513a93efe0098fbea03b3b0c80dc7df20353dee7bd89e4a0373d1c80c5017864e405a80cca2b14523d24621501790c62abc51c4f479f023e1443188e712ce3d1a761c6e702b133f62c18d9a841f073c020419b99fa265a0aecf15041d00366ce800d0ba21684761815d03362c0a80ac01b02190ede1db89d6a0271d744fa501184e609e41e1500f8a9a27da806c30b1379402e077831105e940167038a08a00707c434d4a7d940a29f44c34ba594061d3c5034487890e2e927fec9b50cc226da7fdc4c1097a0f8c03f4839907226ba7f4cc43146134963348d249fc33e4c5df89d09fbb27ec5058bf3137d3f3e18c891c9f9727ec2a68a0a9f7f005400b889e9293252451e4be38372196a5cec05f173903fe07f803e8eaf1d5c60982850f0d06260c48be2826f198454d81370d053ed65048fb389ce19f27d8c55d0ab627ba2e9c9b30aba25d20a4c5d3029214727d5cb89135d3e666eb8c791b96184c30a80769d573aac7634f2b8cfe3db47958b909f2b28cc5138a3713e601e46244f8782ee05e41734f8593ee218c4fd4f81940e218c5054f7d889e12827bcc0a3018d3db62bd8e4c9c0b) (q (ReplayFast.packedGroup 6 0x152c5054a8b850201dc54586b49e8f0a7c3bd48d18ea22342020c04100861ae277dc41b008d36c67b58fb314151a8e35c86b3053a1dea213c9f70ea227d2140c6b912b21aca0b8c4bd09721aca07acedb0781022603c80890c121f8c0b8408980f21ee43f1808902e21a8c305881306621f6c213828101ea36c276ec57f098a407272dcc0f1319391633486f69c7f0ffc2214df5856a29ea6d8c9df13c2279443189e89b571c247ed42ab85563d3a6b0c177078d348e4b8869509260192267c4cf1405303e4c2898910c6260a4b8c69904f61a520a2c3bb139901e603c87e302e2185430987df0ada3b9c69187db04e2248406d8faf0e8a3e143e986bf00ae303c0a28edd0722392475e8fa7082a11144b883e29a4701e477387e302e2184c2b68cef10b21b9419583311e8a3dd40f48e490ea6264c4e08435040e1b2420386ac98af030416e4c0f964a1e5a53bd01313e5258e471892712c629da5f5c8db123e256c53b4b1b8e1e26e2448c7ef0fda25243878f48886b112c224849509c905162b68105065a224421a8f99020a0cb476e814495df272c4e7870713a12a8601f804106052a1663e899694d720445664859866a21624a0c7b70a160fa44a0493980c2017c3a448d980be07c446c49318e722c721b4c3691c4a0b9c0f880d300c9211e3728b1a8e371a6c02b86968d1b2f4c79e41ad9c42211c0d682b91ac919065f0898c81e32fcc53580e901e116de2048daa81e316dc6b240c38d82152c2fc84e70a5a1024205871d0e3635840618ba9175621f44178a5f01e220822ddc5bb035706ac31745c3936e26d469189be80f31ee43f18078850315fc37287d681eb05c4306860b0c821f6c19888130be2170c49080f513e6280c5138a37139a28cc273871917d61fb44c2834f03760f1c14883c081eb0a043ed833101ea133e7c08a0081eb0eec57784e7102615fc3eb86bf01e90eee1dd89d481eb2efc330866d12b6236c4ce868d040e133c35680f512711906198881316863c5417f86411bea3ffa351c6a3126215fc3728b43098a3bea498c1710c1640f2351c171136e182c4da903d1376218c71f45c382e2182c213c6e7084d133e3d885370d463902213c80f0afe138c3eb8def084d10f62bf890885ef1b9c619407980f227e45048a351446056417b8661145a1f6c7478a4285ef01e450489e7148a10f44de8a230fb627e42738a43177e16e44e983231505024e43184ce80f310f417b87b10f661f6c0498a1d13e6280c03c8a370a9619e47228b25144e0f9438286950dc21f7c7f48a32812710f417b87db0cd2024c3ef8a3c812710f417b80930cd2170c6d88aa12086396a46bc2e50f8f07c43bb45c38fbe31fa049c43d05ee170c33088110f8e3ed404947c797fa277a049c43d05ee170c3e388110cc20cc43ed87b30f6205c42f889310dc21f5c2a48093085a2d8a049c81106621b843eb85492076024c48d88d712ae27244c0899b1a0a0e041888c56926328044e58a1b0a9640ec5f089828f8f1f7c7c545c385ee1f6c3d889af135a26cc7fe89bf0a9616e460742f785ee27cc50189b709ce1f6c51b87c7206e170c7ca47c7a07e278217bce310fb6411417b89d913d2170c7bd42f78fb6411417b8931144a29043e3805501ca2a940fd8f4692631f6c8198a850b871f6c49886e50b852a1655087db01b61f7c7d78b2485ef1f6c82281710be20bdc50589fb144a23bc4b78a410f8e2754273854b1a0a015429680f501e610245428f478d4e1b244d342f7a08a1f6c81990450fb63d1c55086e512620bda7a3cf4715de40244e550458dce2ada821c6e51d1d40fe5df89cc9c031b244cb4a838f6e2fbc5414c89902a0abc394876d0f4d10f60448a35087a19a43ef8a3a887b3804044c089087a322481f89e10cd21f7c4f150418fb231fa644c43d20823e342bf8b4319121eda820c089087a40fe3058759207b40ec373857f09c64076724842696db203c373883989c62db221ec08910721f6c80e89e1087a28da80ec6610f6617c4163901d0002242c4ec88c713ba211c3ed821a9f67263461189d4907320e450189f309ce19f44f04839858e3ecc41c87db14153ece81e903f1f661f6c4ee854b09ce27a410d8c0f1ef53ece7d9903fa07a0b1c74a503d8fb600047c689d713ba086c56c897920770cd481cc585046d40de4088fb58dce2b323b1c49909c902260b8800d146a40dc7da8089058e3e92044c661145a19a451d8729102a279c2c4876314860d5415b8a0913f20224445898a81130304535808905b940de0b8800113cd3ed60b88e0193f23ed44f34b5989be2d62061c0c30b7614326b0cd610e3a29d47008fdd8186143238ec71d03ca2a6a701c5a71c053b7600c8fdc9d4718840004e4786e23a8a57ec36b15f9215668e88549c1b2c047064ca39a3a328a699cf3d1a6534162058e468c8b191476e415d864605723abc6c10ead248600b892086db152c1b64071858e01c2323c6471a092eae3628baa9e33106478c47618cd21d82778c3251de12fd62d28bf49caf205472b478d856e1e327ccc3251f310e8639f83a09fef0adc7fb50358d861f0a418c56b10613afe24f8ebe9933085464c4f5190163d4243bc32316e911ee23d8876804709f4011501b813e092a0b8c7db02e13e0e63f87b69977406c4c2493d94423e4c50389891ece) (ReplayFast.packedGroup 6 0x139c27788f710f215e421a86e5113e05244904021954223e42db85f9002a004c00b811d010e008455380751a0a14c401986a7151223945528eaf0cfa226c1c5830681e32a9c03a8aa51d5e18841ef8015002e004c021803d0dca2f4c21a83cb0af223dc0448df712a900ce3108aa111f20f7c08e8015002e004c021803d004200cc55380750cc219b47df86e5086a16142bc83cb11ee2f8407888e5154a3aba550c56d002e429a1efc6e707be2adc75743df95422ebc3f18955002a005c00988f7008600f444e903b1166186c1e585a517e623e42b683de975f15e42d54aa1a06e351c4088015002e004c44d8381175e2a846c788f904d60f2a5d7c015002e004c47b889b206e351c6fe830b056a20440218baf20be1b6c44f87cf03c60cd45f683ca975f40dc6a383811bfa0c2c15a8bae9543158c62c489d8afe42b208ecaa1079604747e1903b11392ebe53d8098954304747e18013002a005c2a4889d18b223e4021803d0aa642b4459411d8efe42ac44e8549002a005c0098043007a2a8408e87c9089210d47fe84010082248208ec77f113a42ac2a48017002a004c55c8c071f4e1524855889d0fb6301c04c8dfd002e00540098ab9113e1f345538043155223e430f8753175e22cc2a983cb1c2a04725d7c5dd1fe61472550c017002a004c5d78aa111c92ebe00b801500262274855890d113e244404c8baf1bf942ae2a48015002e004c01e8aa711ee42ac47c854b0a9e22cc1e590af0376051a857c0150026005c44e88f7215623e42a78335079542b63738a68a157005c2a490a78026005462c493589ba346244ec5ef113a429c3df489d802a005c009889d0612152400a80170026010c01e8aa7063a0f2c0a38543037624d2854c4e30889429e2a48015002e004c021803d0d7e42a404c90ab0bde1b0c36390a6a15742a404c8015002e004c855801f0d922272855c015002e004c85590a90132227c362889ca157152400a80170026010c35f803d0896138c459844921522a9c200808911ee186c2a5854511f142a60098075002a005c02186bf0d71429e7e18fbf0892112c20084e311ee155c459415d8f82005c00a8013113a005c00a80131b1a0c4c757815d11c9311e2b98c469c1313c470450a58ace10742a250a3892a126c32d4cb78bb632da850c53d03420a0284fcf95050206842a14f11866221b4574821315213a6e46683bc8c6b10746068635096e1a8a710cda1165f3a6c35c48a39c9211323afce271c6e040c78847278982112a1f7c4570ebe1bd2003c4e917061fac285826902d212245d8882700a2210c44088a3000e03141678b2f0e4e1eda003c007014219e41f74b2f8a1612247108b2f14dd42762fa8a18a137084c4aec95d05fd42664ff8a0b0b5227f2548c915015a2a4253cca7913a9329e5c989808ef3329c3bc89ea9a7334e44ea5097941e28643878a12994f1de46534b7f9f0a2dfa84ac6db156d417e836876f20bd0dae1b5834c88ff1fac3f7847f02ca3b2a6c8c5a31b21424e07790918aa63762847c5751ff942360f88064965b1cdc63045ab90222cb20d5c5ab035535f66be89f89c372a5450c8a250b4a27ea393cd430cde1c9a597c89705721c9c563c6710f6d0a0e141832d165e006400e8e1b158e367406b82e9041e325a70dca410b520cb44fb8e1b016a0b9c845c34f17052cbe33a8283148216a41968915016a035c70d89f685072cbc141508987fa1492597c585165e0cb43e986bf155e201c5205087967a0b92842c41707ea111a58ec06514e22c7283fc9f91afa41fa5a6c9fb141628642d28b4ca1071c6465e505ba0b6279a19dca3f146a0cec51d50818826111283fc50d0ef313a427389fc89a3106c2688446891b105c24644879ca607743bc866316aa02fc24382cd06ba1edc41786bb1d2541f625b84c30cb9407e80f8694a0f709ec03250799012353a83bc1fb0d6d41d618989a2a0c341842ab8a4e948f291c3e05073940619cc4f9507184ee09f41e1506f83e21a5a7e1c0171f8536be38a8717105d2d1638f8dae912b27d42a68a0490df2d1417842a9808a0aa44378894a0db1b543594fb19f6225ec2ab8980a0d727944ef89e90436312276fc5a71dbe380a834c153069109be13782549b8700ec01b8dc31225419e38682a70f0d412e5c489129a2b120451f904b1455120668a848113493a7e00d8e9ea0cb275c2ab89dc9d3f105474f5063857a19e2830ca1d0d8e288282fc6d705013f867f089e4a0bb27742a589d8a0b72efc4e950599106103282bc9ef177a27fa82ac2b10f4d414e76787bea0a313643d4504f8dba0562826c74718c1412e36889a2a093269c38c89a2a08f28bc74b89a69d8b008c7624b53945e2d4c51b50438db225c281fc1ef0d3540f60d48bca87c30f84694503394b226d280eca3d0cc628ba809c41707c540264dd86cd136934460f88d1099eb15dc67a4efd83da1a5a635c3c11dfa0f120b8c17118d61a5449c8d2286a70d4c4ee4fff947628b43878a429fa3105c221425784ae3f42755c57d1c9a035c1998eab0afa0ccc52a80570fa53ff640287cc9fd305c41f0828095232a4448a4fb58e0a1a547d74fb3842a1ada6d8cdb113f53e665c680149f2b12fc26186b29f0b0a4c14786b48c7f18fc32187cc9f030a5414c86b499ff203c36d8cfe9e9f204c0154f49944a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c2c88163079a29b287bc37b05cd43d61968f08a1e7078c3424f098b0a1b7c3eb42fd9e1a0e4c35c8dfd05fa3c22878c1a3151543be36f823ea1db13dc2fb423f847e2cfa875c60914c522b61e383bf032a22b2874c6d72181439e402802a8847108c35950e5936e1d644f050e3931a289456c89faa1bf287c86f89f485470a8c4fa50e189d2302a86fc987142637dc4dc50dd93b6275c4bc8df71355083e373820e9a370c0417f8d1b0032086286cc5e111b9323e6478012a1a7284427489f29007283c27489f08ae3266427489948667018c02f85e91ea1083e40187cd0af2200c3e687cf0fb21f743ed820f21a6160c1998571065a38643bc81e9135643644e050db8d7620ba86cc9e30cc6302a869c8030f9e0cc44018d130f9a15b43ee87db21a534d669a89cea1a707a44d589d713b227744ed89790b4a2dc283bc08301021df280fc993056e263a059c0b300f5041e2039076807f041c01f4f8b9716264228acc1b18e908361068a0e841f1b8440187cd0a92407c37087370d2a0f9440187db0fb21f745fe87cf06560eac40085a30a2a15b410787790a16275c4e18f8b177d407e39b86e11006407c3e6423f8ada1b7c20e823f09863efa7fdc10b02120854109807b00263b641fa8ffa9def06ec40a83c692631b8c4984dd986022c3c0c990ac84db09b4869826d133635541c58309131e0c6c4b98dcb132e154486c89991dee03946ec50d984da07a43f18992905720ac4cf43b38f520ecc3d250d593421c3c4ce50d383d2264a136c98f0612355418d90d3101a269c40a89a30eb2264c86a8973037603f41a7826ca1af160432b426d8fc232e44d040fd877a435c02f826d069a1f8c6108ef701fa057a86bcef905fd434e4b981bb131e434c86a83c5078209d477c82ff21ab0e2c3ac8992a1a725cc0dd900121a639967328b32a1a725cc0dd90010b46263c4d390d307820e2c61c8992a1a7269c4b9900121a3168c5f750018b024002732c3751cc9433e400839b1fcd3cce1578f32a19b06ec405832f06e60f1c72382b111c22ccc7e150cb8376160432f4bd18bba2f42597cb2f0d6529ee1888a7aa07b18bc81e862ca1931b244d250c78db21a8a59dce49167535862fc89ae9677007c29f44358ada1b94606841d1b6e12dc21a479b86623b8a21bc37311c21e6c6b082e6841f1b8444c8c65167610dc215901f0f4a1ae4139820f03e54316069832505cd430e066807aa1831d0c83740dd81ba0b9a474c0e51bc104b618b812d025606a447450bfa11a0b9285ec81315e142ee842841709ca12dc6d04db58e5236d285cc3c1078e0a4415950b78dca2c7266bc4bf0342004a3b6c5791d19083e00e8019041e1ac434b476b8ed61db4009475580322f6c66b84c10ef5129e3608755094e1e1285ac0ef0a9e3782638c9b11c9626b222ecc191e790fae28f849b0a410fa619a8ade849319841f483eb005213a45a4875318e21edc56a81c90252164458080a709522084433888d08ba1c1c7ed8a8f17420922067c0cf00f542ce04489f317e61f7479c50b1864e2bfc80b8e35163e15b408750af9df20f12856cf8703792f8e40a8be2a1571f7c74587029b4f19ac6d350a7882e0fcc221505f88463fe629f860f1f7f150c850853e9e073a647814fb1815a15247914f478d2e1a540f8840300c93abe06c85df0a3d37be3a8898692bf26242ad89f6815b18e46608def0a92150c29f81a10c12183c0568013021a37f476086dd0eea3d1c1918f568c733ec47fc40ad9c9215246f78cc10a7e150c0d0801b1d5e02b465a895f145a262c4fc8a170ab2288c31c8fbf1f870dcc7d34fbf947e39c45214fa7901a200231ccb810c7211124afc95f198215246f78543021234ec626495f8a9237bc660853f0a86068400d8cb512bd3b1e2748bbe9d5f32d436e895f9c92257a65ac6d91bf902b600c8cc10a9237bc2a1853f034239246fe86d91c2a02b424e8cb4815b02b46434e1584f607d26fecf95050137be20e8cc09b13286c2fa8a0e9a3b347446d4d058ee61dd40094c59871e004a614ca091bc2285a600c9c70b4a272203fc80715e101f63a88a3e80f701ec03f807d00252a9e4c58a1713a62824552c60118512a8676d838f07852a264fc85af142d29a63b8876f00252556271865a924330042a348f9883634ba47bca1b0d9e266a472ca0f0d9e2662459ca2f0d9e269a458c26d0565227e1928dca9137147428f83fd10f3036403246a78ae6292a303c1cf042d17be7638f6c805b0774002802d05ae05a46c4456382062b021efc7eb0dda16421e5c66902bb13a433e41498e0a392a08ec0370072218448340f1865e0dcc1e040998aa218ba043c8130fad01d6372890d08022ae46f7844d0c9a08c2021c33115bd010624e851c807b0c9c17340338b4a2ef2010c563083a1b7c641801f9a9a10d200bc6d1087500562b98a688027004c2f7811d02b9004e01980211166204c3e68033004222cc40980150026005c1ef801f0c0e22c41958dfd1a8e1afc00b80150026301c37280991672227a019c0210afe22ca010c0150026005c1ef801f008202643a98aa10c42004c00a801707be010404c88f90bf2007c08e8043007a008435f86c1086a3efc2c280f100660f2c5f08d4680831b7c02040218c421a7c0108033954223e41ef8015002e004c021803d0f62) (q (ReplayFast.packedGroup 6 0x1b04124850a8bfb004409389c08a2b00444e0884712f2275c2a4855916862772008c9e10112276c42389df13ae25e42fe85150022231a28ac2ef13c213a428a48c78afe3fea008c331002117f64ee89e10cc2231c48585590bea1694274894119562144094815f0bfa0542423c84713c10fa62c283e8908f0cd481d85851f11061e88b89d70112276c19a86210bea33bc423905d100e061c4f45117866a243278dc57d0fa507760ee8f1b112d44560dd8329078943262a689d89ff70cc47c4cadf1ef627a20c3c8c709d2169428687ef02d2142c3f58489128e09a45d8884d0b26027c0a881870c5d3dfe308810321493976109803e8bfb17f472e4007800e2dba78dc7b10f6a37e26eac3f30a392f665688f468e03158474646a387ea404a0adca3f09021c044fc86bf1e3628fc4d286c9146a37540ad87db2182285c58e80610d46274c1c08f7f1412107459786b915fe07ec5ec4f7f8c02308c3bb898a9e1710742b38ff88d47430458e837b00c20c8c7c8887715fe3e1c861829107ea1fd4632415b947e26943648a350e023754521815b0fbe285c54489f909d2290c35f87eb16c61c1405686970d2a08560f883ff0eed056e52186bf147e26943648a350e0237544fc8f1b067223ac497896b14761f940b887510e12056c4e982bd0fd6168c7058cb91dbe0d3c10a86a3083a282427384fb0ce229bc0798e410452313a10ac083010a33c47ca86071efe16820adcf1b147e28ec38483390646056c1818ae9042a3c541c980970fd6130c2d185a11f123c2c65c415b864638740f880e51ff628245d48a230516056c864841b00263c547ab50c982b61acc3518cb5096e168486b80949ff710747fd86b88e031afc88b8a3b0e0228242b08e8d14922b046418b3f03423c4a380d11714761f7c35f8f1b147e149c88a8e8d0a9215ec5538701219228d2380cb5d0dfe2b443808e8d0ae610048098e7f192207a4109907501b200fc08480b2a22f28fc37586bf222a3a342008b5d0af625c434c8ebf0a4637540f780d91c9201ec0329079091a28d26eacdd51e3544562408a3e9e37279c3f08a3b147e445c3ee8a430e12445488c8f1b183e292a88cca3f222e445435f8e8d090144564f387e3142e1f8451d87dd14861c242b991149e37290c5168ca91e362d52126c24d0699445e4f387e30fc228ec3ee8a43147e2a246215115997a288a87cc02521f118ce2a98632894f198425351118bf214d283fca4520fd41e636390c888bb13e422e471d8f7203da2ddc6cb18f90fbe33483ee82bf15642dd41558d821c72068c5dd20f101ee068807a8213055403d40df821201ea064c0c900f5032e065807a815f02bc03d409b813601ea00dc01b02bd006600c80dea21300640af410d80320432087c019021d044600c81109e7326642d7899499ef10642b785449697296c67b87be8bbf03542ef8b4a98e303542ef857716951a3672589fc887b26c43ac89da819b1db439880cd0e5210f43f08a98887b1f7c066870518e23ce488487df0e621ca43ac843d09d21f844ed443d86561b94677843d0d1a386c5b15109819a1ca43f08e949f3b00b44c44f398eda03343ef87310e521c1437287e11e7213148888a989e731f843b687df0e621c1479c857f1f393ce63b680cd1e7142c62d78bf29e731b9439887290e0a1f3440981e90fc244244ee4e019c02280a3b6c6e50ed91a3e79c87ea819b1f8406683311219033639887df0e6a2b44399870506621a3c3e78eed0eee204c17380cd21623e7688889e9146e269c4c68f9d13aa0af453d51139e7227ca320c9d50c82282a148c291078d444670d87eaa21f294c51b510d8da61b1c4cf446f87ea11ba884d1091531442e0f489c0a2132c9474a5107943a33444c25105854a1e1a881cc37133d440657f90ffa1860b9a87ec6d3171143ee3ac8974a1b71b4c4ca4fd187ea3f4286bc1bb21ad41d60098773012d2d9e2b38b669f270c744d14ddf8aae14326cdc5f50b2531de2fa812896d737ac4d142d5893e0f041df817b04ee0192141c0d310ed026604c857b13ee00b451f8551183a1f0435f83090506274416a83731346431417286d1145607c458e42d5805a28fc2a881a7937636344d140998c4215ec1cc8a410a4e3e4c4fb802d147e15447b388170f820c2414189d10a1a1fbc04c80b505aa0d3c0d389bb10320bb4148c3c105222332141c02d20ea28fa0a0c0d71f4500b642b8585066a00b450a8089121a3aac0a089d108222b7c3f18fa0828300b450a885701120cd44868a2b1d5626ec519858513460ad4330830b0d8a377a016c33510ae28cc14189d116d60ad401688471bda28ac63b8a06805b00b442c8a2a805b201c5208b6b022e215c519828313a20ad44b3892b11ce19844d1830b0d8a078c16b835b06ba1edc6fc8141005a436a5b5c3350b0a26ec14189d110ae28cc4848adf0fa628ac52086bf0cc20ebc5b587e11ef52dae15e8bbf1b2613a45038f2b13ed0a0e19a858510ae2f4c51590fb1376366c5a18a210506281c0828c791b9638d41cf8b6aa1f72f4c51588571466268c36282c70b0a0cd456f8a4121f63e7c1c582ff03f61f847b250fb90ae16145e982c721f6281c19a8adf148228ac5198813037643f47bd838b01fa0bfc1e283631df143f627786610cf943ee19a8adf020a2d1c5a18fa0a1f3) (ReplayFast.packedGroup 6 0xcac7ff4ab18fce343c84a8fff0a5e1334407c42319ae2bc217bc2f70a5f0ca40cf85fd0601101640790f485ef101c2118af10fce086c26684051e2a108c57889410aa6343c3f390950e763a8c00882f719961f8c84b44059c92133468787050fce138c2978de91ffe2db42bf880f1192004c55881971e6a1012297cd0f1c9213342118af10fce086c2978f15905a3ffa6f4c42315e21f9c66bc21b105914be271857f101e232478a419f88462bc43f3821b1a1e1b74382819f080e106c20b8de9099a39244168fff212a1cec2978b6d0afe138c40788c919ae3c565588b810ca914be0728af10fce25042a98ea300221f8c84b85f309de14ba6f4c1011f3239d219ecceb1281067e072842315e21f9c10d8d0f0dba1c145ed8f150202064c0cf81a1007e133472486b905f60cf44a085531bc21f0484b8fff122237a219ec6dd09c600c440a83f1078225543d7837b04ea3b6c19e4f598ce625a278acd0f14d234ba211cd0f0dba10745ed8f150216108a78ac7e7083a086c560854312d2159c2b689411bf63ffa76ec7a719d21df275cca270e1e28c2615c33103d123163f38d39185625a46878941102240ec70b84cd118a2bc2615cc2b1e2a343c72488110e0a3ae437384e3113a3b7426087a49e2b40ec6874ef39ffe0cd43f38fff2072343a6f4c089212a1f8c6b3c1e9002130ce3828d0f138206d440a8c330f5e197c637c2b11d3130ce2718d0e938320545348de9138130ae67f8d0e97f31c146878bad958e298a211ca690846037a563c8150c1e18444e0ca6900260abc3d342bf857e2b1a4a0cbf914350e9e38b870f17d50bde29385f91855086e7d7830905ee086c86a89c11ffe0c4c69c8bad184229a41d38f5711f2004a1d3cfaf175a0bdc10d90d513823ffc1898d391282308453487051e2a0e9c0e94c2b97f23d2a26aceed073613521d3c21b21aa27047ff83131a7225045d68f151f5e0bdc6108a690e0a0e9c36e9050975b250410d90d513823ffc1898d3905ee0c247d78705175a227c63c805d039e31bc63c889f00ba073c182810518560e6c1724c2b9fce33da5fcc70f143d2eb610d8af1175a27047ff8bf19d9e1ef25d6c30905ee086c4a089c11ffe15242a68969157e035c1a78eed170b0ff42928b1b8b461fba578ca050e1e28024e0c2f720763eba4a0c21b05ee3ebc86a89410e7525a64fa870f13e1086e17b8faf134e086c4df89418632250210dc9a705ee3ebc10d8d390626250681d8ffe84370bdc1848faf20763ffc766821b102a25041cf8abf1f792506766889f17e1086e7d7830905ee40ec7ff8ecd04360c147a6810112d23ccc0dd8bf08bfb0e441c98012860b3c5444f421b9f5e0bdc81d8fff1d9a1c14182821b18f233dc0fd84c303a63d6a10dcfaf20763ffc4a0821a860b3ebc17b903b1ffe3b3407281050bf9086e7d784d9061240ec7ff8a3d0e0a074c3d58a37176a07ec182839b157e3f2c10d45fd94163ebc26c830920763ffc382894103a61e943d585fd02b207ec84b82ff0c020e6c55f8be513f52506261888b17e117f67d78a3d0e0a074c7ac42f78bfa34e417b84cd21aa0c747ff90371f5d1cee58d89b485ef17f469c89a7131a0c747ff8317137e3ebc40882f68bfb17f44d38311131917f686a8311099b261c387898286f7205477683c1077e06e414ac2b100c9086e3de8ffe83a71b7426c87a483330d8457e832307162d1c17f8199069a0a540e9826f1591066610d81992211086e05881990035061e39d8c6081c70ac483887ae802300444f4821b030e231c7af40118022439c2fe89dd06f6250400880e3138213342c4832721b90dee7718010830f038c4e088c71282275c10d801117a625e40c38af1100a27741bd89ab170a359c4ed4b858fb6061a578c0e313822f4c4bc80110dbe385c57889d8830f27a407189c100221b7c4a089d7030e27745b8856d17f12dc636f8c2a95e3038c4e0894113ae086c0088c33005626ac5b889dc86f72f4c36b90e9064e42dc57f8e4900c20dec85d90fe810f0cac04340e380221b7c5c280e315e12e164a089d7170a25e45d689d904362fcc4d540e3970a2eb407189d91282275c4098ba913b92eb65c288c700222cee2b68e17083a204c59d4abd9c9210d2463c8c7128215b47c6821b0b0a25e42bf89dd13ae004436d8ab7204523262ba88c89283004455e8baf00222eb436b8af9170a3924224c6d70af21004224844d0836250257cc57515f12eb65d68baf13c92eb64ef89e90e32086c3f54b8590ae0042241c19f021d086e10d89d70af2120c4f288c780221b6c46344838436275c008848313d22af64038d848907264c3bf821b13ae168c0088579122208c428e833113be2af41f289ab0d9e120a28ac1cf03e5086e27c85150c4216942fe821a8a2b27740c3cf4f002102f620e8ef28023004428a89d70112276c37280bd0b5e16944f4805b13b902f60088b85030e145404489dd017a0cc486e40bd8a2a275c0c3897913ba1564008808919de27646a980bc830f004437284c5030e277258cc6e1154512ce2268449096625063b18b5c8a2b1db4008c515175e0042463c8110f9917f63ed89da8a2b27847bd89e913ca277c3608011100e1f642bc8b411631004604489db0bfa27744eb80110a2a27044f0832b13be211c4f288111759211e2fa85a509d2))) (q (ReplayFast.packedGroup 6 0x392a219ca1913f6282c4c6854f086622d46668e1b07ca372231ac6e50c692e9650c89d513f6282c85a898c96131f840084acf8ef22d8a565c4dd157b0ffc226405b8fba016a55acc950a960f943168ab5103d06b664a854b16120db40d6405b957a00440f486e500b52af6372807e9577125c22248e394ce2a42087c3310726238c743810e91c70cc41818e3514ce073c2bc8ba7073e2cda087c10f204918ae06b862a91531ccc5688eed0883430c7e64275898a0cd40dd83c507823cdc13a8065030205f432f84411b6521862bf8b188f9b16bc621478d9c0218722cfc85901db392425940e981da03a45304485900e0cc41b983bf078e065445481bc808f0cac0238efb082e17f47ab82ff0602397400944278af23c8a10bc32d1e35041e19a8f1a802b00547ce810714821f6c619821713a2109c3e68aa5140d109e00a810714823e740168fd9174a15247fe8acb0ab2154c2138a071c92008210bcba5002a041c5678a40820f041c21380151f3a085c71d802d1fb22e9424289d10b3e1f8c61985af17e62cec503459f9f3a0c3415a80c11fc5121600a82171e8a0cac0838427002a3e7410b8e3b01821f8c61984850a922dba242cba50fa5085e3a68fd9174a1e346348015090a041c01690bd06622b2c57f821701023e1414d90ad077a0d3c2cf478d802a3e7424289d10f9a281c0778107084e153c709878d0fc63784619478d9472198c7f04485974a2c7c2b68ba51fb21d343598015020e281c5d28b1f084e101c5d9857f1441041e7ec810708930cc44884107802a2e947ec8af915961f345038f671c7624447ce85530e9a0c2419589d101de21840838534802b2e9422487d3066a0052224c585002b2e943a88015143e42f422484270ea237bc2428a3d1c76030447185af14261f8c008878d062e2682471c751002a287c2428a3d1fb2204c4718abb195d238e3a880150afe287a224c751002a287c5d28af8802b3f643a88485147a37bc22484270ab2320471d86211292409c50280c113420c5c4718abd0029238e725878d101e284a224cc811c7637bc3108751090a28f447189270eb63f644d08e49062e11247d78e130d9e078c48e88f500220d741ad8021140a17e42a9903d0fc6349a224c62108923f62640cdef174a0cc43e985490c421d44242856d0af228142138949204d30d62038ccc8f9b30d47ec44858fb630cc3a88fd9174a201c2428acd0f9a0cd42a48c81084e32d459d8a04996b13a43008d3499032e944038acd0f9a152424283350fb630cc8478ddd1aa628142778d34986728543a88a12980f3e7450a8a21140e424c4e84bf9936225d484989a897bf3764578839321592e9636f8fd896db2e5451843a580221fbc1a78fcd07492d0e36b8694960b1a541b88ad095e30dcc558c29105c925a63ac80108c570ba40f8862b05cd00160638005203512ce20086e50af212ca175cb8706f22e1c0f882eb170e07c42f38a710a361a6a4a8ce270ade040c65a853e928328547ce8df71375093e1278702923316d441748f9940a2e94814449580ca3a6432a84950a39231e3db8fd3056a273a462cf4112ea0c444d4489d92fe03044f6486f8b862274462886f03d123164dd89b50b86263c36789bd0f7e37943508c2c913b159c0f4486f9026301a2b4c5691685049e008812703d120b634187eb07ca3642407c7e300211c9e393877c800f16bc00347d78c1e39da39dc61112a11336260877c88bb0c9455f43b988ba1cec3f385631ffe343c40883b90dce40ec60c8a6b099a2bc469c90d504361ea60778bde88bb11743f385631ffe343c1988579046d11763d487e70ac63ffc3eb833112d20054044909709d216bc687881118fe40ec22e8a828faf1cec3f385631ffe343c3d489410dce1f9c2b18fff002a022484b89691a1e204463f84e90b5e1fbc3db8df7056a0b3c7078b6f0a921f5a3d4c7a90fce158c77947a98fce158c7ff80151a1e20443828e490dce138c5b6857f12321e946a6877c8ac7005476787e704361efa297c5b519a50ee600a8eb8833f04bc74c40158fce00540cf8fff118a343c3f3819f175e3ffa19ec60f1905067e0cf83b912820cf42ae85510aae1334578856312d10ee63f3880f04361f042a48bf918662bc42a68968867b1f9c416419f901e0054687870514d22704437852f033e004c44e8af1067a1cec26c81d31d921ea41dc8607159122760cf80131a1e203c5b2419f9a1e29a4382880f1382250444e87e7033e425c15787a9098e320244ecd0f0aa238dc578486f8fce005469c82bd1a1e203c534838110de1f9c10d419f802a1c14687880f13821f8c297819f15e21f9c69c838114d2107435b81fb04362c820cfc7e7033d20b610d87c0867b1f9c69c830f0679203e36e8d0e8a5f278c38789de884716bc5de44058c1e184400940159a1e005417bc76f11f1067e10d833c802b067c68786dd002a105c14082f7212a10140f48011072a362a202c89d080a392217bc7e708462bc410d8fff05ee133467589410fce343c36e842315e2086c2718581214e3d6217bc7e7101e3ffa00acd0f0dba0bdc00a8a691f66004a00ac52f1c9213342118af10fce343c36e8ab10e7620b44638fff0aaa332c018801507ca2c144b44ccb99a22502463cd0f113a231c7518940905b067c2118af10fce086c1ca8301105a) (q (ReplayFast.packedGroup 6 0x405288c90aea10cc1aa82b7058e104481d830d153e0b640eb80b519f6097448e8287141e076448f8af319420e040398c5e850f15d458c41d99b4e371c5138db5146101ce208903b061a0b6404f816303b22b1403988210b66219c3f9871503960a1c178425d86aa0adc18682d9153e2b14219899112e623fc4cf899919420e0405b8da718be09740e18d9514de16cc42d87f30e46079a186c2c7118a2644186897284eb19dc4e3418b80da054a052c355056e0b1c052818b04ea11541f38a1b12c21c1438d81d705ba21645434455814a19d40c583550fce115213ac18b014a0d543f382750cea11563ef889084eb0d544b0870501120b1c19c89f10dae1a5c0eb86490612145c4088e94831702947a78088814b11547a7843306aa0adc13a818b13da283c5088455014a25fc3118998814b204c46989ed19fa13146f689c70dc21de40528a1488ab1f9c70d8c38831709d415b82c706723a9c4f889f31d2a1b8433b89c3031627bc2628afb12f61de41868ab3153e27d40eb8db484eb0d543f3827511be27cc4918a112226434c3f9870f0e461c942198355056e19f444b86650cf636541258c7b1cd909d61aa82b710c619843db827513da15c40f186c50a060b7213ac4e913ee30e440884e90ef20d543f382b7058e0ce470d858f0ada0d1c1bf8ff11e7209d4324831712f510ce219894b08aa25ac3ac881108fe2a7c49d81e31572256a23fc0010822250c81d830d126d1156026804900d201ac025806708aa2fac7e7893a88ab1154219894b08022a0222ac319127510ce61c84f90b7216bc4ab8953086625ac0448455018224dc2c1847f12b62c643ac447f8b0624ec48e830b12861b7c043445589f20224035806900ce0134024804b06aa0adc16c82dd0612115449b8583178e2fac0f1893a88ab0c5c49d4433886624ea091c67b024510ce2d789610f7201a4033804906aa0adc18c80f705b2317c31280bb0a02054c3db885310d21e0a217c4010ae61482216c31706aa0adc54f81d70c461e0448e84551cc6243c48f87c30d7e3ab2215c2af102a06ec77b83c500463c5a1e9c06300be17b21e6cc7900ba372a086cc831582068408643b78ac219fc07c85211a06392403d8065082a2aea1d4c6d902b10e9620082eb0a4603645388b0d10010e66206820d895212ac2c841e19eae0ea418041d58bfa36ea0bec27902fa01920ccca011ce227f2087c20d1306272c6118a00805f351401740a190c61c64347402f8662011c01786bf0dbe022403f827101b6386c070810f0dd602840cc8a2b1f3a2854519855909d21984541419981120b1c624895b141e289c4ce891f11b6200c3a987ef069e3f3405a887d168a164c2c88b150a2211fc1e68d94814323bc4d38a2f1482286451b85c709d219843db8249208e2d4c43e85110b26164441d81e107a612a40508cb2821f011c01786df011201fc0708e1b04e21afc7d787eb145e290451e8a19146e092465440e181b6362445a85f5213a218c508407f8662201c1f4848506e62bc417290ad00b70204466402f808e01fc1988add0fa615242c2802f0112396c3bc805b021e21b44718b0280b7354c2678be1028900be19887d30b0a2b74017804700fe016c3b9815f127a03847a58f6b1aa6075438c87e30fd6004421685f90931038619887d30a921f7c070415f8bfa3c42070ce1b0ef224f406680b51f9a0d3c3f78640819b386c3bc850d20ae27ec4f6908313e1016e19887d30b0a152456e807f0d661ad42038a6701c21f7c05a87791aa6386c296850d13d500be023807f00b6215c79e802f019a3daa017cf3d1f5e005406688ef1266269c5178a4113f628f45058bff144a2634367802f02be419c70640cd9f5e0cc480c88910fd60d3c4a4842d07323f3455780b511ee1b3c5e2899480b702247d7827101b6133c70d854b0fd628bc5208a19108e28da023c6e500b6033442c842f066233bc57f83b70ef2011c85e8e1b1e7a354c2159017033238d474380e516b614c41d28a0a8857354c70d8779174a3cf449e8c431b06273a023c42f066233bc1db87790dca2bfc02d80cd10b23d3c5e380471c363cf46a98e21080e10ac7da852d0fd6282a1dbc6e5085e0cc457f8cef00b6033442c80890fc63d3c5e38011008e3884203842b1f6a36c42198635176626544bd83b71d6a270a31ac9c90933266c4c08441857a0e04759443397721faa023c6e5066238740f88bb718ca011c24c8748885f10bc02d80cd10b2392437284410c6a10cc7a78e1b115117064fb8c4313e9110602d80cd10b2392437285c113f610cc50c8a3719de13a419584408b83016c2e088131c36033442c88a991522c264fb89f513da331c4f748b5942a17d451048a9a1be310c4a08a208b83016c06688591c921b945668df3086622d43ac80110b82270c4bb89c7216227122e0c779056a0a8c65d85c114062acc50245c1856a42cc077854f1bc22acc5094441937e28f47e389d4885f02243f185c10021033658486e506622bfc21780cd0d2e1a540f883ff07ea3bb42208064885f1b941988aff178e10bc7108417085622a4632442f8dca0cc470e81f1217a2f1c5db8c65008e10bc3b187731b412ede372833115fe0ffc1fa8eed00ca430c01e4b09976e2c242e0c1e90b8200aa5dbc7e110b200445db86e519c922d64d689b11d06) (ReplayFast.packedGroup 6 0x24da0e1c0f700d601a4033804d0092012c48281c317d607dc0fc81cf00c609ec0e589670ed242ac35b41cb8fb225bc07b808f01221c6436786b50e9a1e220b3c72902ce08820e1c905127e03dc0e181cb0442259a0e5c93f120a070c07b808f01220c7c4b58b431b8a1c1435a874d0f15070e34980f702ce06363f08759128d059e3b487df0e06123c7458d7882a7373449f40f78fb203dc0b3815312ae0c7418c8937127e206c2ab8551129605ae795894e82cf25bc07b804b009a019c034806b00921b645f586df12d60c741898319126e250c49f816b0e32059a0b5c6bf0fda1fac1a7845d129616bc4a98d711a01059e36e896681ef03dc0a9c6df12d5048e0858f1281ef012c026806700d201ac02486d9018f378c5f540bb8aaa15344a580d7126d02a643e820116a212b42064071836a193c3b58fa880db0cbc77b402780ca3a6459140058ae634aa001c07300e2000c49780bb000a009c219835512c21fbc133848b0152031c62f81c300da078c64d86ef000a009c4b083550fde122c133843317620adc16382870f6e07a46f8838280db25841aa87ef091600141338027086620bc039892f056e0974186806d0f6d031e002802712c20d543f7848b04ce10cc05d80030152209c43a884300e6045c15b838101ee097419082d90f6e14047bc40a980e601c451f83550fce0adc163833902c216fc0b38ccf14460d1c184881503760dfc635400386aa0b1c3f780030b7e333c012826c8007000c000406d800a258413383550fde122c2198027106621ac417885d104e214c15b81e7017e092c054815300da06340e54003858e1884012826d000502ee00080730176262c063807306aa00140f18a2d056e188c4fc831705b202d421740c780e6269405dc62106aa1fbc01280bb199e000a05dc2c704d9000e15b8433000a009c1aa87ef12c2122c12e87b704ce20cc435862105b2140474980bb0b1e000c487842d04950096002896104ce0d543f7848b004e01c421982b71f9e1c7418c862505b2333c64d81df0a02009205dc00512c2099c1aa87ef0916009c219830d1231028e2c08142804b163c7494005856e0d5416e80250c9201c421989610fde122c0b580050cea028c06388271936214c421812306361edc37783450692063404f80bb02a5048e219807106aa1fbc4b0848b056e0b7401280050cea05ac0638c9b014601cc13089d30f6e0e040914261856e01cc051843300e20d543f7896109160b7401280050cea05ac0638c9b07ce1c14130898b0182318c4fc4261822e0bbc1aa87ef12c2122c15b82dd004a05ac21980c714ea21c403880050cea326c05186490642077e4b08073056e1edc07b81238dde317a063c2b706aa0b743f7816b12c2192403982611d6e0d240c6809f018e16bc62b815310a221940ef83810245077e1aa864903170b1c0ef40c786aa192416381df00e6031c4fc412381ee0c82063c18b12c21c146308004816f00fc00940a3800a0adc1aa82dd0fde05ac4b0864900e610cc28080a3016e098475b8349031a163c0a988511082048a05bc0a30a0205ac2d1848b016a00944138843018e0c6c5af89f8800b0adc1aa82dd0fde05ac012864900e6001428080a3016e048e09180c6816f0d543f78961091610cc15b883d1086213441382611d6e0d241c2858f02a5001615b835505ba1fbc0b5896109160094324807308661edc002831b016e24bc5168d431519001615b896107721bac1aa82dd0c9201cc1638005145a077e18c826c81772e0c063400586aa1fbc0b589610916009421982b7115e225c413883310a6210c4358005049616bc05d418b80e20ce41638f4480e301cc2198355056e25843f78cb90232122c0c584f903be16d4038864905ba00944138833108621ac002812386360c5c4d2407183be0d543bf8cb902321fbc4b0848b086616d4013883310d60a242c7885f056e1edc038812283bf062c27c83550fde2584245811908660b1c0ef84ab004e144c18c81e9199e0e0e3108e9283bf0ce416380730efe3e920c5c43300e6077c475877f13f23b7c41a884d067e12641aa87ef12c20adc038818b07060b720efc4990efe258438c811906aa32e43f784ab00e2062c0b38ff70512070c0ef88668317009c4b0871906aa1fbc2458119197210cc15b882710660974429885f10d61edc0f382890152070c76840bb867e0d543f78961056e140405d87b702a606340c544ab86aa1fbc4b0848b023232e421982b70c920b7418d802502d6209c4198853108621ac00283838a0202ec3db818b07060e143c190688317317c312818b0f0512661aa80730efe1fbc4b0848b023232e421982b70b122e0c2da8a891196243c4138833105e210c4358071061a192416e831b00090c361aa87ef0b6a25842458433056e0c3424c41cb8396317a144c355056e0d1c7fb82890395126612e87b6850f10cc1aa89610fde16d41438dae885b258427c871706aa02fc3f785a30916188421982b7158a2a7c16c8ccf1d2602d46d78dc70a3e21742a48577050e000c47d842d03cd0a1e245843306aa0adc143830d0f6d0a1e3388717050d12164f885af141d11fe2b5896c88ab24bc4758a6087cf2acc51a42879b8e1bbc143430d8b1e1aec0e18ff6850f36541a4425d84ce3c3c09141d99f2a43c2039c0730eb102964098ab880e7)))) (q (q (ReplayFast.packedGroup 6 0x72c2aa88fb0a9a243c2a481df12061b8c20081bf0385077e0e586bf007200ec0ef81f796a2247a0efc54d121e155447d8549080229520e5c69f0f72056448b84ef07a1070e49586bf11fe0c6420087c30a9215442aa891b11f6177c34d803b15a2309c49341bf8d7e075c0df8a55120506fe47f8039006a0c6411d418d8db2107459f8443096e3efa0b5c9c30a9a27120afc54915cd054e81889b681f735844d940f78d7e1a5452440c7942a083c50b40bba106043a00bc0171275024620e8950811b3a6403ac1b9000901ae3c98bbb0cbd01a61a78ad280cf176c1eb404d897e17f2012c7411f85005e012896b00ea0c64189831d127e250c49b808d129e005c2a4854d0aa202ec4a589570097092c22e40499cca34aa00bc02512d6019c034804b00d601240268017079e023e36587bc811b00944b5806700d2012c0358049009a005c1e786cb0f7a00944b58075063a24dc1898943063224fc0e1816b1062255a045c3731f1d01d6012896b00ce01a4025806b0092013400b8ac3079d0096012896f002e019c034804b00d6012402683cf041e212c4b3402580ce01a4025806b0092013400b83cf004a259c063893f0116253c046857f005e218c03a895a811b259c0338069009601ac024804d079e255c04689530112218c2cf895a811b023404885a90be618c2045c08b004a259c0338069009601ac024804d002e0f3c4318cef12b5022e063893f00ce01a4025806b0092013400b83cf004a259c364808f01160c24193823d040e250a063c0c70afe077a063c02512ce031c4ad86e500ce01a4025806b0092013400b83cf0d9203dc0eb8967011e02443c787050d2d03de0128967018e256c372806700d2012c0358049009a005c1e786c91c460c243e940c780ce01a4025806b0092013400b894d079d0096012893f00ce01a4025806b0092013400b83cf0dce40ec7738a6b126e3d044a787a91285009604680910dce42f481d8ee712ae24dc4a785f90c65005e025804d00ce01a40358049004a2fac063896b0da2054c00b896f004a031c4b5804b009a019c034806b00922fac36887bf06260c744a1893710ee070c3de401780960134033806900d601240128beb018e25ac368801703ae03dc7298962818f012c026806700d201ac024802517d6005c0eb80c71c461b3c4b38cff041e255c4b78811183236144a781bf1295031e025806b009a01a4024806701ee258c0128beb011e024406386bf0db6259c00a87070f11031e025804d00ce01a40358049004a2fac06386cf0452259c0e59095127d031e00b81d7011e022c11c81fb0612009464e8911048624dc18b8311127e057c4a14025802e031c0c686d91a5e1ae45348771039e181c0fc894f01f6031c00b818d03ee1b6435c8d2f14d21dc40e7860703f2253c0fd876f12d624c4012422da02207ca012c22d0c42252c0eb82350c02254c3ed896f0fc6251c01288a5127e1f1c49b42358a9a023c045823517ca363418480e51e9a24fa116c9570bf234320fcc08d0122042c5728921155238cc4a98957129617c42d2863083ef1b6467f820f084e255c4b7894b1d1e08fc4a7418d83ae06344b58427008d06364b386d90da6023c04586b903f608e2063c41d129e031c4b3818d1296011c87e896a831b031c4b380f7011e02446318705031a09744b5418d818e259c025806b009a01a4024806701ee258c3698c630e0a259c0478fda818f10744a786d9018e25ac67f820f12ae25bc2138e8f1295031e063841d129e03ee79185490ae603ec4ab40c7882e005c20e894f1296031c116893e818f24c40f881ef00ca430c33983091a7d005e025806b009a01a4024806701ee258c0c6893f03ee25ac063896f002e256c0fb896b031a24fc18c8c3712ce1b5434c8401129637ec4ab81c50ce624dc4a78f7f14d236da063c18d127e07dc4b5831f12ce0c64025806b009a01a4024806703fa031a0fbc1f903ee25ba0fcc0f7009601ac02680690092019c4b181f904ce09844088e1684c303dc047809104c1099e07b804b00d60134034804900ce258c0fc826712ae253c0df894b011e02445d7826084cf012c035804d00d2012403380f712c607e4047809119fe09864b3825d802a1e2a0dfc54b037d07e6035806900ce0134024870517460e9a0fbc0f7041e07dc4b3418d831a25ac07b81f7212a259a0fbc04b00d60134034804900ce258c3bf8015011e02443c58b010e0a1c1c35f869712b50636025804d00ce01a4035804903ee2fac0c6813c83ef063440d87f11c39079e36c8696831b06341848313063a250c49b82e9038705ac4ab80bb1de2253a0c6c7b90f7e1afc368895b1f620cbc70e40f781ee06340e181e712d607dc3de854912d607e4785894f0176155449b832f157e092e77685db211107e62a4896b129602b42a6894f083a2cfc7bf8dfd1e2615120fbc9570f7a05ae2ab855d0aa2252c0b5893683cf0cc485e87d303bf15244ab8c450bf215b44a741c3831a03dc0ef896b217a070a0efc0f7031a1b4c368896712b61ca44988d6b20de1ddc4a788a5126d070e3ec896f031a42544b389570d9e256c5c989371c9210d44a785530b3e252c0dfc5b9037d06360e1818d127d070e0e1893f00d601a4033804d0092012c6af8beb01ee072c0fd86028397078c047808b046a0c6418b896b2076) (q (ReplayFast.packedGroup 6 0x7c40f7877701960ffc20a83e308ce3f143f5414993862e244e2411d802e00d401b83130b0201244ea832f0376230c08b8147138604744e88d2b009605ac86883c705620a2c00389c6828f035c5c8836f1dfd047601b877f023a0c4c1978581009227540dd8147069e3bb426e8b1b0cbd051e05f829121720f047e481a31a8e12d430583d30cbd04762c081bb065e197444584dd1dda2ac205fc3c704ee42e201cc581037620546958e730782012c1cb81a30c3d00de1978037132a00e42a4854d0aae265c4cd81bb0092269c05f8d2b1346047405e8609133e195c43184dd133a04ee77688d6823b00e42a48037132a15344cb8557133606ec05f8d2b00920cbc08e865709ba3bb409d88d7133904ee4d189a710c6298c4cf411d933200e42a48037132a155c4cd8049134e422c01b80390a9226542ab899b0092269c0dd80bf1a56268c2a68997133215c479c85f10c22183c009811d0f760cbc1de82a105260a3409d8dab134104ee0a48703089e164208ec29f052e310c3f5859113421c142278702817f0cbc01c8549006e26542a689970aae266c02589a30092269c05f80bd0b960a2c4cf8eed10c626740f882e4817f00e42a48037132a155c4cd8049134e0cbc2a689970096168c4cc83d321161fac824899d05ca0b9c3bb81ef093612445cb80ca8097138c739842b080901260dd832f101a012457840398072012c08e813b134e1ef419782e503d6391c0328b75016a267401b86cd13461cf43ed80be8277012c01b8147133a26544c881170276061c62487eb1346158c6b587e30336418c4c94187933a26542d185b9133606ec2c08d2b1c51051e415899c8277005c01a89951176266479c8c49000d047601c832f05ce02d4025899d007200dc4ca832f05ca075c0fa8e1504e602fc3ef89a10172268c03687db1336269c10d8b24817f15c44cc8995017e2dbc286899b134e168c7e140bf932a26642b88bce809700e419782e505ce07bc0f880cb0eee24c44d187bd14a61afc4cf8b8f210a04ec7e84039806e00e401dceed06e6269c1a787b907fe26543f687ef0e0a168c2dc8f3918ca266c1d481bb09ba160459a8657088618241f0403986e6269c776834f007226843de899d0d7e1b3476789a30ed2137c39683b2807302fc4ce4037865e15ec06b8b9116ea0d3c7768b85134d00d601a892f007200dc0d98906806f00e401a892f028e061c08e804b006e00ec795814108ba244c13c85ef122e13bc2994187807200d40c3892e809700e401a892f0096061e11c8902809700d449781871226155447d85511236152401c811d01ae23fc189804b120d061e01c811d006a24bc0ef89031e56051e47d831d11fd00e601c88fe811b381432e403980721afc01a892f023a1b44369891f12562d740a381870e8e0234675891a811b023408e41df806a08e44974147823a244c0a389230db21c0208ec11d11fd070e20e8567089504760e186bf006a24bc368891f0da624ac0ef890f023a39bc47d422985622cca08ec1471246070c35f8035125e1b4448f86d31256072c48181df023a07e661081f794d23c020efc035125e0c7418c88fb1206072e49888d90eed070e4878035125e412c01a892f028e248c01c8313063a241c35088fa807308f401ac14712461b7c0e18913006a00dc01c90bd0afe2be426288ff1206021c48788fb1e8203042a7812a8073246c0a389230072240c19889110396243a01cc1c31226246c2fc803b007220fc48741cb8386244c2fc803b107d00e60e18913028e248c36f80390af2041c5b888fb197e241a0e1c14721de248a0dfc6df10ae2cea0a3c229037e244c0a381cb15aa19846f9891e828f24bc0a3890703be06ce18988fe828f07dc0df89130ade297420c88ff028e07dc0df891303f20c242fe8dca828f07dc0df8913007215240d981471236155c48784010cfe240c0008e8d12161afc3f08bb5124d051e0fb8549028e077a0d9c1c3123d051e18481bf122604140e58b67046a06cc30881470cba10c42a24235837e244c0e580130bfa3c7c147911483ef23ec0fb88fe83f31b2c3e141f7863a2b0a0e5c1cb125e08d41148039007607dc495822903f2240c01c803511fe092c11f81d703e2097412183f507fe019488083090475090e0fc8903047e07bc0f88815123608a40e5892f037e090c489425d83f2240c11f81ef03e2205448d8229039624bc0df89131dda0ffc121c3b7183a243a11fc1f91206090c11f424b8dc624aa11fc1f9120608a41728309047d090e776873919b5070e01c803b038508a60e58229125d08fe0e5823d8f7e24ba0fcc1cb125e07e411cc31911fd08d601c803b0d8e365a114c6cb11fd07e60e5892f03bf2b0c47f41cb8396247c01c803b16a21b1447f41cb839623fc0df8913007200ec0ef892b0dc22b8c0f480110d5e1f8449341df807200ec3a9883683970cc40df8cef122506fe0df891709de00dc01d86010a6d06fe01b803b037e24bc0e5891b0aa244420e5c1bf125e149c0e5890f0a9a370a0e5c1bf125e00e401d8bd7123e070e3618b50837f06fc34f8089038615d42e481cb12561f6c49988631496247a0e5c0890aea2a8a0e1c91b0bf21a7c0448037007614d42a988fb20760cd43ed892b121a24cc431891e837f00ec01c86bf03ee06fc372892e837f1afc01c803b03ee) (ReplayFast.packedGroup 6 0x55650b862118c631944fc8d7d07ca13a464a81550a15071e3108d51001628d450b8a8f145a1dfc0ad87850e0a318c4fc8d7d17ea18b40aaca09012218e2053c28906420a5c162834a80171dfc511815b184e101c5da869f0ea2285c0538a2d05a61c1c4688a8f1076129c7ed8459038e096c20681550a4e14fc2b0800a82ab1dfc34f80a705a61f744f38a2302b62ed43a88a2d151e071c50b88d108b21c1c253875711d628240e484ef050e17dc2d18d7d02aa3db44de40a78efe056c6138bb5014e269451187510efe056c50485b70cd23b8450b84ef10fa1d8483381c9086a27e45228d7d20fe32541b681291cbe0f4a21ac8eb0af6292c2d185930b2211441d489e70fba310c52141c9941223ac4c5892d01d230a2053c4070a4e002c2008561155214fc0d089a50c36081c25a89d3088a3094724400b942e23ac4fc8d7d025213a42c88ab308b2029c0e4839900162222206c5f1144623ac3ed87dd142e185c4f38527081a221416e90ed051510ce0bb80d5066e42e2218cd55134a40344e9442f8b3e011a216ccc313e510ae7388a2687d7162c01743e7852e0a221f0c99f10c6267200bc01708a906b600b8d72806b00d40d64007806a005c00340e9806a005c07443d3806a005c87c412d802e04b21e8c035002e2cc21e7c017006a121a0edc03503b50ece01a8d64818700d400b80c2826f005c01a813686bf005c1af43a9806a005c6ca43a7806a350a049c01701250e5e00b8eca870b00d435d4383802e380a1bfc035002e20a21a4c0351be10d1e01a80171d510c8600b80351b3d0c6e01a8bca801700d4005430d806a208a16ec03510390b6601a8820852f00d45374295806a005c52f4051802e0142146c017105d0a2e00b8a748513005c5d84287806a005c5d0426796fa0c44130c99f133a218c4d1425d8b4608f20aac017006a19843a987b7112e05542db82bb107629b2121c7471e8d04e64d28139145908f61dc87ea83bf1b74785418d8b02368a09cca3b205e28d2099c30309060bfa098ce9910f22caa08ece990ae6226a089cb6913cd040e4f38a35145a3b0c4e940ff93b219cc4eb40f19dde00e67178b5a806f03c401c803700763134785404b837615bc0258d2a81e300e401d803701e21efc77681bb0ade0cbc35f8ecf15fe09741fa897104c103c601d8039037600dc19784dd0f7e3b3c1ff856f0d7e3b3c57f8443082a097201dc0370f7e03fc776803700723cac078811d020624c407880390ade00dc795811d01fe3bb408183ff031a00ec36986cb1465040e1a78e1b022503fe19782e501fe018c01c8037065e1ee408181f501220ffc11c841507c624c4249823c820700e408e803703de073c09890530ade10742a18fd70206186a098c1ef007215bc01b853f083a414a07fc0ff007215bc2a18131007204740ef856f0206186c6a681331d4104c607f8243007103fe01c811d03be03c42b78037065e1ee420e84150832099c09c81b700ca150409880ff03d60bb209cc32f0271099e197861b0a7a06c40d1814307820ef40698295102d092e4b281f4823b1ee4125904f0239092e197824b1dda00e401b811d0ebe098446c905284c33bd4032413982720972125c24b0239097606580ff0285092e01c875f006e24c482942438ade14fa08ec0f100723cac08e80370fc6090c20e856f048625442a1906b01ca313a121c7bf047741843e0413995fe414a078c7db06e600e42b78f2b065e08ec405833305ce1ddc39e84df1002126c09c80f11e2e22e40d1896c827315bc0d88139026211142a084190c3508ee1218373007215bc19787b916ea0b9409c81310496021420c8cf70c0e353425a84c3088a1a4411d424b84860cbc5ba813106e60b940d880390ade00dc30d8545083a105412580ca848700e41b9856f006e0cbc3ee82e705ca090c12e808112da23340d183bc84bb15bc30d8e9f0a7e032c20e824b83de414a121c085072e3a6a11fc7b9047b03dc3df423b8d7a1ba211cc0cb05cd08d614688b08367403c5034039807200dc0a387b914ad051e2bd813b81ae2e441f58eec82271efc3f78ecc807300dc01c8815028e0522024c9970da6281a01cc0490366137401b90cb0bb6052402481b309ba432c24f8113006e0cbc09d80390fca24c462683b30ed2414a0efc037189904ee197813b009206cc26e81bb0b021974865849f006e0d841e0838f0026130c62687a4836716047768b91022606ec01b81491a560f4c3bb419b9ce22802089c19b114e044a0cdc32f0c161834009813b0227044c01b81498292061e4cb8c37140d052633987bf132a1b4c4fb413b8b0206ec271842b1a55047601b87bf13221afc368811c8093160402440bd89d216946ef403782922e4401b8313017a27244e185570275052601b8313017a27241a7837306de27540a485ef15a6271a0a4c03706260dcc4ea80bd069e29e43f7413b983a04f435f811d8da6272c0e589d0817b06ec2c0819b017a2e4465b8eec817b00dc18989c3023a20544e886d30b0201244ea8149017a061c4e340bd833600dc189811d102a160402489d5065e1ee405e814502b22bfc0d985a321ae137409d41b38fde1fac1a78fc505ce11bc0654187830e27420cdc0370626047440a89d10da6160402489d5028e270c0a48609138e061e2d78e7113962fbc19782e505ce))) (q (ReplayFast.packedGroup 6 0x1edc0aa80210112386c4fd807f09d203820aac56d007a30444df40e1807a1b9c01090e3056a2ca44ea403d804227ec02a8a2f148200f40aa81bf146e022407086c100fe386c4d3802f1f72092474b4155804227ec01e823100fe13a402a8a2f005e26fc0aa89d5056a35dc4098e1682ab15a401ec021007a1f8c0178a98824f1f8c0934087804227ec55a862f0b0a23f44c6403d80fe282c520802113f6015451789a711660cb44c6854f010e28dc2e3803d13aa0cac066c8e902a9021e010802f137e27ec196898d0182290436f8a0b004227ec2a7807f00aa378406680ef0afe021c4ea432d865a290402a8a2f10ae2d2451b432d804201fc5058a4113f6015451781fb065a204c5128f49108e28dc36f86b9080e2eca196c1fb066a008401789bf134e2ffc02a8a2f1e1228dc330820713aa3b4c33e801082c716c428681630b25085e53589d480432ebc010403d946e171c59c4021865a00f410b8e490042320c60686df0c7d0cb601e8f4f134e282c10b898d144a154c19689d501de109c6f0807e884f085c4c6832d13aa0c445be846c865b361c01eca41042e263402a8a2f11de28dc2e386610d820cb403f89a7007a282c5a48205040e08044ea8ee10b6e10440749091144900f602a89a7145e290451b86c10b8e00f42088b3913a900f602a8579042e39244d3832d145e290451b86c10cc2171c54e86371692101c4ea81fb155214fc5a0832b1da6042c7d0861b096a325c68b8d19007a3e5c06f432d865a1f8c54c432d8fbe01545178a41146e1b043cb87450af22c7c02b87e30a3a16640064077897e0c0c0d18076842f109c10b86df084e10442be8feb042e1afc6ce832d00aa28bc51b85c7098a3e8406b8abf122a325c5cc8154898b28dc2be8feb14820cb402a8a2f109e3b4a213c427020e01543738f60884f1b7c0834231a1d6022202ac0550ada10ba02ac4c910c201542649095084e08c433a8f6b144a27544df82b513f6282c47781e9098a3842264c047084f109c02a44c59c3611b63f189e88463015419586771222011a02aca0b0dca01545e9898d0656342c217890d144a3dac2a4808913f608c447e8b4c80ab21644ea8a0b0dca26340778d0b144a10bc2bc8054885f1b9468585ab085d08c62d182311c350c3e0e78218824b04941e0413b8e723c7207dc0651dda05fc173407980f22ebc2cf813b1e9501e66a980790fc6004407d909503d103ee6a987e3002200bc00180fa8277354c4078f6710c63da40f48449005d031e20f846c80771ee4063855102763524790803b1b9a24a209dc7b9148a0c3c2a4813b0802340c3a3443d8bce2382187c7b9148a318409dcd490f7200ec49480c70aa204ea0c3c1e31fd904ee6f58a1a80771ee4522892d02761ee401d892c818f1ee44968a450a92031c0c3803b1251061e4e2830f030e3b5a193c41b09b2112a0c3ce8d0dc6061a063c7b9148a24b42a4813b1252031c18f86e31d1904ee2a48e4d11e218ac06b8abf1f462454290818103d60ff403240c78f7229144968549018e04ec49440c7818e0c7e5008deb132d031e3dc892d0652281c4cb8a450a9218ac18f8928818727b403f8a170f7e2e2418989fd1de2271a03fc07f141a031c3bf807f141a030c6dc83268187030c21e43278efe030c21e877f005d09d63ad910481871f8406140c78b162852061c07f141a030c6a289b081871f7413a8a13143201fc5068999141e030c50a843b133209d450786c519fe2842061c275141e2e544cc407f8186285403f8baf13d9030e3bf80c7087a031c4d88275141e030c50c88e513321f8421d8a12818f09d450780c31432218c508807f089227b2061c07f13da1ee440387dd0022030c5e68b36818718840f4407f8186031c107862100fd031e06380c384ea283c27c86211432386c262832713fa18846a980c3138e2c5c81d897e864f286413a8a0f1dce2854431832689271b146fc4327837e2842061c0c3064e0cac7738a1904ea283c50a856d10c61f4c36f8a10864f030c063863b0c42124a063c20f0fba10f2061c9fd04ea283c46984c91422030c0498a18818728443dc80c70ea6266413a8a0f0d8a234c06189b1064e2fa40aa40c38ea6030a264c32b0dbe13e43e784c901ca14064088b47024f00bc09344c9975227f2262cc49142909d613a84c51022011a262c275102620442cf42758992285413a8d13098913263bf8ab9008d13165068ab91c5637cc4f6897f13fa354c58b44b782fe43da0b3c6d502cd12b63288653052112ae35487030d6236f2254cc4b0a45129e46e8fa6893338dc6418ac10dba1dbc8504493841e0c9c4038bde891f201c6c7448781be38d2241c07b202e3a1a237c07b0a3d11561d48592889f148c2018eec886b179439e83fd1ad110364708801170e0ac445643d3a11a3e421b6c0230a450c8606c900300c90aa65b28a691922004a153c57b0a490a1624e86931f21096e33487530d4a12a469241c98d8e072433487530fd62b6c52d86f508fa12a45da87bd0fda39143c387850c52097c11282a883931d4c3c38285176901f600a807c838f26142aa8a0280fb01f451d4155860607ec60940a78e2e1c54144400b942e2a3c51686210efe056c47587dd1aa2279c0058a35038e132426581550e0a29c437b81610cde19c40538fdb054e2692053c3a9014d) (q (ReplayFast.packedGroup 6 0x29c42009043170e148c3a0869901b205f43fa843281671b64746857b1c920fbc2bc8f290802410c34c8b5d074207bc1dd8bd90dfe205c06c8523004605ec0ba82e701661ad417d8f251df20f0a1f7cf2908021b645ae9085202612c43b143bb8db2100434c81ef20862d7475f89390a46348c809807a87431b64746857b0802410c34c8b5d0a2a374c1d08ebf127212a21d0c6d916ba1bfc35a438993ce26ac4bc8cd113b90e1e01d87c0832b33c436c8a8b032a39fc14f84010d322d747948e8d0dfe15ec3bd84af0e8e1e443ca83870a4605f41e34387830222b21a9c6d912ba100482186d90d322d7410985151d1a15ec724835301b201ec246806486a70db417341458db2107408580df07ea3fa41f1404f809e15e40a2808713aa010c3ee910a828b0d4c0278145139a1f9c5d783ba86a71db402743338fce021c10784b2809f270c01a89d5041e011c4e1804f12ee00d404389c90ab2275410789d1028a02244e389cd108e272a0a2c145138600d44ea88071c2e05144e1803513aa0ccc3cd89a8866727140a289c3006a021c027897713aa1f6c6008bf2828b05144e8804f1c9226447a789111b0a0cc440389a9096627544b489cb0fc21b3c21d89ce828b083c4ea8035175e270a027c857009e0ccc40883530f9215f456f890d02890d4e083804e8667363c027c335164e270c01a804e865b34ec3e0431b98da27e2186c095069909262b38248850706ec192836107160f0440a80fc8493107436e8bdb20be037c2a142318af618aa068c2b11541014e27185731012177432f80d10fb23d4428f81b900a6019423a843481ab29c406a8520835b1b8c200857309c6228a0ccc4510b5a1642093c32309c2136c2fe837a81d7156c58340e19fb21d340cc8fd9041e06b4118874d01d603841248127065e03ec5c8833284933f641078e791ac606b43a680eb1016179424b8a7718a21e92093c1e9024d08c61b988dd06ce2e7c2f08248835b0a0c3ae81ad04610a0e7ec8f51041e39e44058fdf0506237403288010e6e3dcc6f58e47136d0a0e7ec880b0e7a20041b98367173e3d0c7518d63037616041eb42319fbe3f641078e79101608c439e880106e60d9c5cf824980023d0a118cf511016237403288010e6e3dcc6f58e47137106b67ec874d033306ec2c0815989c634ac0aac3a11665052e0dd85dd0aee019c7a88ee90a3d043e1de879d078103ae7ec820f1cf21cdc470843d1ee6178c6b180eb0eba052c087898482973f6447085e31ac617641078e79087a1cdc7b980eb0eba27cc869817f18fe168c3ee8f43177e273443b8ad9173d043e7ec88e10bc6358c2ec820f1cf210f439b8f7301d61d748698c7f021e049e3ee8f42821f2efc4e6828303d103ae5188e6113e90386405815920aa175a062ca911e9902ee16c888c806b13e401a857f01762c6402340bb806a162c3f384f9006a00bc05d881312d200ae01585c281771f8c03f85af02a902860a580c5061a210a039cc670a1500d601a9037017500d6070810f09f20224075807900e61f9c2dc89410142049c2e18035099d049e27c8046821f1b7c05d84f901c20cac3e98549159a011c093850100fe03946f08199140d038627c802f017606fc0708dbf1acd038603987e709f2022403f80470b8637dc72d40bb849213e405d8089035a01cc07086e70efe01fc55b903b03d23cf42fa84e90b72058c555850d021e1fac5c18b77046109260d6807301760384373877f09f2022403f85f509d216e42178ab703d215240b18f2f155614343f58b83091208c61cb82178182001a105c217197906b603980bb1dce03820aac7e10479038627c808900fe17d43f385b9008e00bc0a285c3056a038408b802d07c20c2c2158863040e1fac46d87ef05e21c8438f835d070e0e240d6831b0c6103863f384e90b722b6472d40bba1de13e4039815501c200bc6b387e300fe01e436f85b9017616140169083156a2802070c1550dbe01cc2dc909503d200443f180e1080e082c10bc7e10771082e5d9868c82ab1b7c03984f90b72011c42c90951dce3cf40f480110fc62b3a070cd79047902ee27c80bb127901ce27c8073008e0382075c4f9005d038603987e701b6038403f8073144239c450d40e180e606fc03984f90fc6288450d871913fe01e409389c91846329c1a940739dce01cc27c8089152a1b9c81d8ab7205501ce4ff807320763cfa039c07300fe1b9c81d8ab7150e2dba039c7e3212a004403989b2810f0084402857f0fa20cd4010803d0afe30ea02acb95144d00f62bf8ffd0dca439c10780430fb200f402a87dd00220e0457789a91f16272a02ac20f21ce15fc7fe86e500861f6401e86bf2042083c873857f1ffa1b9440287d10612010c3ec803d00aa26844e78df51371015610790e70afe1f6c7fe86e5100a1f4418480430fb200f400a8c7f0d7e01fc02a88bb1322263c4ce8973056a1c1c3db8c1309ea13dc105820905ba03ac1f7829480ab083c873857f1ffa1b9402187d9007a015425d89ca80ab15fc0218055172a26a202ac20f21ce15fc7fe86e500861f6425d803d944e267c5198b6d136d008601e802100aa1b9c4fd903b1022263470b8a0b19fe3dac611821680ab00f42c5802113f601547a48a0b0112289484e8e1b007a1b9c0434055804202244fd807f09d201545178a370cc2) (ReplayFast.packedGroup 6 0x104601a87e10fc62c2202bc20b086600ac01080790fc21afc1d780150c3a322c1378331009e3eb4724890d077210443a28e5b0f0a014c02b8553195a34f2137c021006a10cc137857904e109be2bc8046822b07441374055804200d421985c30b3e26b2015c4330fc2082c224802b041e00841dc80551eba1afc3f58ae30fc6341a02ac0550fc21124015820f00420ee421981150d7e2b8c228846d997a11ba08ac7e1005610cc1078449004201541dc8c7f105901563f084490056083c01080350866082c63f804f14ee27cc4ca811513e100ae3ee84490866008401a827108921f8401080150866082c027846d15f236e4409802b0d7e11d41f0848500aa28c2242cc7f0c6d11d622487e11f5e00842198c7f105a28aa236c44908de10463f08021077210cc20844499dce11b401a844888db1db421987e10416013c4fa89f3132a12ec4fb44498042201c6f9443587ce1642219c7e1086a11b41dc8432886b10d40598449175e10d2224c7dd0fc643bc23a802108921f841058053047a32f484c8d271a0e26cc2778663118d041e2be8e85020d11d636f8af9086911be3f180528893112421a446d816610d621a90ef0fc6082c027877913d611b467f903b1aba339a236c43d135a26543f089f513ee2e5402389f0887b4254017409d90920272020c49f008110ee24f84910e05104665e80da84171f8c219843b0656243421d8baf087a10443f380530416036a228cc7f0772286c50e899b0d8a20b221ecd8708751046208843b8fc21f8c3ee843b004200d421e83eb135910f63f187dd004200d421d843d13ea26542c589f7172a011c242443d806a162c2e0443b804200d470d85c10cee08f221ac03508671f7401043f78022279a1f3c45908a20f9a1d0c30314ce38d21c4c28b1ca10db61928a73218a42fa1b3ce751c69030e2b08e6680ff0aec16c405380a601fc0618a0d142e0fdc6fd83a0863300ec52941c58996189a0d1c93101f620020bbc69d113105d62af8f0282bf3754237405380a605dc50a40cf86520782035c59b0f81014e0ba805302f628640af85a30186205403f8a1700d6033c3df417b8f261e5440a873d11c223742f181b90786196c14f81a30986004a0afcc3d00a5033e029817500fe285c0dc81b50e8e29a41c44053902a05d406789b100fe285c4cc81c50b460c6435f86cb06da28444f68a69036a0d9c029888b02be2274286405380fe285c0298a1913320c643658a110da2283c35f81c50b46138c40a8ac702f50d9e5d68778863301fc50b80cf136237344cc41c580fe285c06789b113320c643df84e3102a432c4bf8999019e26c403f8a1706da07144f64053819e26c44cc84e3102a10cc40090cb069e0d9c4bf805313b624044f6443380fe285c06789b113320c64271881502ea177459989ed06ea0ac43d786bf0f86156c2a6897f13fa06ec45383c3053e10120bec4e30dc61e920bac177142a05d44cc807f142e0fdc3658a111c6e05f44fe4175941e05d44cc43f781860fda215c815085623742f084e10e7a196c1d887aa88572054213842b11c21e7c662442b89c2205472b84a70f461712213c81502aa20045f188e0871b0e3462c43f780fe1efc50b417580fe285c0678deb1361033e061807f142e05d44e380cf0f7d0fbe4988eec819f05dc50a81270646205403f8a170d7e266436586d11422283c4988b7f019e0eee1c9837a82eb030c03f8a1705de1f043df8175074327b41b689988713283c3618a1086db01fc50b86cb0da228440598a0e86271c8c1454177818601fc0bb8a16804b01945998024835f320c5608af50c223a720cbc4131625064e19185fd077a42b40c98f4c818701fc50b8309032e06bc06189ed13320c74189897f138e035c2bb862b0282390c13c872b1dda3a6464b836b89ba432a17cc3f708dd06560dd857700ce3bb45c840c380fe285c1b5897f032e06bc1b682f9141e13e44cc819501850db603f8a170a9a156c4fe817912fd0dae18e899885f301fc50b813d133106be0cb807f142e28344cc831d0626271c17c8a0f0da206bc4cc807f142e283c368897f01ae05047f781cf18f20d4e01d87bc85f301fc50b8999063a25fc50681970612065460e823113d906564cc807f032a285a149c3cd020a0c1444f8f0d1a5a151a0d7cc1d13d9065e03f8a1713620c644cc417d80fe285c4cc88a512fe05f41848319136208c44f68b89032b1afc36981cb142905f603f8a170ce61efc4f686cb016628420bdc9fd0dc61ebc3d282930986004c0cb81a30fde0d3c03f8a1707820c243398c6113d905e6778803682d305a41af4177986e26620bac07f142e156c01b897e822305dc1a640cf94d23b62059c6d91d1a15ec2bc8f290e02100434c8b5d01661d1c067817503de07440e78111066e3b240bd87e3032a3e6430b8157069a05e40d2417b83d20e220bac0cf0db22d7405987471d1a15ec2bc85490e0210046e98b9d065a2a9a067c6d916ba02cc39487470e6e10048218353019e374c06c8b9d0a461f940ba817706d60be41ca8a691d0105de7c08254819f1b645ae80b30e8e10041098b8d1d023b2400985fd035e1e443ca88bd06da0f0a059c6d91d1a15ec724840120861a645ae83ef01661d043988a71170e148c067817d02ee05ec3aa87f51f0a0e441e1417b8db23a342bc8b5d0166))))) (q (q (q (ReplayFast.packedGroup 6 0x2600480a8886f1e6421b40fd865203f20b1c4e902c5135619c868a83f31b740fc439f873e1352278c329191d136640590ce879b3d5404440278ae6009a0ccc4e90331063619283cc8243063422140e9824203a2264d107008d0f464068e64805300a41e843b380520eca262cfbb011112ce7de8088819f17f406743278dba0c9a258c3231e99074e3b781d285ab008c16a44af8ae624d2155c06305550ab612482ac8953179408d41c7838e011a024c049010d05ae0b580ec891f1cd4837447f8c2211fa242c95f01b5120e72780888903402402a4479a0ca0fda23acfcb011111562e9805488a33c840e044499d9a022221ecd09008510ce52780568863294402a426d84da0712217cb4f037d10b62d080528823294c4dd433181b6011c0e286c906610fb6520910f01110fae17f832303d100360068e788637003418d43e9801a10c21f0c00d1a290f560068f52801700340054113801a044a00bc00d002d040e006810281ef003407b4139801a04e219dc00d08f1056e006815a866f003483c40ad801a02b219ac00d1f610cce00686388663003419d432b801a1202185c00d1ffd0bd6006900485a7003479d42a3801a0b4a137c00d1fa9099e0068cc0846f00347d2420f801a3dc2105c00d125907ee0068d5083b700346c041c5801a26920e0c00d144506fe00688ea831f00342c34189801a28ea092c00d066d03b600689d281b7003451f40a5801a205a044c00d1485021e0068a0880f300345224057801a27e202ac00d1379013e006898a808f003451a4043801a28b201ec00d0dd100d60068a48805f16442ca818f199100b6006905a805700343df833a804313742234015824a0f12008c8ad100100360068015002200843728d0b008e2ff40f44021801a00b4017801500223394010802f002a00443738087005500be81b802e804310f41958ee3004200d400a8057002100b6006802d002a013c01e8043004200d44f8805519fe0fac74a4055801a00d446589eb002a00441c082bd00f227bc00188251d6e2ddc4d6828d0512215c84a887f1e7a25ec0c489f70a6a2f84720871907aa1ec40ed83ed03821a22021c0150022439c3cd81e8807b013c016803d00564104044877900a900f601680890ef20054008820f004200d42168bbe805b0054008856d005a30442c581e8805b00b4877856d002a004401583e9008600f40f4402d8ada0cac61d90ef046e00ae010803504e100360068baf0af200b40df80a51b720cc40218f2b0b3e036c57b8e490d7e03b410581c510da2c0c01581fb02162fdc7728f650fbe099a0e2cf2b1c9215e459b85fd073e39dc20c84b51f9a2aa468c8d171fe900ae2bc80430042218c46d875307c20cc457b86bf10da2c0c0fd810b17ee3b942f88f630fbe014c43e81c50055099e30d8085096a0c3c68c8f9084172ebc0df8a330af2029402180211b72167c513871906622bdc35f882d144e28cc010820b01b503b6052833115ee1afc5d781bf0af2010c6dc859f0042036c0768a33144e1c64416820ba10631fc083c7df00a503b600a8011009e0e0415e8baf037e15e405280431b72167c7958e5b004203b453d83e081db0054008804f07020af45d781bf014a15e40218db90b3e3cac72d8a7b134502965d781bf0af2029421785c3002a25a2052c0150022021e3f3808703d100b600a802d0af22ebc052842f099d02963ec8c3b11f100ae2d480150022169c412828d15a60e142c983411b4e0ea2006c00d002a00ac016cf4f014900ae5d7857900560cac00a833118360cd45b98010805724243e88adf1026036a006c5270c4203b41958baf0af224244888c3b0fa6008435f800d00a600ac016810707c100ae2938621001a014c2bc8c3b0656242400a801112222d040f48021175e303c01585530266073c5d3839f11d20c02006c5790656242400a801112222d040f487d31d5600340158d1f1a3604cc0e7839f174d041e01081070ea6420c5134107997a1c64390871f11b6289c2db887d0bf2005400884ef0b521152076c0ed1b1e204424780210c42005442b88591f3e2e44755834f15a6014a076c04f002a00447248baf0af203b43ed87d90666010c56f83090702014c027801500220af43108527180e2fe453e909312e62e544c140ed975e013c31080ed0eda008400a801104ce396a076c015014b0044615891080af000c4d64055802a00445df804e805724542418e34802b0154105804f0fba008401a82b5086600ac3f08057175e00ac052843304161f8400a80ed0f1a041c50e8e89191503b605287dd00421f84219841104160ebc01689a314661b140768a2a820f02943ee802100aa3354208826f0b4616f42d480530b3e1f7401087e10866029402a81190822082c02782b518fe1d141f087b7020e0c2c27984f11cb62b14077828d05ea07fc16c426f814a1f7401087e10822167c11e40a58fc610cc043805504de2be435f87e10546267c0528c7f077243cc51342a380a609bc57c86bf00561f84105804f054613bc5428a04854710cc02a820b009e0ad43f08f83014b0294137c087006a10cc02a820b009e0ad401587e100af1f8c3bc82a280ab0154043803508661f84105804f1a8a26e44db89ad15f21afc63e898e80ab01541078021006a41145d789ac80ab1f7402a802108220cc413780570fa5) (q (ReplayFast.packedGroup 6 0xd2a192c003011107ee40a82b10f463a6464681b90cbd079e00387050ae6079c18585dd0a3a0ff425341e7800e06b42b88c470111073649888d91e5906361928aff031904be03c850a800f04bc0218705039a001c02a81fb03de079a0fdc189072e015c1a483f70b8e07042e4857101b601f404481fb052613a414981bf050e002a2e4c12f072e015c0e6800700aa171c38280430b921b5434a83e50b961b545b2841d05032cbc140810b0961172e5e480868b8f07042dc85a5052602221a4c39700ae07041a485c70b7200ca2e3c12f0086073438285c70daa1a541f283970b92142c02b45c98666024403c400780020fdc00385c78ae200ca003c1cd025e001c1cb800107ee015c1a485c700ae07042e4804300ae070456c8091009d171e02b81c10b8e172638285a30b72160c04445c7838206fc04383d51c2117160c485c18636011a0e6c1cd07ee0624023839700ae001c559834989d211ba117c2e10d2d07360e28189008e19a41cb8057000e07040df8c6d0b8203b41c08207052602242dc8ab30fde31f41788359045e029c0e683488b830624003839700ae17040238c6d0525170609780430e0a02240f4857106461b8c34a83ff07ea1686776910107a5074644c86d51dfa07447cc806502ae0d321cbc5a1072e02222d6c20720150fee1fd86948b431f7409785ad0b42011a2d6c2930b5a04bc003818900862acc27786fd010d16b61fb812f00860bac0f445a18166010a1cbc571025e0e5c021444f8166011a1dbc561080203e481f8d0305d60edc031855286d30adc2bf43438e1a1c2c14440338fba0222003c12f00860d0c2278057000e0fdc08982b700aa00cc044857100ba16840e0405d865201e444f8c790dc6072c57f805c8067044c1fb82b700aa0ca402b81c106e621dc045836d016a07bc11c83f90152021c03c80330525001e3ee800701da0ad402a812f00860d0c1978369011224c42b84007800e11ba2d0c0890b720ca43da87b3150614343f782cf00a9001e3ee844f00ae0d0c6df8079022e06240df80890e12001a227c343025e010c38285a10b5a0fdc08982b70652015455f80d7089d168609780430e0a17041fb82b700aa0bac2d045c1825e010c38285ad8fba16860448c610ae10e5e3828c6086870d0c089846f03120d0c0768113056a1f7404481c10b521c5415e81bf0b421fbc0b283968b2b1afc36a85948b570f9469845a18b3607022cfc08707aa308a26fc4df15790fbe2a48a4b06650d0e1a180890ae204bc02185a100aa0fbc2cf45a18312022438b87b5038206fc15b82b905760fdc23785a90bea10d429780888b3f04bc021832305ca07bc7218343011215c40c481bf0b3e0fdc16282c3096e058486180a707920a5a2cfcafd096f24c41e943438f6a04bc02181c103121c143ee83f7056e01541b981fb05260044400880b01b601f400586f10685004604581f103de21dc19183730fee0bac25b80fb002238bc24d8b5b0d2a0e8418186d51df1166e3da8d9a825f19d4185812f0afd165663e80468b1715246eb80788b0f1b140e24583901621ea2bcc75f066515162fa82928a6714cc27980128a43202c1b9808b10ee0a4c400817f0a8a018c0fa872b18f23bba12bc6631525091e3508df7009d08260f181c4839b091c10481cc825f19d418581890cc61c4c097871104ae11ae549829288730c5c02742578312198c3da81c1037e07ec14985a508b104be33a857506160624382805710161f741fb812f087220045c382b104ae044c15b805517220c8c00842578cea15d4185812f00ae0a4c0c4866304ae1eda21cc7dd07ee0a4c1b9805500ae06f412bc4ef0af106f615b8d7e825f19d4185857500ae1f741fb82930312198c382846b025e0dcc46e8055056e1edc2778582825f011c3ee880b0cea062440085e7170e0ac40de8083010241dc5bc8edd025e1afc21c843f0a42071463e80ed09e212c46258256837b202c4008b870562179c02387dd07ee0a4c331858719d21afc2c58595037a206402a82b71cee16663db84ef010d16565c88ddb00aa163e6cc80868b1703b42c4cc7d0389161e4058801170e0ac42f380470fba0a4c3318587010e13bc01685fd1e61161e15881c50d8a31f40768ddb0bfa379a235c675061615d402b829310161c142358801170e0ac47f38e050a9d11ae33a830b00ae0a4c23584a911b916162bd8b228b0712a4043457f8fba0fda2bcc499010d0d0e1a1859688b315e422c85908afb102440f45798f6e04a416183a88aeb062406d8707008515c60c4870901b515b661b898e85831ed43d986fb068616520d6c1ad18e24132017c2bf15660b041f3802e8ad719c43378bbd17920664094809f076515a602b80870382169464a45639566011a2acc10514ba01dc6eb429b98f20a6c44f40a9803a02a2004c6c5001100be3da802e81fb0e2c07e41cb8db2072a0e4c709039115562c4861e8aa716242f545518b121f922a7c5890c35152e2c485ec8a8b16242f4453d8b12442200dc589003511c62c4847088d7162430b405388d6014a29bc5d100a514d62ea805288cb119402945338c2a014a28bc60d00a5145630580528a27182402945038b9e014a280c5cd00a513de2e5805289eb172402944f38c26014a230c46100a511a6234805285271f6c02940a9864a0a4a005c7db0015) (ReplayFast.packedGroup 6 0x5741df83090646071402a80c10dc6010c0f1836905b505760da8a69008e19a40dd84f907160e441d183f702ba015443b808b07a63bbc1878a91060505ce003816116660ac428084e9005e168c0688095102a0f0c40c83c70bfa015419484db009e197406085490a19045640a87af19d2193c08a41618b4603440038815005e1c14185816102e61b544e085fd036a0f041948323009e01541248bf3010d060627b850300c9058618584f9012a001c40a870509c61b8c0be88a70f5e0abc0b0808704ce1df427185a3098204841f28bc882c31b8c40a84e30f5e0abc4538e4902fa159c39340d1812a001c40a870501a2058486c830b09c61b8c2b387af076219720b0c02f01a2001c1248161000e2054017870503020e441cd8edc8303058401780d1000e205438281810f4a1e9c26d82af07560616007801283031c140038161102a41dc41c80d1012a00bc003870500263a9400c818082c31b8c0b0418187ee013c0e2834f102a136c5f1865b073a0eb41d883011f522ab425e842d120201541b9855082c3034404a8007102a0c2c46e84e109fd034604a8007102a1c1406884db0302058432d830b073a0ec446e8b5908563fcc25e84a083031c1400380d10302061437190d90615061626d881519d21e9415884c100ca126c09041838cfa01520b9c00709b62054382876f02aa1e9436a830a81a303440a8c057000e05cc2ee815082e7015c00380951f35054600381ad0615034604a802f000e1c14068805506e6049c776830b02a2058640a865b0762316a0a8c815093631543718b570f4a0abc3be40d1810e025400380d107ee229c02780190b462fca068c2c7069e00bc2fe8095000e205419c82b702a2034402781bb0652445479982b100260df40808173034905461a7881511ba13842f0865b0376013c068c62303890256003802f0e0a0254068830a822b17f41e140d1902a04542028391055e0344253880109c202c417f8567075a34aa08ac115009e1f741fb8293008620540a885fd0aaa07140da81a1161e0c0402a8309056e078c16b8bed069e2f4402b4151809e1f741fb881509b6130c0aa81c51f86200402a834f03c60c5c3244115852617c440a81bb065230841e88f33094e101400983d7010e13642a4830101ca355a068c63d0ffa0f0a057c81509c61b8c49887af0452129a04ac6e3005e1c14003881501a2025405788390025034626d84c30f4902be40a907702f9025640a89c103b206d40d08ae9193e08b434b401988de1c142c1802f0616001c00c8edb09c2205404a80af0162101427f40b1855e0a743d540af9db613841c588151da60c1c1d683d70a72196a04acedb102a025415786e316ad025676d84e1102a02bc32d81b507620252057cedb0716205405783ab168e346c0d086d5138102be2708b570f563f9c36a877c8033001c01787050b060c2c1c5881500320f0c0dc81b5016214f41a68251015d02c61c58815078606d40dc80951c3e02144ac8299060e0d3404ec01b0161025640a80130dc633a200cc007005e1c142c1830b013a0e2c15882af01a200640f982550d2e22641a687a304322f8c18384050129006606881b9055e02741c581510026055c1a68183022a006434b869b0a3207ea0a8c81509b62f8c261817c81a30ac4057c93100c902761c5881506460d8457e8ac907820efc17381f103de06d41578255069a11bc00d80ae805f0274017846e814f205428b81b512a900ce26d85150cb500be04e803303ce015c274809d067203b40038189037e1c141dc85710e2e16bc0e280d1014e21342ca8151036a27040174151831203b40f3809d0672015c27483b90ae21c5c2d781c501a206fc053884d0b2a001c382816113820614117804f053e021c30085930b2205443768caa853f11fc4e0422f902a138c3d782b11382045c498838f1db601941e08157024a08bc639811082c30624076833909d216bc0df802f805e011a068c571000e0ee4382816101a20a7c03282bf0dc6138440a87af0f4a0abc83b8013098613048518120857f138440a81b50376392437183ff02fa1ebc01082af0982004a14fc815056209a62718c5a81a305842b88007102a0ee404e87050daa27040da826901a20192134c57112620ee204fcc0b00a902760c4809d01121c5438b811307ee079c02b80ed037e0e041a4809d01120c2c1cb811307ee079c076818904d20a7c3db866f0ce21bbc36a838100ae06fc382834b068a05943f48695014e0f9414b809f0a210a7e13481890226158a134c09d0616001c1cb811303ce015c07681890e0a139c04382bf03be011c14f86e304d10a7e38286950d7e1622134c0470a260fdc34b829f037609a214fc8152146019415890110f4e0a7c76e42bf800e079c02b84e7010e144c1cb850309c62f8a134c04f023f29340e2409d800e0e5c08983f703ce015c0768189037e1c1414984e90702047c02781bb04d20d2423b848b0912129c1e88309013a1bbc3db409d870213a40df834b029e053470582bf0a22142c17982dd033214a404e411f87ee03b41c082930226079c02b8189037e047c1a4826984d23ac208fc3f701da0e040f38057052613a4089848b0912071418885110a16047c179439787ee03b42b8808903ce015c149818901b6044c0df83810e161c341a4c4e91c161edc33886ef0752))) (q (ReplayFast.packedGroup 6 0xfa40c3826f0eb240ca0c3c3e1145628e44d1818713750d1e2ee8f27091103ce1f080d301e6099c01b8de481e70f846f287bf06e62e4469d40d388fe1f641a382930fba12dc069802501e6294c87240f393ee28e451989e5079626ea055c0f301550d1e1a3839b08fd0d1e23f82930fba1f6425b84c309ca034c0128501068e1ef43ac86d313250d1e4738a07147227944d18199856e180433e8e09085237fc0cc867106fe0a2c1d484570de60d1c1a54501937613fe6ad898e804b20341b9808b064607c414881b90049034e23f87bd0f821afc18483e921822dd401280d31a7513964fb90db0f79136627484978a26298a23fc49708fe1f0426c84e1831626d226cc7c108fe305c0c589ba898713a466c447f896e20341b9847f10ee022c1918291037206ec7778e2f1c9238545488fc30962192c3278b810836111223fc03708fd12f684d8e14896f311c219440f8abe103c2ee8fc301160364020907a892f00d43de448b8bba3f0c045827b023912262ee81ae88ff0f847bb400180020fda23dc7691d0111ae4ca8ac313e510be21788ce88d327dc232c3e11839116601d843387c21ef2218c3e90f8110ae64989f285a30aec01482d10d0d0336361875d206a0c24066442989d216c47ee43e788ca12821edc66900590f5e3ee811308d506f627481bc878b39f44da43ad83120e8e25d81c4873b1efc3e084330ab6121452d89848737159c36c841d1ff10e5e52d910286fb2d2c519436b89ba0ffc1b543798a2614fa091c37902461dd4202412386f2048c8524379883a3b042028a6286d711a4250436987c22e221a4c51700250d0e3ee834281ab10042bd80d480ff0ae403f43458a3a17941ed434383d20fda183cac119061074350810b17ba153c06f8e491e310bfe4ef82fb9bc6264a17cc3e70de90b0606d8189172a0712153ca5913750a661f4827f87c21efa0fdc0b308021cc411f41ed9d9e1f120f3c56101f200f41ed413183f62f4439f873d0261076617c807b0a3214ec58841b781ae0ff41534067837615dc0334183a00231bc88a4161842604ca08ac6eb022a0cec0b087dd07ee06dc0238b3304b2177402b85010b4609240df8183010d04560b081b7008e2ccc39f81fd0daa09cc13c811482c306dc0238b330e7e20240ec81fd0daa31540f6816108522cba0ecc7dd022614042ee805709d21bac0ec41b78d3e027a0b1ca9300ad027e02386eb000e058c0db88e102f606e40ac80050ace015c04384e715661bac003809f036e23840dc800500ae05ec0ac8567010e139c39b873d1ea219a43ee83f7005a0adc02a832303ce3e420dbc1c51f8602bc02a8b8b0085058e023809f1c92138c40486eb000e19a42d185010bba2ccc86c815504b20ac439f90770f5e02bc35f804302c6192c0db877d053239ac13f41b780861bac00384c1036e11120b1c05709d2138c3758007037e0f0c78b801320fa15242b3808705f618041fb87b7058a0b0c0b183e70581027e33490010296015c0dd850107a213a4194832f013e03b2070c0e1101a17841b540e1838215140e080470dd6038417f8057000e06fc722829309d21694143857e86032e2c0e242ff8bca1612026cddb1b96013461242fb810e013c1c58aa501d90bce1b0834d0a7a11ba14ec6d9083a2cba039c6d9083a1ae40e78db7053a181c0a28547190a14cc39b84e90b4a01ca16ed09f0a7d0b5e27b81811dda0ac43978071078d0afe003833b0d090aa619d8c0a853f1fac04441b787ca348205dc0bb08f5043e3a381b706ca043a147c00307ed09461b183651e0508c61bb8b1c81f3158407c867f083a320c7248445092e12d4272422f81660c2418e82311309081627a86a6805f00bc0c582050ae63134746422794a628c2102c20b025b062c3e0402f816610040df8189000e011c06d804f010e07143a783170d9208bc0178c470416070412d8bb51fb6080410282270b6e03a4096402f805e148a117c1c50166011c0038189016a08bc623802f0d4d08be06d86c90e9e021c027820b04b62ed47ed8201040a04ae113812b0b6e03a2114c4310f8500be2d1818901b6310c0444007800e00642ba8571011200bc6238056834317f414f41838c020682017c0190aea15c404480070e0a00bc36c8c6507fe15fc19c8705046e430459984a6805f00642b880890afe06240238019005e021c2b880890cd2139c06d870d037e0a4c30081c50d9206845598adb0b620b141618409052e0d0a017c007005e10643078ce0805f00640c1802e830b3d5c0c24183880e062420e804715b608a406d402f803215d4863802f003215d42b88007045e02240c480470cd20a4c3ee84e907ee0944734818284a3159c29f84050a86203417d828f04a219141e2429f81b6071436482371d222ed2128cebd05fe121c14783f911ba0efa117c5fd005d08a636481c484331b540fb41fb86f204720f3c72b026607d20ecc33b0f6d0686274819908b1034627481bf01a105ce5f9804e82c31b546d6889882bb018c02f854a82a311bc1fb40d18fba11641fb40958daa0aa200cc151012a001c40a815d12aa03443828007102a0574400830b005e06ec00c83f70372058425b805482c306ec0278815100202241aa8901038905760688095000e205401781890e0a05842808b330bc2178c158811502e606ec327804f084e) (q (ReplayFast.packedGroup 6 0x272c6ac89c280e712ec227401180220d0a02ecb9501b5004600a8011165a02e200fc99b1392287c2dd8a1c8023002c3ee80111c62007c75189de803f1f741f48ea305f5004600f803b0016005400887d91336272450f85bb09322872008c29300160fa4008801f0aae27c46f18994803f002c21840118016286c4e489b313de0ad412b8d748017002c405801f05260dcc43b8323016a01dc03980570382169427480d10e6e2004008805d0a1903463ec8019038a022c0eb80eb008617f417b80470d8a2a6a039c00b003e0c8c0458373101601cc39b81f1034501ce005801f064601dc03980d1011d03ae191808b06e6202c73483bf05621caa068c3230dba07e417b909b0189023e01d8bf080e7002c00f832300ee022c1b9880b00e61cdc40080110532308404a407786e6202c5c88d41081901ce005801f011601cc14c8ecf01a501ce191808b0a4210dc25e401f8016007c59680770382002c00f829300ae1694039808709de1cdc2d5812e80e7002c00f8b2d00ee002c00f829300aa1f741fb82b70fb2062403985c080ef1f74718800b003e2cb4005801f00ee023c3ee818b1d4603fa047c7d90e6e1f7414989ff0a1e287c2778ab3143a352c62a83e503f234ca03bc7dd1c6201dc005801f165a023a05ec66910fa0be2047c7dd00e63a8c4c98479011e278203bc7d90016007c50f8b2d0fba143c14989ef09d23704039c80b012a07f41c9810b193e07cc1168c2100be34dc719401f8fba38c400f8ced03163a8c17f403d8a920ccc2c58a5d020a0ca403b8ea4803f1f6402a80430676002c0e08293003e1f6400c81c5007a12641238056807b2e2c023401f8afe163c149400b802a036c0e080bd003e0dcc04583230fb201f40038189052617d4075803d0fba002c0ad83f7048a3f6c3c282a10996064c04190ad078e1fd43fb83b707de015c039820f0b4a19a406840eb802a007c3ec8189052602f404581ef10ee02d419180eb1a8201ec05983d30fba065c0d0804681d7021c27781c100ae01e45e740bd802a010c1f080bd0116075c3ec82be81cb03a46f040bd802a010c0e280db00aa1f645ca81888153308c027409f8cfa0fda02dc09f031100be1c683c2803f00543ee8236802b005400f802f00b6039443b808b06da07bc3a080cb07f21a5405480bc81cb00bc01b805a81731f740f489ab132611e46c6405b802a02e4510805b13ee155c0d340b980b600540f487dd08f2061202dc02f002a016c4dd818b1e8a02e406acdbf070d02e600f818b03f600bc05980d5080203dc1d7405b802a00bc05c81e900b6062c13689ab1ab636fc01d40bd8076206a05cc3e900b700bc00f80b301aa100411f402f852600bc00f80b900b6022c0f78877016a0c8c00a8035144202f44fb8d4107a602cc71a84a901ca3784503402f852602e4017805b10ee02d400a833301d61ef43698bd5132903ae4c089ef01d6266a02dc015005e0ccc02d41859ab6264a02dc0f30f8100be05c801f002a00bc1b9887701160c8c1d28d4103de0a4c3fa83d300f602cc71a83b7032e3a1c02d819282a717f40c2402f8fb2007c00a8e4901e610040178561189a0d1205cc0151a76013469d801f002a02e41d282eb07de1fd462e87c4817334ec00f80150fb202e4017c03b016600bc11440b99c92007c00a84010ac21e841a2401f802a054c00f8a210172079c1b9845d08d1079e00f8a2b16d626ea05cc01f002a08ca00fc153002a09bc1b9801f08ba02e450d846513e102e61378153003e022c00a86cd06a600f63508298803f00541f08e550fb2054c137808b03ae00540f380b9002a054c137808b03ae1f641f08e490fba079c63f803d044e0a6c00f81cf07d5089e2fe86870f7a0f942a4813e803f054c0f3803d1c9209bc191808b06e600540fa84871c6a09cc0858193010a107c2198549003e3f920f3c01507c20d4c0a9826f07c200540f382131cd217f47eb8c8301a5079e0a98e4904de022c43b8373002a07d4031827303261094219854906663edc1f981e6817300ec05c8226853702e44f1429985360c3c63c41e18bfa0782137c153002a09bc14c8e191b7e116214cc01503d21b341378153002a0a644d5818b14b10d2e6f5899a853336fc1a9426f802a09bc21e89830f9626d2137c0f314b1054e0a980370531054e00a8153046728ac4d180350279054e69d83e1002a054c21e87c482a734ec52c40d386661ef2026c3330f8100d64c4855d144100560698549002a1f746238035004a01341cd8153065215647524153890a03cc52d90e4806b00546238293101a1f743ec8035037608cc1a58c1b073636943ac8e9509d2054a119c03707d2052201ac0d3002a311c1338d3b07360e7200ac035101a0054026826f03760ca40828b670bfa44541198f1e84df034c01a8015009a0dfc2f1826f10ee0c8c0568e2f1dde121a1bfc0d3002a00d4137880d10ee022c1918af11f8638540dc8eee84df1f740798e9504de156c87d404d81a6203413381bb06522bc43ee8e950a9a22aa00ac03501a6152440685dd05260dfc0dd8329009a33d432f84b50bfa1554040801486ff0f8424587bf01e730b4136403581e600d46f280f3006a20340c38f6e86970cbc57840f38fb20f8406980f31bca0d1e40680ad030f0cbc0dd8af081e703cc06985490bba1f7428e83e5068e) (ReplayFast.packedGroup 6 0x30fc0e2401f86ca00ba00ac01107d201aa008c00b04ce2054008808900aa015c0278087018200543b482f71a5e1b7427185fd082e180c64887a5042641d4570803f021206d40d284230a2d00560058057010e013c06080430112205413381c5062e1b7427180150f5a1e9415888ed003e0fdc211846e802b20541338a69072606d400a851712aa038c0c0401581822dba008c0f300d5002e005880d00ba016c0c380110016203402e83a500b600543ec81890fba0094089829300ae13a40768ab3008e0d1c0278bc1010101760058011188e002c00882930fba1f6402d801500aa06241fb8057056e13a402e85a31666096403b83e901da2acc023807501160244043408b80ae13a415b81bf0c02058c33880ab1ba210d203ac01500e902061cd808680ef002c00887f921b20a4c00a880d0fba0fdc15b87d900ea06ec19482910d2e1b642e240758016168c00882930fba0fdc15b87d9009e01d4043839b0b8901d65f9805680bb0044149805b002a015c27480550fba0fdc15b87d903122acc02380750122004402e8a7100161fec3a180770525017600580150fb2062440687dd07ee0adc149805709d22acc02e804680eb016c00a805501020044005812500ea29c40dc80ae8103002c00a87d9031202040dd8329015e129c04580e0815f002c40687fb017d022e005880d00bb01744004081852600543ee83f7056e1f642e2801500ae013c06081c5062e002c008829309d21f741fb82b70db20e6c1338da880eb015c02781c5001620343ee83f710020d3c480405d86ea004436c823080b7002c0088737015d0046005801106e61f641498075038a062419d805b01b601745c887dd010203b408984bb008e12242cc408186e617747e18b91081e022c191827b0199017603a87d905260cec3ee805709d200b4008807500b61f641f0833b000e010c617808a80b7002c00882930fb201d48668131009e017402b805b01da13a40568bc103be021a03ac00b00220a4c00a90cd026201d44f889830102272c02ec05d017102062ad899d063a13a45e08a0101021f0a05ccfc302f63d44866808b064602e4066ce150e5604ca03ac00b00221f6400a87dd219a0a4c03a80eb1a76033407b40eb80ba02e40bd8fc2819b002c00880150fb24334066805d0c3202b407589f50ab6261a075c0eb0ab625dc2dd898481d7270c2dd89f2819b002c00880151f8623840dc86190a9234aa05cc37301d6049c1c88405084d01d6008800b002a433414987d906e6099c05c8075061234ec18e82e500ba261c4be8fc3019a385421b909b130902e600580110526130c00a90cd04ce1f643ee89a11326265c3318bbf132203ac06685fd05ee267a03ac00b0022005486682670c3101762f190cd01d621dc19181270bfa3bbc717902502aa1dbc71a401180221f6403a81c500aa010c0ed833b00ba002c2ee87dd07ee07140f187d9000e052c0278317056e0b6c1a8868881031afc7858ece80eb004400a800b0bba01d42ee8f51101a20041bb802680eb01d447040118fb2004203bc80d2196160426b8aed0aaa02041598e048023004400a804300aa005416040118fb2004200bc0710785004600880430312015c02a81c50016045403b8317002d01de0c481c5001604542bf801f83c60adc5f68017a002013a008c2930022005c4ce89a1131e265433190e0802f004400b89b5145227c400f87dd13bd007e00583810b76289c00f858100ed007e0058e49130633cc35f84e304d6070c50040178fba002c008801705de0fa460d801f13ea13a430c854900ee3e0a00fc2ef1836005c12b85bb003e27ca03bc1bb101a400427186dd02b22ccc0bd8e7a803f35fc3af84c2802f007c3ee8016803f27d44dc8315130d005e1778c1b1c92002c33182570b76364c4f989eb09c61b740e14011801600440dd8017003e264200bc00b002206ec00b801f1395005e3ee800b002206ec00b801f139d005e0058011037601dc184801680ef002c0dd861900ee007c4e1407784ae153460d8eeb00e70ca4025401f8652005e1e89000802300444ce89a1132a198c27487b70fba407a008c0f3002228a44fa89870da22fea008c7dd002225ec4ba8983037a25e2008c00b0fba03cc00888db136a27c44ef84e90ab607b41568199140100460798e4900161b4430c854904ce156c1568ff113e6198c34383e5108a42a2005c7d90022005c005801f074a202c00a80db01da07140398188803f0a4c00f81890676010c00381c1038a002c076801700220dcc03b80db07c23f6c5c88685009e08748498331010e32a41f280f880ef005c00580ed038a1f740898d93010e02e463e807681731b1403bc499008d007e00b801106e6002c00a87dd00ee2e44184801f0172337c4b940b98f82378c21e401f9436272450f89dd003e198c15e8d93093227fa00bc7d9052602e402b84e9038216943ee83f70312071400580ed037e17d409780db02762efc0a7814d0cde19c42c8828708ae080c00b412f8172002c3ee81130b8a04bc008873703fa31540f783e5053a15a209dc5a518ed04be3ec80b9067602e402b800b07ad02e605c800b0022034400a880b06e61cdc40087bd0d7e236409d87f101f502e6005801101a21f743ec82930172267407bc9a1132226544c986631d8d02e646080b881a300dc19940b99392)))) (q (q (ReplayFast.packedGroup 6 0x1f020dec167120a357a0d4c09703d206a41fb8057038202243f0809e835306a450e8ac3133506a604b8dfb08d503d65618994813f00645924097812e01740f483f7038202246e7801908d9025e1c3805d0dc61c02040c9e11586264a03fc5350a6e019202ec05d03520044033c815005d017602e80810009005e1c581bb00ce0ca407a400580ba06a43108055008602240df801109f2070c3f0805d0112010c02a8097000a06f406d40058352004440a802f00ba010c02a80470602017402180470cc2021c0d480550112004438287250e46075c277809f0f6e02240df82b501da0e2c00b800500fe14bc1464017902a3a641588363002d00161e488150ae6353c2718005200e400469481b90ed6392425783dc813f13bc330809f00a9075e02e81d381120154237828e812f01740d4862100aa010c04481bf002213e404b81c3879e062204bc05d0086025c3f080db00aa02240dec59d07ed025e00881a900ba015404b807107ed06a602e815d838205741fb8089034f11b43f0800682bb025c02a406f80de06a41c486308017002c0ae41a580160a7a0d1c00b0aa106860058552833f002c2a5419980160fb20cbc00b0435061e0058bfe830b002c24141838016133a0b8c00b02e105ee005830a82c7002c2e1415b801624e20acc00b04e105560058474829b002c262414b801612ca09ec00b05a504ee00582a28273002c3a54137801623ba099c00b1479029600580a48263002c4ea408980160222097c00b137d04b6005898c824b002c4fd411580162902084c00b146d03e60058a2481ef002c50540eb801628ba071c00b0e89038600589a681bf002c4f440cd80160154147808881831c9418940bf902a13d42898d4e80e720543b587a50f4e136c0124071902a01cc74c85db0e5e0ac405f807115421daa05fc4e3033e01ca046c8a72002060c74c85fd0e5e0ac47f3405d8116414a017c5730dba138c017805d1d3209f413b87ad14d206d4046408b81160cac3df40b989320e1a045c011011602e451580bf0932291a05fc4f5005d02e613f80b9017e1f043df86d113361d7c2ae8972817f0e1c05cc011011613d4017827e8117004405c808b001628ac51780bf197a286a05fc00b018228ba045c00b145628bc0088705011502e600880b9017e1efc1f086d1018232f44cd40c1983e00ba05fc00b079902e600887bf00161c1422483e101170ee46b5838700bb205436e802f09c639ec74c401f8372007a00ac815002900be36e85732002401c7248a69064e3294012c2af0025005627185fa80230054021801101b6015c02a800b01121c64725800b011216740a84015805e0054008818b04fd00560058011090200541f487bd0ab615344ba89af1b7e21bc4d54015936a0a9c008c025002a011c008805d07d2015c02a804301160004057c0550157013c18b81c4812f002c192408b801602240e081bf0126021a012c00b00ba0fa400880150112015c0e085b900aa071418b804f0d4201e4012405d802a0154008805700ba0ccc03c808b0086025c02381c50cc2078c24940019b7e000204bc00b011207042dc8d6b00ef001c3f5405d8016017402380890382015402181c50cc216e444381e30d8a37e43da82b905760cfc014850a80eb35ac11e405d801602240e085b9004b08f46b5805c802b009403a802509c20044012818b1366155c00a4025802200944f887c10856016e2bc8078804b00440128dfb143500960088d7b0f82155c1a5401180b6009402a80770022002c15b83f7059602243f0813881170adc15a83f71b7e03b2040c0470b0e010a03bc07700b70094008805b0086011c3308057010213f43db408180220094021804700aa300c0e24077804a0044023804300b6161c02a80770016011c04080570a0a022454d82cd0fe5020600582b90576015c28480890e4a1a04014835d05bd01de02a80470cc20824343405b80220094023805700aa010c03b830907d2020463a84e709d2021c2b3873b06f2016c20a841901be004c1c88ebc8103011c2c3800b05960aec15c866100ae0224343808100521c9409b408180160cfc0444077804a0044023804300ae161c023804300ee002c02a80890102002c044866111aa015419f81bf18ea13b4275828d03ba0b62040c72506b6079447a40778016010c0238661011201543da81dd0f6e22bc19f82d0804b00944f8801113e6324c03ac18b135900960088ecf004a062c3df40738ace138c439865f0c8e1012012c011078a3eac6f2807312ea156c1e287bc802300443af802500ae0154021808709ce01d41f480ed0552002c0e28089123a1f841fb40758dba004403a87691922308404b4075804a0154008800700e9017602e808680eb002c044900100ea168c5f383f680eb20548008329019e0e2c16a81d2804b0094017c02f135901763b48107186a34ba012c011004a01743af854d063d0176096802480b7144c2a04025802200942a6875f135d00964da8015827a263a008c011002a152436e841d09c63c1200ac00b002a015c00880890dba10742b384e306f2338c27485af18a500560128015005f27c46f58994802b00446b58025002a004401783b90862152420e8e4b06f100be00589d5203a0ad426c87b6804b00541f489ad1cde25d200ac249002300441f480150086015402b804f01da) (q (ReplayFast.packedGroup 6 0x400283e9046e36fc02a40058002000c06d8089012e0174002802300ad00ae001800101020222002c02b0166000c00080db06560012011c7cd0045025e00181d2812313dc399836a80570004001805d0056015c044846f01031f842b88e4a8057000c01580cd00ab000400180db008e0cdc0e280870ea601540df808908de13bc08c852f0fc215c40c48ab3057602f2015c0030002011c06d805d038a0cdc3f08081040e00aa040c0010006005c09d805d0abe094404080ed0e760e2c2af80c314961f5c75d8e99049a004a040c0010006036c0238337038a01746df80ed040e1f84015405d80060332011c7e10311005e0008003046e000400181c101121f842b8846c8007000c097818b00020204001c023002e000404889bb135e09b436980c9000602cc4da805d01e606ec1368001137622fc00183e90612025c4d580ab968e3b4c06780fd04263b6c73a83fd08be404a04bc00300ba0c241f480970e3213e436986210002228426a85b50b660a2c02881e11126220425180450147328c115878e812f13d40f0851509ae435a048c18b0045022e2bb81bb04a203f2011c0030116005c05980010291005e001801707d21a840794017812215b404b80170122000c04587bf0da602cc4b9802313290246001808b000226ec04b80170122262204bc003092e0172048c023016627da040c115186e038202ec001010226ec02e803b09fd02060c5838700bb07a402e83e9031638e4079405d8006022c00b87c101660cca00bc0030122022a001c00100060454097818b072d000e001805d031626da001c017010207244dc87e1000602040008163002e38f445f86c700ba26ac04b89af131e03cc05580a30c0213bc2db887d01aa168c35340d58706164c0a78296814700040518162815726bc36380c8814713d45754097800601741f480f3011b04145b385fd1d4902060c5805d872e005a011c4e90221005e0008a331376062c5a540038006000400b89b708aa104200bc003099203cc011400380060fa400b910307d2008e0008b4a802f0fa4000837c800700040f48003031626dc4dd89ab1b7e0c62001c0d500023d1452d8f748003000c1368001185a10e402a400180060fa40008017102a028c0178010802f0574001800107d207e407940018006017402a80ab00060fa41848081002e017402a80892002168c00083f706aa008c00387f280471b8c2c09001035a06ec03981d70202002c0a18931043d00060408017035a017400080230351005e040881500ba0154044800307d2004400b828e80bb017404b8001135e26dc040800304da1b2c04681ad01932e244d6408d812e26d40088003010204bc1f49001011a168c108408d902a0232040c0030102015405580f50002020402a808900060fa418481e907ee0e2c0878c6100ae01e43bf80c881eb00040408047010e010c0e080550112000c0f483f70cc211bc2d484ef0fde0b243db40818002025c4db803b01021ef2064c46f085e070a000c001019201540018309009602aa064c00100060c2402580f280b30d6402c40018006032402a80ab01920154001800107d1032600180f300060fa46df8e31012f062c001405d81e6000a02dc41519b9000e04b80f501fe000c035808900aa013c02b90b1010d000e06480ff01ea025c001805b00ba06f409880570032392c044413180ba19d40ab812f01ee055409281310266180415a90010b4615ac70341578f8206ec261854902d6225469588a70b4617c40b9854d02ae26ba0b9c4c3135a055e15a83df0f6d04462d78c048193017402d8003102a08640da80c9037a0e4c04186d512622a8476d82b100ca055c088821303a21e5473f40c980b6017400180ff02ee068a051c81503760ca479980a30106033a051c6d514d2004c35a906d09b6084c21087a51cea1d1c06480a281eb017400186d500b61d7c07a400f872a003a07ac4e30ace1074782400381ea000c07f805b00ba079c04b80238112015c2d7808700aa05cc37184e3102a011c02a9001114e07b41c7819d0fc20624003800d20ee19a43d2802303e507b645385810dc6138c04384ef008e01cc2aa8189000e12fc22183e503d907ce120834c83db022402b85af0636144416787f283cf016c00180ff003e01720e1c21716dd007e0f2801e81eb016c02e81ad000603fc0e181e520e6016c0f280f500b9070e0d6801f20e6007c07ac1ad038603d200fc6e3102a077400f8e490096079c76d83ab2059007e0ee8567035a1b8c271881508962b2c20c819f00260abc00f41e7902a229c0dd8507080907960da881509c618446044003819a000c08487bf0d960382001c003136e1efc040c6cb131d000e001808083c71b2c4c941dd8ace138c40a8d2b0caa06e42028747055e09a20edc8150daa138c17b8b7f002606d428b865b0a0606043a38e7a82ef1b540b38729191205da07fc46f01fd070e3df86731da906a640a88a70376400428a851703020aac00940ff819a06a404b80ff038604920ebc8150dc6138c394807304d206d428b82b103ad03fe07f89ad0ce626ba07fc00301fd075e0c0865a8353016c02e809f902a144c439809f0a061d1a04fc8150a2621cc13482b10301025e02d81ad00b901ce394807280b7016c04481c1012e015c02e81a9037a027a0e1c67301ed016e0d4809700b6) (ReplayFast.packedGroup 6 0x390c2fe81eb0a36420403d418d800220546a78081003a34a42578eed1f2e390a0c0c181001240042d180ff00561fac00085a3102a0c240dd8705032e062c2488bef07820e4c3b590870e05062e0008195001603ea0c0c001005600f40158309001201b4067806102fe03761338bf080cb267418e8982802700040368033102a0abc1588177030201944aa80a70762004c23080dd085905fe00084f50ae6020428e851f07fa3e5a036c001024e20540dd8f3302ee196c27b81811dda0ac403641778a2a0d220b7c2670f79033e000802b007a00240158309002e008c01280b18002023472480170ace07945fb90a90162002c24d8eed033e092c0b740b18002159c0f28bf7011a3924854881510e6196420285fd1d7a0dec1f88486801300040158009007901fe00080d705d207c403f800102ee0b9c1b880ce80130024087808e80a700042fe84f109623af473a4009800200ac01e8001001200ac184805317e202c40578e2d090e068c39486e31961014e004805317e1022e4cd831d13010026000802b001200f601b8d3a8013022c00486e301fe1c041994009805605fc18480ab0a4e00f421e8985116e26044b986610b52221c4128ad316ee0a24146888300120e140c2c7b70682166a0bfc31d0aba266a01ec005007902ae000803d1e5600446a08eed1f220194139819309e639da045c08b01561ef2045c08b08f105f60c287bc8267000436e832303f2126408d81611c923bb40fb82f7091a04ca0b4c001207e1a5434d8d111d32148c28e807b06420b84171846702d105de00085230a3e1a4454b4169895a088a079c5b501e50576548814980020c8c1818ae90a8e0e4c64c414395ae3472071c4670e0500be7238000805700040b4802f005605dc0a1817d0002038c36c815b050a0f4c5c78149083a1a846d14143800205dc0b4802b02ba1cd43998777028505f601b814282d300040b4802b028605de017802b016609fa0b9c0010ae610746418ac10fae12bc20286111d5e009c80a84710eea093a0b5c57302c202047f78e990bb601ec28d836f1f22105c22281238c9a193c148410b9582048c0858d05060d05a6015815d02c7000436c8c65042a1a5a0aec02f04fd055e46c8000825f43244eb406b80023a640db8064805f0004015812f00d600dc40a802f028504e636e8a691382329409c82af05620194009849d09a101ae097806b0055053e0008323043224c41dd406b902a00bc0fc824900d504be1c38001025e00ac3af8143815a1f02062c00103f204c40c786dd0646426c7248327018904fe00086dd0646426c6bc82f703ee105c099c03f096104c600086dd0646426c20e800116ca0a02097c0b90055046e00081f90dba0c8c84d80b31f1e0bdc0fa8273032504663df87c10d7e1c0401d41118002035c2bd8e66821f017406440ff800202bc01b40f386b21fca015c001005603cc07f87c10f7e00dc67c81c681ff03fc079802b20a60524080c001064635041e98063004d03fe015838681eb000420185370a4614745ae903f087e0f9c03d40f38002414c015838701ea03cc1c380618002049c19186e3015e392407f806106e244041bd83f50bfa104c22340ff800202bc72486e3024e20543a383d302fa09a41ff82af088e088426640f5835a414a079c03700d5033e121800080430084019c001102a0c8c03081b90a060dec01985fc804300040578e49020e1b8c09388150e8e0f4c134817d09ee0ffc1578021094212e43be40c98dc602bc0c78e4909be00040578e490dc60c8c77683d322020fd4226813f01921a52057c00106461b8c0e6405d80020c8c057402b8002414c3df86bf01e600ac38080cf02f20174000832315fe016e02d81a2819f1efc01586bf20a61c0411d402b800203cc3df86bf20a61c0407a80371c9200ac2b381dd09c601cc565844d019e067c349817f190d00ae015800081eb00043df86bf20a61c040798025031a0132079c0010f7e1afc82980f30e0203d401b805d8f820174363848481eb414c3808023007a1f02079c0010f7e1afc829809f01e61c0401540f3813e014a063c00106460234716805b8002023419185670e7639242438bf707ea016c29f8445018e119c32286430bfa3052068c001064603341e980631cd23a94574810b215a42ba067c8150dc6159c271826902fa112c15784cc80e71b8c0f28072804b00041918127009638b41d08c31090e042c0d1872900e61dac3488fa9018e0092066c0010646017c1b88f872171014e00083230dc6063457f8e49090e0fd420a805b12621a5422380531dda03263cf8192817b000437e849f076d02c600083231a820f4c3a38063080640fc24383fb0346119c06384ab0bfa39a2057cd41209902ae0f189e0812f000419785650c55022e00089dd0aba3cac4bc4081800215cc0af405d800227cc2ad8037130901060018b8302d22dba015c0d10f81008e00085670e762fdc1bc4017902a00042af8eaf0e76005c2fe83910c1e19647f284950bb607ac7c840178002049c191855f1d5e39a41bd8063008212540588404802314dc08d400580020a640a04003858e00060028003015e00440018001002e00141f48237011611bc01580568023000c00280af0022000400283e90046005c1848003037602ac11b4055867a054a011c003004602bc00240238006))) (q (q (ReplayFast.packedGroup 6 0x34ec05c401b8166003e01a803b0002003c002802b007e00dc00f826700361f0201fc00f0076006c01a804c8077003c00086bf006a00ac0d68701021e34ec08c400f9d9e000600780350f7e000401c8d3a80370c2401a80bd000a015402c8d3b017638bc5ad813080031efc0078035000a00fc01b80011a76052c00d40018f7e00fc27c8309001e00d400280ab1c9234ec08b838b00021ef4032803a807f1efc0078035000a34ec05d904c8073001402a8035011e02ec08a80bd00722d1a00dc055011e0e2c05d811501fa018c5a38f57007e23345ad8255077a0d340c8801a800300d40028055011e02ec08a8099025a020402f8063022e05d477c803f024e000405288ac80c7018c02480b6813b023c0c6400f801e053401a800500aa023c07e838b168e2cf4186400f806e00d40028f6f00aa02ec04780fd07162d1c0078b3d069a051c04e414d806a3dba02fc03500be11aa060c0c10529052e3f0800480030764000414785e600020a1c3b70001050616b800082730c8400041379e4e0002098c3a1000104be0af8000825b39a4000412783260002092c1270001048e141800082430654000411d9a22000207dc0fb0001045e1e98000822b390c00041098472000207fc1cb000103f67c7800081f3123c00040f7823a0002075c45d0001038e1cf800080f701ec00040e182820002056c0ad0001037e19a800081bb2a4400040d99d8a000206bcf2b0001000e001835e81ab2abc00040d385d20002068ceed0001033e33f800081972e4400040c98eee000205ece2d000102ee57e8000816f389400040af95fe0002055cd410001028e48a800081332ba4000408f86460002046c0d90001021606b800081030b94000405b85da000202cc2e7000101561b08000809307c4000403f83de000201ec32f000100de2378004806b00040028037000200f407f8001000a00d401bc283006d00d60008035007b0014052803700020cbc1b0838b15fa03f41df81b1046a0d34179846f05ce006c06540358002001401b8dbf03f20a0c047402b99f202045194005800200140158309006a00f401f80af1a760154716805900be016c19a80850f7a1afc02486d3010616bc3e68bbd1792268405a83e5160a390a041c001020e1b640b886a30116020c2fe84b11eae02da045c5a10001021602d803d0736016202dc02b000a00fc02a910d007e00d402d816e80bf265418e897a80b7000401e802b061200fc69d80351c5a016402d802280b300040158005007e34ec724803d006a029419980cd07a6016402f818f0f7a1afc1ff847280bf034436c82fc80b300fc01a83330056001402a87bd14a63c1a01fc001006e00d4002803f01c2045436980590d42053202cc005007e045407086d3006a0164046814c80b3049407c8557033100fe01e805900560c2401f81e100be020e26986d908360ffc090405f80560c2401f81e1010a308401e8035000a1a8402f83530d7e11443699075132a31044d0405f807601645108a0701321ef435f8b8f083638fa01fc00500be02043de8001000a00f402f808100b200fc01a808d09ba0ffc031802b061204bc5cd81c9112a041c399869b207e020c0458b83069e075411c82351ade038a045c4c30ea611dc465899513d618042db887d0b4e0ea406a85970b463df2041c08508c61a7438184c107c60d9a02fc03f006a02340028a3313ee281c67c8b8880b300041e9805f0eed00fe000803d006a00140158309014a03341e9803f007601643de808199f23c1a02cca3313ee288467c8c1c807f000414c82e507fe0d3c5b0869a807b000401a800500560f8401e803f015a1ef202acf93131100f60008037007a023400283e1006a053400283e10f7a0154015830903c200f4046803509ae04bc00281b30a92128c04281bb0c420f842d3808100b2020c2a6819a8107050c4ca89f10e321fac2d9828d10aa21fc051408182ee195c2d1810704790156000803d006a001402a8179030501561b48158807b00141f0803501a600141f08353000200dc2b783050832297201ac00100560c2401e8e491a76350401a83d300aa019600085db0ae602cc37e84dd095e020472c8d2903de0ed47c74055800200ac002803d006a015401d80b30f7a33e4117899e80ab00041848d3b1a820f4c05e8010806b0004015803d1a7639240028309007e00d402a816a804f00046a085730102009c2ed836f1f22105c0918d16806b0f843de8035007500fe0578c0f063a098201ac08b00ca0f8469d80af06121ef401a9083015500f60a38000800b0004002803d0055001600280bb029e001401583090176025406e803182c23924000813f0272020c1c984b106f600fc1f8841700610256000804b002e054c041876f084a183c04a8bdd02b902ee05d80cf0192033c062800481bb07e400240cf8266001205dc131000900263b58ae10f550016004802b000a02be096831d01c10286057860514fe0282057c6610a5a102c20480a18f6e1a0c37a82c5058602ea002c00901be00ac1848001022e042409b8037015e03ac3308005032a05e4453900100da049407b8155030e17c42d1857d00061edc6b68129058a0b0c05040059d9e052c0008ecf006e00140be4009800200ac01e802b0302392406780090612018406e818d8002049c2b9818d1d32176c1b7837b1f22) (ReplayFast.packedGroup 6 0x42b880128017000400580ec802303e434a83ff019100360008007001a03b4023813b0222013c008808707aa082c07785310f6a00aa008c007000204ec20080470022158406181c50272340c1038ad1066100360038001014a04ec0668117001a000400380050382015c2dc81070ae21faa006c001000e002409d83ff008e1d4c08880f5002214dc027820b038a0cdc3828733010e148c3c38189016a0a9412d8bb5040208940954009800e000406d40078002005c04380150c02002402b801901da003400380ff0151005600a800d03b6001a00cc015000e053c0064017803a005600080050012015c0e080151c960004003800d0daa055c00c816708f61f8435440158002001400480570b72041c03b400d80020014004801500ae392c00640158002001c0bd87690e0a00540008005001e005c0bd80430e461c940048057001a001c0e08d6b010e01e400d83390081005e00b800d000a0004004801f9c96015a00bc001000e04fc0bd400d8002002402b8017010e139c0068107067611bc0164017802e00760ef8006802f00040048057001a03b40218017009e167c0028001000e002402b81c10b7201d200bc001000a001c36e800900ae07042dc803d002e021c1ea807909ce2ef429680b5080e006c02a805b0d72073c597401b8002001427385b9022619e200bc56f083a0b72006c007011e003404a806d0061003600480c5000d002600380b3001a00140008009034e0702004c009001b019c0034009800207140e083f70012013c021800d01da044c188801b002e2df4043401b800a003c188838105e22f0c5bb88a1104a07fc0738289051a0e141d38bbe802f00240038107000a1584086825d025d00360998006801300040028121038200f404280090b521fbc1a780588013001400487ed069e032a004c001020e05ea003c001000a003400b80570012001c72540098fc200140008017001a002400d80070b8a32f408980610381006e0008009001a005c00e801b010e180402b84e90dc6018449880f901da0324027826717c100760008005001a005c02b84e90012011c00e8189000e19a465e81c1004a00b200ec00900e6002400680170037000400280570b5e1b8c49880f9044203241f2833316f5005e0028001001a002400b8007197a06b40e0400d88de003200bcdcf00110036000800d010e005c02b84e7008e041c0c48007002607041ed80210011005e0008009038a0fdc023805d01da044c1c0820705e20004184831100fe013a006c001001a002408380070026027c0e04013800200145928056801b000400480bf012e07040278001000a002402e804700261f840c48007001a1fac002800f0cd20ce42df85bd0fda1bdc12f8002802700040e280ed0622011c103800b87ee044c49240098002010c023801b00120714362800b0fc20624009803700aa023c05d805901e22d1a009c001038a048c01b400b8002011c021801b00120714362800b006603b43f0801e801700040238043038a1b140388017006e0622004c0010036002402380430cc20fdc017805709d207140098029003a002c016401d8002021c300804700861b1402b84e9009e099c2be801d0a5a102c5d58de110fa03a200ec001008e021c30080430afa19843b2876705ea0b0c072400b89c62054865800b003900a60008005008e010c36280570312001c2e282c50586221c4a280f30051007600e8c210ed50076047801d0e5a03ea00ec815011e06ec799818b0876094c34e86a9003a014c069808101c604d2009c001038a00241fb801b008e00d40768381040e004c5904035811e02c2017c0010036002402380430cc200bc04384ef005a00ce0908e49013900be000801b0242013c1fb8047002e03b4089811e803700140008009008607042d4801b0fc200040048047005e0004002805709d20fdc0e085a9008619840c287ee805f00041fb8009008e1dfc0e2803301da044c0818a4d09de013c04380cf026e00bc24d81a08067000400281c50382011c019804f00d203aa019c001000a003c02186c507ee17d42d48661006a32f43f787250e460d641468bab10fa1a941c2820d006500d6000800507ee17d42d487650ece00cc65e800480670004002800f00861c94391882500de030200dc001000a2d540c4400988de000401a80570036011c021866107ee00240768113038a0bd40008047040e0e04178801386120c44025804e8013003c00083f7006a015c00d804700861984047806d00120624003800d038a1b14011808704ce139c0504009811e049401988150282029c0098008806b11bc01a403798fa03b201ac001003602fc0438121009e011c0bf80ed022600ae2d681c4803711bc00d401f98fa062200dc001000a003c0e08047008619841fb801b01da044c00f8057038a1b1410380930f6e18dc35584eb00561d9482c402b800200140218b770002001400780430ffe2284144401f8002006c08980ed07ee010c02381c50d8a081c526804f01ae021c0818e410a562d4200dc001008e000402181c50d8a023c00d81070311006e06a8004801f00040df40058112000601a80051a76003c00d8000800b000400280388037037c3e040058036000600f8035001e02b41968005001e000435f8035011e2d1c84d80dc803f00041f08035001e001402a80670236)) (q (ReplayFast.packedGroup 5 0x97c13186f90dee19bc3c584a514ca011200ac0050022004c0048001001a001c0058017002a03b41fb87eb19720d3c00c81c500ae16e40e086d9092e021c220804f007a058c04080af02b61a4c0848d232025006600580b3002f00040a8800d000a003c00880090002004c003833b008601f427d87eb11a20f6423e8fc111420d64028888f08b612941f08784802b00140088001002e007c00580b30029005e237800d0346000400983f7002a006402b801b002e19bc338800b000e0034000808f0cea1b6405781710d46020c045809b027a11dc1d9401b8016023c0a984f30292041405e8144803302cc0054017800e00340008009000a004c03e808709ce13ea00ac001000e004c002808f00860f8406a4013801a00040c44011801a001400380010ae1003608380130002001400580570b5e13a400686d91c961c145b180110159004e00580b3001b1f840048001000a003402b80430e32392c083400d8012001c0008005001e041c1fb80430e320f840e286eb002603b40898381001a09d40e08015010e06946c987ed0b6a16cc332866706ae0a241d488350fa900560058a631582035c3088e49035e03dc74e80d902e5004e000800b000e042c04780ab0026070400a81611c92028c013807a802b0384075827900d5004e0008009000a420c021400d8012420c002400b80020024023801501da0eb40038001000a002400a80ed0016003402387530276005c02b85af038a0cdc00c80870c02392c31b87ef0e421c7c33680128033001c00080050276002c006801700ae392c00280090002001c0068527008e04ec19b81c50016005c02b85af09d200543f0800100120014007871f0e4203b4103875307ee044c3f787b706b219ac14586ad110a0e6200bc007080215cc0b4811d15a23a640468524802b001400380010016003409d80150ae2040400f4015800e000400280090016003402387530276040402b81c5066e16bc00a80870c02392c3f787210e3e21f400940158202031a005c46f0002001c00280090276003410281070312011c33480570016021c273875309f60fda005c001004603b40058189001200041d1400b800a0024000800b004603b428987530fc20fdc08983810fd6071419b85a30f0a29ec26390d7009d002e00380050002008c07685710fc2024406881c5040e002c18483110102013c02480c8801b001c00480050002003c02387530276070400685f50b5232f438287090e421c7c0e283370fde21f400980570222050c0278087041613bc2ff85b7161606ac2c88e5f11e5004e00784e90252059400183a90682114a006c001038200340838007000a) (ReplayFast.packedGroup 2 0x10022001400a801f001602cc0068007000a003c00080110026002400a83e10676010c5aa8fc10b6a16cc00182650d0900260038001001a0044002801300120cec021801500fa13ec3f5858d11a10056003800d0002001400780130012004400c8057002a0ce403e8cb9188631045a2816d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473924 : (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) p2473924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h84 h96 h100 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3210 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z902,Z4125,Z902,Z902⟩,(R u100 Z1733 100),(R u63 Z2394 63)⟩,⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u6 Z1918 6),Z2560⟩,⟨⟨Z506,(R Z3946 u84 84),Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),Z2124,(R u125 Z2734 125)⟩,⟨⟨(R u70 Z679 70),Z4024,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u63 Z1547 63),(R u100 Z2267 100),Z2871⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z954,Z4143,Z954,Z954⟩,Z1784,Z2435⟩,⟨⟨(R u1 Z376 1),Z3816,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z1952,Z2597⟩,⟨⟨Z537,Z3966,Z537,Z537⟩,(R Z1400 u32 32),(R (R Z2167 u105 105) u122 122),Z2768⟩,⟨⟨(R u71 Z730 71),(R Z4043 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1618 96),(R Z2324 u105 105),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4163,Z1004,Z1004⟩,(R u100 Z1844 100),Z2468⟩,⟨⟨Z437,Z3908,Z437,Z437⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2648⟩,⟨⟨Z575,Z3984,Z575,Z575⟩,Z1434,(R (R Z2219 u105 105) u123 123),Z2796⟩,⟨⟨(R u1 Z795 1),Z4063,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1636 96),Z2346,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1880,(R u57 Z2490 57)⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,Z1309,Z2051,Z2684⟩,⟨⟨Z633,Z4004,Z633,Z633⟩,(R u96 Z1508 96),(R u100 Z2251 100),Z2819⟩,⟨⟨Z858,Z4084,Z858,Z858⟩,(R u65 Z1679 65),Z2369,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4129,Z913,Z913⟩,Z1760,Z2409⟩,⟨⟨Z315,Z3651,Z315,Z315⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z516,Z3950,Z516,Z516⟩,Z1375,Z2132,Z2755⟩,⟨⟨(R u7 Z691 7),Z4028,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u63 Z1553 63),Z2276,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z960,Z4148,Z960,Z960⟩,(R u100 Z1826 100),Z2446⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1184 u32 32),(R u7 Z1971 7),(R Z2617 u179 179)⟩,⟨⟨Z543,Z3970,Z543,Z543⟩,(R u96 Z1407 96),Z2177,Z2780⟩,⟨⟨Z746,Z4048,Z746,Z746⟩,(R u96 Z1623 96),Z2332,Z2908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3424,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1025 u5 5),(R u100 Z1849 100),Z2473⟩,⟨⟨Z448,Z3912,Z448,Z448⟩,Z1270,Z2019,Z2654⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,(R (R Z1453 u61 61) u157 157),Z2223,Z2803⟩,⟨⟨(R u1 Z806 1),Z4069,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1640,Z2356,Z3096⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3522,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),Z1886,(R u57 Z2499 57)⟩,⟨⟨Z478,Z3932,Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z650 6),Z4008,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,Z2255,Z2833⟩,⟨⟨Z870,Z4088,Z870,Z870⟩,Z1701,Z2377,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3308 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4134,Z937,Z937⟩,(R Z1770 u36 36),Z2415⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z2583⟩,⟨⟨Z524,Z3958,Z524,Z524⟩,Z1383,(R (R Z2142 u58 58) u170 170),Z2759⟩,⟨⟨(R u71 Z714 71),(R Z4033 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1565 96),(R (R Z2297 u61 61) u173 173),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z967,Z4153,Z967,Z967⟩,(R u100 Z1832 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u65 Z405 65),Z3900,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1204 96),(R u71 Z1988 71),Z2627⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R u96 Z1414 96),(R (R Z2193 u59 59) u171 171),Z2784⟩,⟨⟨(R u96 Z771 96),Z4054,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1627 96),Z2336,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1035,Z1860,Z2478⟩,⟨⟨Z457,Z3920,Z457,Z457⟩,Z1277,(R u100 Z2038 100),Z2662⟩,⟨⟨(R Z601 u5 5),Z3996,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1486,Z2229,(R u63 Z2808 63)⟩,⟨⟨(R u65 Z824 65),Z4073,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1650 1),Z2360,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3582,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z487,Z3936,Z487,Z487⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2078 57),Z2710⟩,⟨⟨(R u70 Z664 70),Z4012,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1519 96),Z2259,Z2839⟩,⟨⟨Z889,Z4116,Z889,Z889⟩,(R u100 Z1720 100),Z2382,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u84 84),Z4138,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u100 Z1777 100),(R Z2431 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3749,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1947 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z528,Z3962,Z528,Z528⟩,Z1390,Z2158,Z2764⟩,⟨⟨(R u71 Z723 71),(R Z4039 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1614 96),(R u125 Z2305 125),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u148 148),Z4158,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u100 Z1837 100),Z2463⟩,⟨⟨Z425,Z3904,Z425,Z425⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1428,Z2203,Z2791⟩,⟨⟨(R u96 Z781 96),Z4058,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1631 96),Z2341,Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3472,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1869,Z2484⟩,⟨⟨Z466,Z3924,Z466,Z466⟩,(R (R Z1292 u58 58) u154 154),(R u100 Z2043 100),(R u100 Z2676 100)⟩,⟨⟨Z610,Z4000,Z610,Z610⟩,Z1491,Z2236,(R u63 Z2814 63)⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,(R u1 Z1658 1),Z2365,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),(R u6 Z1909 6),Z2547⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,Z1353,Z2117,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z673 70),Z4018,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,(R u100 Z2263 100),(R Z2854 u127 127)⟩,⟨⟨(R Z897 u84 84),Z4120,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1725,(R u63 Z2388 63),(R u125 Z3192 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3301,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,Z4126,Z903,Z903⟩,Z1736,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z312 71),Z3642,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u6 Z1920 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z507,Z3947,Z507,Z507⟩,(R (R Z1372 u89 89) u123 123),Z2126,(R Z2749 u113 113)⟩,⟨⟨Z682,Z4025,Z682,Z682⟩,(R u63 Z1549 63),Z2268,Z2875⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z955,Z4144,Z955,Z955⟩,Z1786,Z2436⟩,⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1164,Z1958,Z2610⟩,⟨⟨Z538,Z3967,Z538,Z538⟩,(R u96 Z1402 96),(R (R Z2168 u105 105) u122 122),Z2770⟩,⟨⟨(R u71 Z732 71),(R Z4044 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1619 96),Z2329,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z4165,Z1009,Z1009⟩,(R u100 Z1846 100),Z2469⟩,⟨⟨Z440,Z3909,Z440,Z440⟩,(R u57 Z1234 57),(R u71 Z2004 71),Z2649⟩,⟨⟨Z576,Z3985,Z576,Z576⟩,Z1445,(R (R Z2220 u105 105) u123 123),Z2797⟩,⟨⟨(R u1 Z798 1),Z4066,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1637 96),Z2348,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1881,(R u57 Z2493 57)⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,Z1312,(R u100 Z2054 100),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z638 6),Z4005,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1509 96),Z2252,(R u63 Z2820 63)⟩,⟨⟨Z860,Z4085,Z860,Z860⟩,(R (R Z1687 u105 105) u113 113),Z2371,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3305 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4130,Z916,Z916⟩,Z1763,Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1132 u151 151),(R u6 Z1925 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z519,Z3951,Z519,Z519⟩,Z1377,(R (R Z2138 u58 58) u170 170),Z2756⟩,⟨⟨(R u7 Z697 7),Z4029,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1561 96),Z2280,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,Z4149,Z962,Z962⟩,(R u100 Z1827 100),Z2450⟩,⟨⟨(R Z391 u137 137),Z3868,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u96 Z1191 96),(R u7 Z1976 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3971,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u96 Z1408 96),Z2185,Z2781⟩,⟨⟨Z752,Z4049,Z752,Z752⟩,(R u96 Z1624 96),Z2333,Z2909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3427,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1027 u5 5),(R u100 Z1850 100),Z2474⟩,⟨⟨Z450,Z3917,Z450,Z450⟩,Z1271,Z2025,Z2656⟩,⟨⟨Z590,Z3993,Z590,Z590⟩,(R (R Z1454 u61 61) u157 157),Z2224,Z2804⟩,⟨⟨(R u1 Z811 1),Z4070,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1644 1),Z2357,Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1079 u150 150),Z1889,(R u57 Z2502 57)⟩,⟨⟨Z480,Z3933,Z480,Z480⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2072 57),Z2700⟩,⟨⟨(R u6 Z651 6),Z4009,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1513,Z2256,Z2835⟩,⟨⟨Z876,Z4113,Z876,Z876⟩,Z1710,Z2379,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3309 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4135,Z939,Z939⟩,(R u100 Z1773 100),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u70 Z1941 70),Z2586⟩,⟨⟨Z525,Z3959,Z525,Z525⟩,Z1384,(R (R Z2143 u58 58) u170 170),Z2760⟩,⟨⟨(R u71 Z717 71),(R Z4034 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1566 96),(R (R Z2299 u61 61) u173 173),Z2888⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z969,Z4154,Z969,Z969⟩,(R u100 Z1833 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1212 u84 84),(R u71 Z1991 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z555,Z3975,Z555,Z555⟩,Z1417,(R (R Z2194 u59 59) u171 171),Z2785⟩,⟨⟨Z772,Z4055,Z772,Z772⟩,(R u96 Z1628 96),Z2337,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1863,Z2479⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,Z1280,Z2039,Z2665⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1487,Z2230,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z830 65),Z4074,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2361,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3583,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R Z1901 u69 69),Z2511⟩,⟨⟨Z490,Z3939,Z490,Z490⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2080 57),Z2719⟩,⟨⟨(R u70 Z667 70),(R Z4015 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1520 96),(R u100 Z2260 100),Z2844⟩,⟨⟨(R Z892 u84 84),Z4117,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u100 Z1721 100),Z2383,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u84 84),Z4140,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u100 Z1778 100),(R Z2432 u127 127)⟩,⟨⟨Z368,Z3756,Z368,Z368⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z529,Z3963,Z529,Z529⟩,Z1391,Z2161,Z2765⟩,⟨⟨(R u71 Z726 71),(R Z4040 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1615 96),(R u125 Z2310 125),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u148 148),Z4159,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u100 Z1839 100),Z2464⟩,⟨⟨Z431,(R Z3905 u84 84),Z431,Z431⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R Z2645 u123 123)⟩,⟨⟨Z568,(R Z3981 u84 84),Z568,Z568⟩,Z1430,Z2205,Z2792⟩,⟨⟨(R u96 Z784 96),Z4059,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1632 96),Z2342,Z3072⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3488,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),(R Z1874 u5 5),Z2485⟩,⟨⟨Z468,Z3925,Z468,Z468⟩,(R (R Z1293 u58 58) u154 154),Z2045,Z2678⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,Z1499,Z2239,(R u63 Z2815 63)⟩,⟨⟨Z849,Z4081,Z849,Z849⟩,(R u1 Z1659 1),Z2366,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2548⟩,⟨⟨Z500,Z3943,Z500,Z500⟩,Z1356,Z2118,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z674 70),Z4021,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,(R u100 Z2264 100),(R Z2856 u127 127)⟩,⟨⟨Z898,Z4121,Z898,Z898⟩,Z1727,(R u63 Z2390 63),(R u125 Z3193 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4127,Z905,Z905⟩,Z1744,(R u63 Z2399 63)⟩,⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z510,Z3948,Z510,Z510⟩,(R Z1373 u123 123),Z2128,Z2753⟩,⟨⟨Z686,Z4026,Z686,Z686⟩,(R u63 Z1550 63),(R u100 Z2269 100),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z956,Z4145,Z956,Z956⟩,Z1789,Z2437⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,(R u7 Z1962 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z540,Z3968,Z540,Z540⟩,Z1404,(R Z2169 u122 122),Z2771⟩,⟨⟨Z735,(R Z4045 u84 84),Z735,Z735⟩,(R u96 Z1620 96),Z2330,Z2906⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3420,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1013,(R u100 Z1847 100),Z2470⟩,⟨⟨Z442,Z3910,Z442,Z442⟩,(R u57 Z1235 57),Z2005,Z2651⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,(R (R Z1450 u61 61) u157 157),(R Z2221 u123 123),Z2800⟩,⟨⟨(R u1 Z802 1),Z4067,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1638 96),Z2351,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1883,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,(R (R Z1317 u89 89) u122 122),Z2061,(R u100 Z2687 100)⟩,⟨⟨(R u6 Z641 6),Z4006,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1510 96),Z2253,(R u63 Z2823 63)⟩,⟨⟨Z863,Z4086,Z863,Z863⟩,Z1693,Z2372,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3306 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4132,Z924,Z924⟩,(R Z1768 u36 36),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1935 70),Z2579⟩,⟨⟨Z521,Z3952,Z521,Z521⟩,Z1378,(R (R Z2140 u58 58) u170 170),Z2757⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1562 96),Z2281,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z4150,Z964,Z964⟩,(R u100 Z1828 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R u7 Z1977 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3972,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1411,(R (R Z2191 u59 59) u171 171),Z2782⟩,⟨⟨(R Z760 u32 32),Z4052,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1625 96),Z2334,Z2910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1032,(R u100 Z1851 100),Z2475⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,Z1274,(R Z2033 u36 36),Z2658⟩,⟨⟨Z596,Z3994,Z596,Z596⟩,(R Z1475 u89 89),Z2226,Z2806⟩,⟨⟨(R Z814 u145 145),Z4071,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u1 Z1647 1),Z2358,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3546,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),Z1890,(R u57 Z2503 57)⟩,⟨⟨Z481,Z3934,Z481,Z481⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2706⟩,⟨⟨(R u6 Z653 6),Z4010,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1514,(R u100 Z2257 100),Z2836⟩,⟨⟨Z878,Z4114,Z878,Z878⟩,(R Z1715 u36 36),Z2380,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3310 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4136,Z942,Z942⟩,(R u100 Z1774 100),Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z526,Z3960,Z526,Z526⟩,Z1385,Z2154,Z2761⟩,⟨⟨(R u71 Z720 71),(R Z4037 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,(R (R Z2301 u61 61) u173 173),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z972 u148 148),Z4155,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u100 Z1835 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,(R u96 Z1420 96),(R (R Z2195 u59 59) u171 171),Z2786⟩,⟨⟨(R u96 Z775 96),Z4056,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1629 96),Z2339,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z1864,Z2482⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,Z1281,Z2040,Z2674⟩,⟨⟨Z607,Z3998,Z607,Z607⟩,Z1488,Z2233,Z2812⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4075,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1655 1),Z2362,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3585,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),(R Z1904 u69 69),Z2541⟩,⟨⟨Z493,Z3940,Z493,Z493⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2081 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1522 96),Z2261,Z2845⟩,⟨⟨(R Z894 u84 84),Z4118,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u100 Z1722 100),(R u63 Z2385 63),(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4141,Z952,Z952⟩,(R u100 Z1780 100),(R Z2433 u127 127)⟩,⟨⟨(R u1 Z370 1),Z3765,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨Z530,Z3964,Z530,Z530⟩,Z1395,(R (R Z2164 u105 105) u122 122),Z2766⟩,⟨⟨(R u71 Z727 71),(R Z4041 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1616 96),(R u125 Z2316 125),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u148 148),Z4160,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u100 Z1841 100),Z2465⟩,⟨⟨Z433,(R Z3906 u84 84),Z433,Z433⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z569,(R Z3982 u84 84),Z569,Z569⟩,Z1431,Z2214,Z2793⟩,⟨⟨Z787,Z4060,Z787,Z787⟩,(R u96 Z1634 96),Z2343,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3491,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2486⟩,⟨⟨Z469,Z3926,Z469,Z469⟩,(R (R Z1294 u58 58) u154 154),(R u100 Z2048 100),(R u100 Z2679 100)⟩,⟨⟨(R Z627 u69 69),Z4002,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1500,Z2242,(R u63 Z2817 63)⟩,⟨⟨Z854,Z4082,Z854,Z854⟩,(R u65 Z1670 65),Z2367,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R u6 Z1914 6),Z2551⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,Z1365,Z2119,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z676 70),Z4022,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,Z2265,(R Z2858 u127 127)⟩,⟨⟨Z899,Z4123,Z899,Z899⟩,(R u100 Z1730 100),(R u63 Z2392 63),(R u125 Z3194 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3303 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4128,Z907,Z907⟩,Z1746,(R u63 Z2401 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3645,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1122 7),(R u6 Z1923 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,(R (R Z1374 u89 89) u123 123),Z2130,Z2754⟩,⟨⟨(R u7 Z688 7),Z4027,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u63 Z1552 63),Z2272,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z4147,Z957,Z957⟩,Z1798,Z2439⟩,⟨⟨(R u1 Z385 1),Z3854,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1176,(R u7 Z1965 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z542,Z3969,Z542,Z542⟩,Z1405,Z2170,Z2776⟩,⟨⟨Z739,(R Z4046 u84 84),Z739,Z739⟩,(R u96 Z1622 96),Z2331,Z2907⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3422,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1022,(R u100 Z1848 100),Z2471⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,Z1269,Z2011,Z2652⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),Z2801⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1639 96),Z2354,Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3521,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),Z1884,(R u57 Z2497 57)⟩,⟨⟨Z477,Z3931,Z477,Z477⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2067 57),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z642 6),Z4007,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1511 96),(R u100 Z2254 100),(R u63 Z2824 63)⟩,⟨⟨Z868,Z4087,Z868,Z868⟩,Z1698,Z2374,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3307,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4133,Z935,Z935⟩,(R Z1769 u36 36),Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2580⟩,⟨⟨Z522,Z3957,Z522,Z522⟩,Z1379,(R (R Z2141 u58 58) u170 170),Z2758⟩,⟨⟨(R u7 Z701 7),(R Z4032 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1563 96),Z2283,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z966,Z4151,Z966,Z966⟩,(R u100 Z1830 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u65 Z399 65),Z3897,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1198 96),(R Z1979 u167 167),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),Z3973,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u96 Z1413 96),(R Z2192 u171 171),Z2783⟩,⟨⟨(R u96 Z768 96),Z4053,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1626 96),Z2335,Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,Z1852,Z2476⟩,⟨⟨Z454,Z3919,Z454,Z454⟩,Z1275,(R Z2034 u36 36),Z2660⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,Z1481,Z2227,Z2807⟩,⟨⟨(R u65 Z821 65),Z4072,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1649 1),Z2359,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3551,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),Z1895,(R u57 Z2505 57)⟩,⟨⟨Z484,Z3935,Z484,Z484⟩,Z1322,(R u57 Z2076 57),Z2707⟩,⟨⟨(R u70 Z661 70),Z4011,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1518 96),(R u100 Z2258 100),Z2838⟩,⟨⟨Z880,Z4115,Z880,Z880⟩,(R Z1716 u36 36),Z2381,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3311 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z945 u84 84),Z4137,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u100 Z1775 100),(R Z2429 u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3746,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z527,Z3961,Z527,Z527⟩,Z1389,Z2156,Z2762⟩,⟨⟨(R u71 Z721 71),(R Z4038 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1586 u127 127),(R (R Z2302 u61 61) u173 173),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u148 148),Z4156,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u100 Z1836 100),Z2462⟩,⟨⟨Z424,Z3903,Z424,Z424⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R Z2643 u113 113)⟩,⟨⟨Z560,Z3979,Z560,Z560⟩,(R Z1425 u84 84),(R (R Z2196 u59 59) u171 171),Z2790⟩,⟨⟨(R u96 Z777 96),Z4057,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1630 96),Z2340,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1866,Z2483⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,(R (R Z1291 u58 58) u154 154),(R u100 Z2042 100),Z2675⟩,⟨⟨Z609,Z3999,Z609,Z609⟩,Z1490,Z2235,Z2813⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,(R u1 Z1656 1),Z2363,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3602,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),Z1905,Z2544⟩,⟨⟨Z495,Z3941,Z495,Z495⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2083 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z670 70),Z4017,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1523 96),Z2262,(R Z2853 u127 127)⟩,⟨⟨(R Z895 u84 84),Z4119,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1724,Z2387,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z4142,Z953,Z953⟩,Z1783,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z373 1),Z3773,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2594⟩,⟨⟨Z531,Z3965,Z531,Z531⟩,(R Z1398 u32 32),(R (R Z2166 u105 105) u122 122),Z2767⟩,⟨⟨(R u71 Z729 71),(R Z4042 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1617 96),(R u125 Z2318 125),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u148 148),Z4162,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u100 Z1842 100),Z2466⟩,⟨⟨Z434,Z3907,Z434,Z434⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2647⟩,⟨⟨Z574,Z3983,Z574,Z574⟩,Z1433,(R (R Z2217 u105 105) u123 123),Z2794⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,(R u96 Z1635 96),Z2345,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1879,Z2487⟩,⟨⟨Z471,Z3927,Z471,Z471⟩,(R (R Z1295 u58 58) u154 154),(R u100 Z2049 100),(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),Z4003,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1502 u32 32),Z2250,Z2818⟩,⟨⟨Z856,Z4083,Z856,Z856⟩,(R u65 Z1673 65),Z2368,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,(R u6 Z1915 6),Z2554⟩,⟨⟨Z504,(R Z3945 u84 84),Z504,Z504⟩,(R (R Z1370 u89 89) u123 123),Z2122,(R u125 Z2728 125)⟩,⟨⟨(R u70 Z677 70),Z4023,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R u100 Z2266 100),Z2859⟩,⟨⟨Z900,Z4124,Z900,Z900⟩,(R u100 Z1731 100),Z2393,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
