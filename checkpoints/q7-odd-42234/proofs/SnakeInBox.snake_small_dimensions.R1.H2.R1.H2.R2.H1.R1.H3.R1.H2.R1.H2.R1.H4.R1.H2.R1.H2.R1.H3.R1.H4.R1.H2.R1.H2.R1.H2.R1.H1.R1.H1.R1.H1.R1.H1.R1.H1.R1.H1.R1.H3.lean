import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 3959857203) (lf 7315628109) (lf 130857655943338)) (node (node (lf 2214830101) (lf 2064508) (lf 2214830101) (lf 2214830101)) (lf 35738222026781) (lf 1744981) (lf 140203907735787)) (node (node (lf 125905692565667) (lf 139653278580836) (lf 125905692565667) (lf 125905692565667)) (lf 292768064398032928) (lf 6376087631) (lf 2072701)) (node (lf 4094009387) (lf 5302198343) (lf 129757741613220) (lf 3326211))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 103366442524836) (lf 6375989319) (lf 68726792429645)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 136903762026697) (lf 9372026984762366017710)) (node (lf 96218610196643) (lf 141300197695649) (lf 1144036915530023070) (lf 8523726942)) (node (lf 12684992677) (lf 43985364631560) (lf 127558852591782) (lf 3326223))) (node (node (node (lf 1243039680132513813) (lf 125355600674856) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 106115288703145) (lf 53331750412365) (lf 139104396091597)) (node (node (lf 1008911880453079196) (lf 136352864600136) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971869) (lf 14967070875) (lf 132507192107241)) (node (lf 128104447402149) (lf 1614019) (lf 1153045214564909264) (lf 141304359002353)) (node (lf 12819243183) (lf 7969930299079227113608) (lf 136904835899561) (lf 3309863))) (node (node (node (lf 155037179543579) (lf 128654940913716) (lf 155037179543579) (lf 155037179543579)) (lf 279256166205636634) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 68725987057741) (lf 8892402629997261095088)) (node (lf 58827831894059) (lf 117111478853827) (lf 1876069) (lf 141303956250817)) (node (lf 62126769446953) (lf 129207314784459) (lf 59930565173323) (lf 3162431)))) (node (node (node (node (lf 1597603) (lf 3178845) (lf 1597603) (lf 1597603)) (lf 1482805) (lf 14027432133) (lf 62129722712141)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 5704810516) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389089) (lf 12913288357932669026382) (lf 8389361724)) (node (lf 7315267629) (lf 6912860231) (lf 61029808136231) (lf 3326217))) (node (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 14027448523) (lf 132507057873125)) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 136354006204616) (lf 9372022478413690945710)) (node (lf 95668787273890) (lf 9445602264933595480224) (lf 53332622934096) (lf 69826371108926)) (node (lf 1433647) (lf 128106595147973) (lf 128108608659657) (lf 3195163))) (node (node (node (lf 98966516703378) (lf 136350717116456) (lf 98966516703378) (lf 98966516703378)) (lf 105565532881064) (lf 53331750395977) (lf 9298240007368016167116)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 53332555817045) (lf 132507192074449)) (node (lf 128104984289445) (lf 1613893) (lf 9445746397715736690848) (lf 141304358969569)) (node (lf 16040452267) (lf 8560262142083443753096) (lf 132506789159081) (lf 3244331))) (node (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 55528894275619) (lf 125359358771296) (lf 55528894275619) (lf 55528894275619)) (lf 864796144299262110) (lf 105180088500219139439820828) (lf 811059)) (node (lf 102815948431523) (lf 117111747322053) (lf 59930162274341) (lf 9482770506747171700928)) (node (lf 11216124835161333661736) (lf 981897982156300482) (lf 4058770143806306730026) (lf 3350935)))) (node (node (node (node (lf 1376393) (lf 3162463) (lf 1376393) (lf 1376393)) (lf 33538661720085) (lf 1695823) (lf 59930565189677)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 14564368533) (lf 140203773485287)) (node (node (lf 1026919682631049378) (lf 138554169589866) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197744801) (lf 140202833862863) (lf 141304224653501)) (node (lf 3984766962290204688420) (lf 127007486173379) (lf 60480052314150) (lf 3260685))) (node (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 13893198023) (lf 139104127639781)) (node (node (lf 6510092321) (lf 139650862661696) (lf 6510092321) (lf 6510092321)) (lf 139100906021037) (lf 52233044189211) (lf 62129856716849)) (node (lf 1384489) (lf 5033730115) (lf 53332488618016) (lf 141304358756543)) (node (lf 3154468903) (lf 128107668906183) (lf 132506789404841) (lf 3277089))) (node (node (node (lf 172041) (lf 102266661453876) (lf 172041) (lf 172041)) (lf 34638710399027) (lf 12396644407632502292552) (lf 9298226494919463764140)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 51133398294605) (lf 141303419347153)) (node (lf 6789194545579406164104) (lf 55530505150531) (lf 6778806339) (lf 141304358772929)) (node (lf 8781505959783715651750) (lf 58829979607107) (lf 8855486620552901755048) (lf 3211569))) (node (node (node (lf 120409073901723) (lf 1736788) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 1080987069898670280) (lf 69826438324271)) (node (node (lf 55528894341157) (lf 136354475212896) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 105181121531399715324264476) (lf 141303956185273)) (node (lf 129204361715875) (lf 954875284611965122) (lf 59380406452260) (lf 9482761497348356702400)) (node (lf 106114751766697) (lf 5167996997) (lf 131407546245323) (lf 3260741)))) (node (node (node (node (lf 630829) (lf 3342691) (lf 630829) (lf 630829)) (lf 270245118056103956) (lf 7449747535) (lf 62129722662989)) (node (node (lf 846764701413228692) (lf 138550948364346) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810925) (lf 778311) (lf 140203773485231)) (node (node (lf 56628003282983) (lf 139654083887216) (lf 56628003282983) (lf 56628003282983)) (lf 106115557105825) (lf 1144037465621479630) (lf 140754468831420)) (node (lf 15906218155) (lf 1646665) (lf 131407143297191) (lf 3211535))) (node (node (node (lf 3557007381) (lf 109962437656616) (lf 3557007381) (lf 3557007381)) (lf 4362543145) (lf 16040714439) (lf 139104127639725)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 51683221266458) (lf 508967238280806448)) (node (lf 252227970163589128) (lf 6644392003) (lf 141302345490641) (lf 140754602934462)) (node (lf 7449468967) (lf 128107668906181) (lf 136905372803301) (lf 3309861))) (node (node (node (lf 30788473225224) (lf 119858847760436) (lf 30788473225224) (lf 30788473225224)) (lf 33539064487963) (lf 123709085573325) (lf 69826572574827)) (node (node (lf 11208532131) (lf 123159932829786) (lf 11208532131) (lf 11208532131)) (lf 1432213954964701230) (lf 68725718605853) (lf 141303419314353)) (node (lf 8560118009301034123400) (lf 55531042054213) (lf 6913024035) (lf 141304224686305)) (node (lf 62126769446959) (lf 120410416455883) (lf 1925227) (lf 3195187))) (node (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 1745043) (lf 110621361578709332567638062)) (node (node (lf 95119098552483) (lf 128658162139236) (lf 95119098552483) (lf 95119098552483)) (lf 35738356162593) (lf 69825498701915) (lf 140754200363192)) (node (lf 1053937981860438178) (lf 1026937276964864197) (lf 130307497435301) (lf 3219847)) (node (lf 864788446912544936) (lf 6241787981) (lf 130857723322570) (lf 3342663))))) (node (node (node (node (node (lf 17314627618) (lf 3178833) (lf 17314627618) (lf 17314627618)) (lf 3557187619) (lf 14027432139) (lf 1941613)) (node (node (lf 4093911069) (lf 2080894) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 292766964886405152) (lf 8523604059) (lf 68726792364093)) (node (lf 7315234859) (lf 56630151028807) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 13691617436) (lf 3162479) (lf 13691617436) (lf 13691617436)) (lf 103366442524820) (lf 7449731143) (lf 68726792429613)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 136904298930377) (lf 8855513644349823500462)) (node (lf 127004935774371) (lf 7121298999747529801888) (lf 1843297) (lf 8523726910)) (node (lf 15906218149) (lf 43985364615176) (lf 130857387475110) (lf 3227925))) (node (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 123158188531870) (lf 138551887888456) (lf 123158188531870) (lf 123158188531870)) (lf 7084401006900703232156) (lf 122610245001371) (lf 141303419363565)) (node (lf 101716705222823) (lf 13624729795) (lf 1013431976446263456) (lf 141304359002337)) (node (lf 16040468655) (lf 8560226109437932765320) (lf 128108474212521) (lf 3326247))) (node (node (node (lf 87421711769747) (lf 131953475846196) (lf 87421711769747) (lf 87421711769747)) (lf 279256166205571098) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 68725987057693) (lf 9445818464107209818288)) (node (lf 58827831861283) (lf 125907571876035) (lf 59930162520133) (lf 141303956119745)) (node (lf 11215908654132681343016) (lf 129206509461699) (lf 59930565173291) (lf 3211583)))) (node (node (node (node (lf 13020446866) (lf 3195229) (lf 13020446866) (lf 13020446866)) (lf 33538661834789) (lf 15906513101) (lf 62129722712109)) (node (node (lf 6241624093) (lf 119859250413626) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 50583239688212) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 139653412798566) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744825) (lf 123710025195727) (lf 68726725247036)) (node (lf 4094009381) (lf 12027736546106405347394) (lf 60480052543558) (lf 3178765))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 14027448519) (lf 139104396091627)) (node (node (lf 4362346525) (lf 131954281152576) (lf 4362346525) (lf 4362346525)) (lf 103916399665325) (lf 136354476007624) (lf 1974385)) (node (lf 126455112851618) (lf 9445602264933327044768) (lf 53332622934048) (lf 69826371108926)) (node (lf 3288719399) (lf 110514274869385) (lf 128108608659625) (lf 3244315))) (node (node (node (lf 116558702747794) (lf 138549740404776) (lf 116558702747794) (lf 116558702747794)) (lf 136351858458792) (lf 62127843418185) (lf 9298240007368016167084)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 53332555817037) (lf 132507192074417)) (node (lf 128105521160357) (lf 46734143692867) (lf 1153045214162190496) (lf 141304358969537)) (node (lf 12819226791) (lf 1663051) (lf 136904835670185) (lf 3309867))) (node (node (node (lf 120409073885339) (lf 1523770) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 1008921229322191048) (lf 61030076833871)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 105181121531399715726983196) (lf 802866)) (node (lf 129204227498147) (lf 125907840344261) (lf 59380406698052) (lf 9482770506747171569856)) (node (lf 132503030849709) (lf 1053955576194228418) (lf 495455339819909162) (lf 3178821)))) (node (node (node (node (lf 1638537) (lf 3318163) (lf 1638537) (lf 1638537)) (lf 270246767524986916) (lf 5436465227) (lf 68726792478797)) (node (node (lf 10805813397) (lf 128655343566906) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 14295802005) (lf 131407411994831)) (node (node (lf 1026919682631073957) (lf 139653681234026) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557171377) (lf 140202833862815) (lf 17181941996)) (node (lf 11879686315) (lf 113263121064130) (lf 495452590436827174) (lf 3293453))) (node (node (node (lf 1220755) (lf 1376296) (lf 1220755) (lf 1220755)) (lf 3825639465) (lf 14966972619) (lf 130307900350669)) (node (node (lf 1297089473536073756) (lf 116561655005256) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 139100906021021) (lf 51133398212635) (lf 62129722499121)) (node (lf 26940786663461) (lf 6644342851) (lf 123710025179345) (lf 140203773386943)) (node (lf 4228243499) (lf 119310502125705) (lf 136904835915977) (lf 3178789))) (node (node (node (lf 466965) (lf 105565196386356) (lf 466965) (lf 466965)) (lf 34638710399019) (lf 12396716465226540220488) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 69823350956079) (lf 68725718605909) (lf 141303419347121)) (node (lf 8560118009301034123428) (lf 55531042021443) (lf 6778806307) (lf 141304224751857)) (node (lf 1450033) (lf 12175256455500821782594) (lf 9150634525732254580904) (lf 3244337))) (node (node (node (lf 120409073868947) (lf 1785946) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 1080987069898653896) (lf 69826438291535)) (node (node (lf 10773132750418941878306) (lf 138553498501216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1581121) (lf 1826911) (lf 141303956054201)) (node (lf 129205167055019) (lf 1026932878649893058) (lf 130307766132933) (lf 3162371)) (node (lf 132503030833321) (lf 6241755211) (lf 131407546245291) (lf 3342661)))) (node (node (node (node (lf 147339658756124) (lf 3178861) (lf 147339658756124) (lf 147339658756124)) (lf 270246767524872212) (lf 5302214727) (lf 62129722662957)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 770118) (lf 140203773452495)) (node (node (lf 56628003266595) (lf 138555109113976) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728433) (lf 1008928926708908190) (lf 16980476092)) (node (lf 11879686309) (lf 44535120437257) (lf 130857454854342) (lf 3244303))) (node (node (node (lf 5704491029) (lf 116559507521576) (lf 5704491029) (lf 5704491029)) (lf 66524816023593) (lf 16040845519) (lf 139104396091621)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 50583642390554) (lf 508967238280806448)) (node (lf 252227970163572744) (lf 441393450110713923) (lf 123710025113761) (lf 1153061708313116862)) (node (lf 7449600047) (lf 119310502109321) (lf 132506789388489) (lf 3162407))) (node (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 132505178595533) (lf 62129856929871)) (node (node (lf 11476967587) (lf 125358956118106) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 53332555767885) (lf 132506789224625)) (node (lf 8560118009301034107016) (lf 55531042086981) (lf 7181459523) (lf 141304224686273)) (node (lf 35737416605737) (lf 129206509478091) (lf 61030211084387) (lf 3277107))) (node (node (node (lf 2214830107) (lf 1917034) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 1794243) (lf 110621361578709332299202606)) (node (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 35738221944865) (lf 6510338127) (lf 140754200232120)) (node (lf 1053944579064430763) (lf 1630279) (lf 129757943210180) (lf 3227907)) (node (lf 1080961229026328744) (lf 7315529805) (lf 130857723322538) (lf 3162443))))) (node (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (lf 3959840803) (lf 13758980293) (lf 62129722712165)) (node (node (lf 6241394717) (lf 105565599039546) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 6174711876) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 69825364451407) (lf 8389492828)) (node (lf 3288703013) (lf 6912811079) (lf 1892455) (lf 3211529))) (node (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (lf 101167217803412) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 123159866671304) (lf 9372026984762365821102)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 53332690051153) (lf 8523595838)) (node (lf 15906349229) (lf 114912455614661) (lf 132506789404901) (lf 3277077))) (node (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 123158188531868) (lf 139651399532616) (lf 123158188531868) (lf 123158188531868)) (lf 9298023808194401697964) (lf 14698504347) (lf 132507192107217)) (node (lf 101716168335497) (lf 1630403) (lf 1153045214564909216) (lf 141304359002305)) (node (lf 11745452199) (lf 8560262138234951729288) (lf 136905372803273) (lf 3162411))) (node (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 270248416591036442) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 55528088969251) (lf 138553095848026) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 68725718556749) (lf 9445818464106941382832)) (node (lf 10994520702001000833058) (lf 125907840311491) (lf 59930162520101) (lf 141303419248833)) (node (lf 11216124826914795126824) (lf 129207314800843) (lf 495455339820105802) (lf 3277119)))) (node (node (node (node (lf 4899282953) (lf 3277149) (lf 4899282953) (lf 4899282953)) (lf 33538661834773) (lf 15906480325) (lf 68726792478821)) (node (node (lf 10805813403) (lf 123157785346106) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 50583239688212) (lf 140203907735759)) (node (node (lf 810742502202319010) (lf 131957099724906) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691323553) (lf 140202833862875) (lf 68726725247036)) (node (lf 7315234853) (lf 127007083520195) (lf 60480052543526) (lf 3195149))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 35737953542185) (lf 14966989007) (lf 132507057873101)) (node (node (lf 6509830173) (lf 136352327729216) (lf 6509830173) (lf 6509830173)) (lf 103916399665309) (lf 1794139) (lf 62129856946257)) (node (lf 126455515512999) (lf 9445602263833815416992) (lf 436900847076114464) (lf 141304358887647)) (node (lf 4228259887) (lf 119311039013063) (lf 136905372803303) (lf 3277083))) (node (node (node (lf 116560313360530) (lf 139649252048936) (lf 116560313360530) (lf 116560313360530)) (lf 136352328261800) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 3422855203) (lf 126458065109076) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 68725987057755) (lf 141303419347177)) (node (lf 101716705222793) (lf 55530236715075) (lf 6913040483) (lf 141304358904033)) (node (lf 16040452263) (lf 58829979623499) (lf 9150666052579048063176) (lf 3326251))) (node (node (node (lf 102815008776339) (lf 1572928) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 1080978823360118984) (lf 61030076833839)) (node (node (lf 55528357437477) (lf 128657893703776) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689374) (lf 105181121531399715726917660) (lf 2039929)) (node (lf 129205167038635) (lf 125908377215173) (lf 59380406698020) (lf 9482770506746634698944)) (node (lf 132503030849705) (lf 1053962173398212802) (lf 486447590205374506) (lf 3195205)))) (node (node (node (node (lf 368669) (lf 3342687) (lf 368669) (lf 368669)) (lf 270246767524986900) (lf 5436465223) (lf 68726792478765)) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 119311307415701) (lf 131407411994799)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 140202699612367) (lf 140754468831420)) (node (lf 11611234469) (lf 126457260597442) (lf 131407277777063) (lf 3326221))) (node (node (node (lf 1269907) (lf 102265856147496) (lf 1269907) (lf 1269907)) (lf 66524279119913) (lf 16040714443) (lf 130307900350637)) (node (node (lf 106113677910173) (lf 119860189937736) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 52232909840411) (lf 62129789829200)) (node (lf 252227970163589156) (lf 5033746499) (lf 141302345490649) (lf 140754603065566)) (node (lf 7449468971) (lf 119311039013061) (lf 136904835915945) (lf 3195173))) (node (node (node (lf 270345) (lf 109963242962996) (lf 270345) (lf 270345)) (lf 34638710399003) (lf 12396716473473078771788) (lf 1957999)) (node (node (lf 6644097059) (lf 138552693194836) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 51133398294557) (lf 132507057660081)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 7181492323) (lf 141304224751841)) (node (lf 35737416622121) (lf 12175328513094859710530) (lf 9150666052579047833768) (lf 3309873))) (node (node (node (lf 837756402579759250) (lf 1835104) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 1794261) (lf 69826438291503)) (node (node (lf 10773348923201055662114) (lf 139653010145376) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356260913) (lf 6510338139) (lf 136904835801273)) (node (lf 129205167022243) (lf 1026937276696404162) (lf 130307766132901) (lf 3187075)) (node (lf 132504104607917) (lf 7315497035) (lf 130307900137643) (lf 3162439)))) (node (node (node (node (lf 1417373) (lf 3195245) (lf 1417373) (lf 1417373)) (lf 103916265447589) (lf 6375989323) (lf 68727060930637)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 95507501207548606221221916) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 1324083581899038754) (lf 139654620758136) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197728417) (lf 1144037465621479582) (lf 2089087)) (node (lf 12685025453) (lf 43985364631620) (lf 130857454854310) (lf 3260687))) (node (node (node (lf 5704687637) (lf 119858042454056) (lf 5704687637) (lf 5704687637)) (lf 8120705081) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 105563922088092) (lf 128656283091016) (lf 105563922088092) (lf 105563922088092)) (lf 139101174472861) (lf 51683154018330) (lf 62129789599792)) (node (lf 101716168335525) (lf 13356277955) (lf 123709622460577) (lf 140203706269886)) (node (lf 11879702699) (lf 128107668971721) (lf 132506789388457) (lf 3211559))) (node (node (node (lf 50031738724379) (lf 125356405981236) (lf 50031738724379) (lf 50031738724379)) (lf 2287666513556575436826) (lf 123709085573321) (lf 62129856929839)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 68725987057749) (lf 9445818464107210014928)) (node (lf 1400875) (lf 11953868503918762827842) (lf 7181459491) (lf 141304224555201)) (node (lf 62125695672361) (lf 120410282221763) (lf 61030211084363) (lf 3309875))) (node (node (node (lf 1946378261) (lf 1966192) (lf 1946378261) (lf 1946378261)) (lf 35738222026805) (lf 1794195) (lf 110621361574202983892762670)) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (lf 292768064666533936) (lf 8523620447) (lf 136904768684216)) (node (lf 1417261) (lf 4899528771) (lf 129757943210148) (lf 3260675)) (node (lf 1080969475564880044) (lf 6241755205) (lf 1071986469458493610) (lf 3195211))))) (node (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 1378133375302656034) (lf 15906480331) (lf 68727060930667)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 6174711828) (lf 140203907735783)) (node (node (lf 125905692598437) (lf 136354877866086) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389105) (lf 8523604047) (lf 8389492796)) (node (lf 4094042157) (lf 6912794691) (lf 61029808365639) (lf 3227913))) (node (node (node (lf 18120032302) (lf 3309935) (lf 18120032302) (lf 18120032302)) (lf 103366241058964) (lf 4058707078566841499718) (lf 110016824881924623630434348)) (node (node (lf 999903581619609754) (lf 126456722931776) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115557187741) (lf 136354476007636) (lf 9372026984762097385646)) (node (lf 127005338427555) (lf 9445602264933595545760) (lf 53332555735073) (lf 69826371108926)) (node (lf 8707709976289488486564) (lf 119310502125765) (lf 136904835916005) (lf 3162395))) (node (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184553) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 122060489179290) (lf 141303419363561)) (node (lf 128105521160359) (lf 1663171) (lf 1153045214564843680) (lf 141304358969585)) (node (lf 12819226795) (lf 8560262142083443769480) (lf 136905372803241) (lf 3195179))) (node (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 279255615845777434) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 29140078338083) (lf 139652607492186) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 68725718556701) (lf 9445818463007429755056)) (node (lf 10994736874783114616866) (lf 125908377182403) (lf 55531981545509) (lf 9482770506747171700960)) (node (lf 11216124835161333678124) (lf 129207314768067) (lf 495455339820105770) (lf 3309887)))) (node (node (node (node (lf 145140367032329) (lf 3342685) (lf 145140367032329) (lf 145140367032329)) (lf 29140480991253) (lf 1062963875027697860) (lf 59930565189709)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 14564368581) (lf 140203907735727)) (node (node (lf 1026915284316102818) (lf 136355146301546) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 141300197744817) (lf 123710025195679) (lf 68726725247036)) (node (lf 7315365933) (lf 127007486189767) (lf 56631426072614) (lf 3244301))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (lf 4362543157) (lf 16040730831) (lf 132507057873069)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 52233044189259) (lf 62129856946225)) (node (lf 126455515504802) (lf 4765294659) (lf 53332622835744) (lf 141304358887615)) (node (lf 7449485359) (lf 114912455614601) (lf 132506789404873) (lf 3211553))) (node (node (node (lf 270357) (lf 1474612) (lf 270357) (lf 270357)) (lf 1531963) (lf 62128917192777) (lf 9298240007368015970476)) (node (node (lf 6644080675) (lf 128657088397396) (lf 6644080675) (lf 6644080675)) (lf 35738356244527) (lf 53332555816989) (lf 132507057856721)) (node (lf 128105521225897) (lf 46734412128323) (lf 7181475939) (lf 141304358904001)) (node (lf 16040583343) (lf 58829979639883) (lf 9150666052579048063144) (lf 3178801))) (node (node (node (lf 120407194820755) (lf 1638472) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1080987069898670284) (lf 69826438324303)) (node (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287591070) (lf 105181121517887267174711324) (lf 141303956185305)) (node (lf 102816082649251) (lf 125908377247941) (lf 55531914428452) (lf 9482770504547611443392)) (node (lf 132504104607919) (lf 1679437) (lf 495454789460115498) (lf 3227973)))) (node (node (node (node (lf 630813) (lf 3309923) (lf 630813) (lf 630813)) (lf 252230719546621972) (lf 6376005711) (lf 68727060930661)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 140202699612319) (lf 17181941948)) (node (lf 12684992683) (lf 126457663250626) (lf 128108608413863) (lf 3162383))) (node (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 8120639541) (lf 14966972615) (lf 139104127639757)) (node (node (lf 123705863954589) (lf 123158724870216) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 51683221266506) (lf 62129789829168)) (node (lf 252224121671548936) (lf 6644359235) (lf 123710025179297) (lf 140754603065534)) (node (lf 4228243495) (lf 128107132035269) (lf 128108608430249) (lf 3227941))) (node (node (node (lf 2214764553) (lf 116560312827956) (lf 2214764553) (lf 2214764553)) (lf 33539064487979) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 6644129827) (lf 139652204838996) (lf 6644129827) (lf 6644129827)) (lf 1432179870104240174) (lf 68725718605901) (lf 141303419314385)) (node (lf 8560118005452542083208) (lf 55530505183301) (lf 6913024067) (lf 141304224751809)) (node (lf 62125695688745) (lf 12175328519692063703115) (lf 9150666052578913616040) (lf 3162419))) (node (node (node (lf 981871590655615122) (lf 1867876) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 1745091) (lf 110620845065368920025317422)) (node (node (lf 10773348927599370608674) (lf 126459138850916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738356260897) (lf 53332690034767) (lf 140754200363224)) (node (lf 837765199746654370) (lf 1026937276964839618) (lf 128108474179749) (lf 3195139)) (node (lf 132504104607913) (lf 5436448837) (lf 131407411765419) (lf 3227975)))) (node (node (node (node (lf 1679517) (lf 3309933) (lf 1679517) (lf 1679517)) (lf 101716973625493) (lf 7449731147) (lf 68727060930605)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 95509714830349899919622172) (lf 136904298930389) (lf 9372026984762366017742)) (node (node (lf 1324114368627269666) (lf 139654889193596) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115288670369) (lf 1144037465621381278) (lf 69826438225983)) (node (lf 15906250925) (lf 40136872591368) (lf 1071984270166769830) (lf 3293455))) (node (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (lf 8120639529) (lf 1712209) (lf 132507057823917)) (node (node (lf 123156108132508) (lf 131954818023496) (lf 123156108132508) (lf 123156108132508)) (lf 139100905971885) (lf 14967070923) (lf 62129655382064)) (node (lf 92919941079177) (lf 13624713411) (lf 141302345375905) (lf 141304359002361)) (node (lf 11879702695) (lf 8560262142083443769540) (lf 136904835899593) (lf 3227943))) (node (node (node (lf 155035032059931) (lf 126455917625396) (lf 155035032059931) (lf 155035032059931)) (lf 279256166205636650) (lf 132505178595529) (lf 69826572574823)) (node (node (lf 93469629776035) (lf 128657491050586) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117051) (lf 53332555767837) (lf 9445818464107210014896)) (node (lf 58827831877675) (lf 11953940561512800755778) (lf 106993846205060452603936802) (lf 141303956250849)) (node (lf 62126769446957) (lf 129206375243971) (lf 61030211084331) (lf 3277117))) (node (node (node (lf 6241361947) (lf 2031736) (lf 6241361947) (lf 6241361947)) (lf 35738222026797) (lf 119860996096146) (lf 132507192090855)) (node (node (lf 99517413499043) (lf 138553766936676) (lf 99517413499043) (lf 99517413499043)) (lf 292768064666533920) (lf 69825498701903) (lf 1153058409375531192)) (node (lf 3020251173) (lf 56629748359235) (lf 127558718357668) (lf 3293443)) (node (lf 1080969475564863656) (lf 7315497029) (lf 129758144315562) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a25a4c40b08d52d1e2a68a7a961f0ae45874b458b8e2b0a5a1c0fd0af92d0634782e50e6d2cfe0f6868f0dc92cf6100886a9677131c1a383ea967315342a789028f2f20b43cb4b37867e0faa59ac73d0e6a0b7c3b84823905a208a599c20104252cc607089b4965f013c2954b2d8a56013c2434b2b8e7e1cd2594c7470ded2c9e0f086be964b00341d04b238d221cd2590c49907412c7e3a586fa963b1d8450b4b1b84921bf258cc54d162f185c53d4b158caa17ea589c0b10a612c463a086870e692c3e15782e8961b02c417f4b0b81620c02584c1230b392c1e2d3859c960b0e14581c44f07392c062dd8a2a95ff13e43904afd821216ac2bf4afb85a21c8a57cc38514492bde32f872095eb0014579c00908fd2bc62d5857a8f371e6c0134aef8b4a15ea576c27b0e112bae144870895d3185c3824ae78cae15542c54ae5859a1adc571c6550e6d0bde17b852a95c303bc4da4adf8c0615aa4e0c9c1004d2b7601e821695b7113c2944ad981de084a56bc5bf09492b560f0813895a702c42954ad183c21ada567c6550dc12b362868546959713d42944ac98cb21c82563c37b07852b162a786050ad92b0e12286f88eeb1dd43cb80268f17006c1e987fb0f152b060588a34957f193438d4abd8a9e15b255dc7410e252ae6334858a956f19645484ab5889e1afa559c6690b192ac61ab856a955f0d341be839e955b1d643894aab8c061c6a554c60d0e0d2a9e2a7860f06b615aa552c7530e252a8e39f87129543153c3bcc6050ad51dde3bc83530eed257605787cd92ba009a3c1c7cd07a61e0c4004a9f831606141814a9d889e1ad254dc5ef0bce0fd41e94a998072085254bc03d09112a563bc8776952708c4100827d04252a4627e8720951f00f410d4a8d8f16006a545c22b12d92a262798546950f00f42434a85859a09ec1944a83870a126a540c60d0e0929fe149870894fb181c3824a7b86b215aa53cc0270cee1e7c409882694ef057c0b184b9096e017453ac3d1079a2532393c2d10e4d1fee41687fa858f0cfc2028376858b0b1c00e82c48c871d6c3214a2988ce28a24efc2bd13bd29ce20584090af529c634581270b3929b65368a6f8c8a1c4a536c9f50e2529ae05d854494d31cd439c82e31351299e34586e494cb1c4c322864714c9190e38986430c8229960118a63857a1c5a530c23314bf003402c4a5d886a10a43724a5b871e166a52cc1ef05e1295e2d7859c94ab1b9c0e186dc94a7180c2bd4a5189ea14aa527c36d092d29360d0802294971a044cc46bb8c061aea524c1e10275291e01382d7148b1e7441287e4948704242de857c948311642074a3f8aaa24fa51ec1090b7a18a42be4a13882e284a4f2c24113c92046416881094770a8c1104a39848207dc19147a1804e1e0c3d04a378512098251ac44f0a5d28ce27a84b8946319cc3904a2f8c7a008a516c2b90e2d28ae1b6857a945318f43734a0f8c82283a513c65f144b15342c54a23870a28862a6858e943f153432f858c943b13f43924a1b8d361cd250cc1cb005d285e2d686f6942b13fc2978a1388321c82508c2430df5283e3218022941b171437b45938cd2164a3d3c82d0f4d282e2e589da941302941774a078e4a10943914a05804e01843cc87a9905e1ea2501c6171369280624d84230e4127fe332872093fb142c1f284c693f70abc13949f986de008a4fbc2830e1127d6323802293e716d44f8c2470df127be343873693db1d8c37b49eb84861be24f4c2df1275279e27c872493cb07dc19649e384fa097a4f0c2b30e35277e15d802293bb1d5c37d49db848a1bf24ecc65f0e45275e266870887070e0c2c549d58a9a15ba4e9c49f0ded1efe41587be93a31d1438949cf8b760db41e449cd8b4e1bda4e5c6310e29272625086f6938f0e2424d84250b15271612189c38ec21be24e0c79b0fef20ac3fb49bf8a020e2424d49bd8ebe1bda4ddc3890aaa19ac2c549b984020a2410949b786b215ba4dac54d0ad926ce11389b1856e0ad401149af86620fc41e9835f0ff620b43f549ad8afe15f4206863f004526ae2bf857d081a0dc24d4c4391335269e0ba8600934b153c30285e69347048c2da85a0934319fc300499f8a9e18342f2499d8c1a24da4cdc1cf005d26663a38734932f153c2f74995880e06640114993822a037a4c8c96b131f05bc13c498d8cae23aa4c5c4070e252626038802e930f0b9c172802e930b1a344c1c7410e69260601e885a926b24d4001497f806e121a4bec0e10b0125ee06280a692f30dec21e497786a615aa4bac3590909252e074894a92e7145c4b8c515005d1dde3bb800292df16042bd85c1021925b601e82149297000c078894a92d711f44b4c47b0015259e159893c92cb0acc158802292c717ec30081a5080e008a4b0c69912bf1a5c017495d8f32256e00d89598ef21e324abc1cd005d255632b858c92a71dd43b9800292a30f9c2ff494f807e2536001894b80361dcc416878a9293000c401882d0ee5251e01384511287250c3cb49458e7e1cda4a1c82d100525061bd849a927f0e142c5493d8c7218dc011493b854609ca49cc617126f0a4c3834935804e1ddc417879892671e640134931867e17e2497c0fb044924ae4958922925b08c4436492b924a0424494c86d124f08ec419492584560884491c86d0462213a490c08f0045) (q (ReplayFast.packedGroup 6 0x322e0f086bc9913243422788bc990f1fec5464c85887e14a2641c8cf1592234253bca7704bd32061a480e10afd31fe094800901b226aa63ec6310e2531ee2dc857c98f3078411682fc98ef15543754c7588720e4a639c6550e4131c631d871298df169c2cd4c5f8c86229a12acc1d04aa239447988671096247c42cc20118bd095612a886910b621646378c5310a531be61988610c86218c32c8afe84ab09544414c4f8006254c3fc838b15b6133c2658c4f01d62a32634c337084631a2636c55512160cdc2d285a9123223141c08adb089e133c2658c690d6a1af43058c6b83ae1f32634c55d0cba24d212ac833183a095461c4c678c7615ea632c60b12b50956439872505a20b543908255114630cc476855b0aba19bc49a4c6385a22f0e13e8bc298c3075c35e4c5f8dd6095624d87250e42108c19b82d50f360954071877a98bb15b4499860f12b5316e1438c5985aa1f3262bc5ad0df10646076827f03b6057c0c84c558e4a0b4441b8c33108a190c564884698a70b4450e4c518e4a220a613c233184e2cca12ac2d50e42108c3ba8255189f133c2658a8d050a313a12ac4b904aa313e1198b32989b16cc37b4c4b85aa1c8421189c1071531264ef8714988f1634622c119022e24d2621c54d0a9e22443488892988313d44394c3f86be30f600187f2987715342a788cd0d22233a61cc2010dd530de61988ce984b309402f407b80f6017a0c8c611032130d62a68553083530ce3898717057a24f2618c27b0e2d30be2648a868837106c1c580030ff130b626d835b090930ae3bd87fe985315343754c27850a2532612c7a91265308e49987db07a93086610823b046220c2610c837046a214a60fc833046a213a417c27d105d307660e84fd0a06236260ec8f509ea239a60dc42d086e0f1a60cc28305f9305e0ba8a2e982b23c448a852b0a5202b4609c44d088e1f32608c3b507721b82607c047056e088a606c23f1065302e43d860d10ed302611f800d0275301e47a84cd11cd3016325802318070dbc2c04c018392073406f4bff824e168a5fec175175217ea5fdcba90bf12fe601684330c0220940bb4bf78b5e166a5fac437072d2ace2aa8ab297e721ac5f8cb630e492f9e5f38bef922618344804bed90fa2b2443d4beb922624644858be98cae17925f3c91317c624025f2cb390c1a15aa5f1c54f0ad52f665ec890d0c1a23ea592c44f1649147621d86a70052147a28cc51d005614625f0c6c70d9a17e25efc36907812f761b083c0931b26344764bdb847220ca5ecc6070c2e23e25ebc877178a213a409c8130e0a1c1c144885b099a21625eac1fb033e2f4e0c985fa95b3001456c4bd195d61c1430b885c979f16742d183b10bad2f362fc88250ca52f2e2fd85811033036c40c4bc581de26e256cc04514db089411181a1021d204e4098704911712842d986fc905f08041168ad8905b1284415c5bf0df920962fc81990c0120760588239060520660ca810c902f24c41b783e90bf1204e44684cd1115202e07689b48ffb1d7453647e9837a2f1200dc7e90035000e3f480028f871fa43e147898fd21e22013c813004d1dfe409877e8f2320943c84781904a1e023bec8250ef91fc641287f08ef720ac3bd47b790561eda3d1c82b0f451e1e41587868f3f20bc3cf47e1905e20723eec82f10151f6e41787fc8f8f20bc3e347b5905e1ed23cec82d0f391f6641687e08f8b20b43e247bb905a1eea2afc8190abd1f5e40b855e840f1f6c103479f8fb2081a3cec7d7040d1e563ee8206804f1e7c01347918f3a009a00dc79500351e3e3c7801a8f031e4400d40038f02000a3bfc77f00051df63be80028ef71dec0014bc98cae28fa2c9c5550b250bb62d482ec93e317044f84b81832a2e025c2c757170928ee1218a3a96e709045b94b37880a2cda5e3c5c10df91dce2a685570ab2000c07a8773105a1eca5e2c19303f92f0e058822f05fd2f0601082ca977f0f942ff4bbd85521c5a5ddc4a90a812ee61f285f8976f10ec21686e4976b1b7c21786e697670f9434985f897630f9421e4b9d89e6150a3ccc11506f616823c6cba10cde009c3cc882f0f1a2e7430a861300352ebe31985f9080a15ea5d6c0a304e52eae2338546975318b43178022974f05b41384ba587b617e25d1c19902f12e862718b9f85361c225cec7070e0a0a6c14c84e100352e6e01c829b04292e660448214972f036c13847938036204c3c94b958a06126a5c9c6070e0d2e4626688c6971f14f43734b8d8dbe102c3724b8b813e0caa5c4c0bb06512e1e2a688ca948b2914013495983c6006c4ac87d08fdf20ac3f747ed905e1fb25c2c2a90e292e0e30288ce9703036c0884b7f81ba09c25bec4cd0e092dee348873c96f3118c2a14b778cd21c824a1c4531286009a5bac17504e12dce0848a3a96e3026c04680be96df02e403880a696db10fc1e04b6b8eca11a43724b6986d615ea517c27904e202444b1464b8c7e28ba324c6490042192a3cbc1e3004e1e5c3e747f5905a1fd25b3c56d0ae215441ae4b658e462d8e168886c96c3007c00e864c96bf13d442c42ed871e1682175c2ed00520baa5aec4e30e12020c2954b5b872610ac21c86e096b307240bc4b5789f22b4a5aac4fb0a5e2d4e20a849a96a3007c01082c2969f113c32b86070d692d361128221012e012a5a5c8930506) (ReplayFast.packedGroup 6 0x23bc564866511da356c6558cdf12b60fbc4ef803d042e03bc6b788e8940b20fc11a88c90402095401e8d5f1956085410b827b04fa03bc45188e90eb623bc2438d6f0e3623b430186590e461ad420b87d6918f080450247d79ab635ac1fc895a8423095464182110fae20f4617883a8faf1c9416882d50e4208cc3eb88d511a6231c44f875b195623443328a991ab6256c60984cb0a511f5e6178c1511c6137c26d87d6842313e441e88c70422238a641c255095a346c27e87250e420b541688c831096212441d88370eb6211c33289330f5232b411b828504022ccc690817f04c9320e39282d105aa1c841198d6d11aa234c44f8cab0eb623446418665153224cc4ad83ef08020ff44ef8d6f197a232a6b7c6310e3535b6119872505a20b5439084df09b61f5c48d88ad0eb624543328933192232b23ebc03d04661c9416a8721040232ac10b80ef01c6358c3c98a310cde1f5a5ccc287173135ae38f8d5b0d6a359e200895a842313fc6b182d50421346e100825509fa1c9416a82d11a36212c424883b106e08dc01e875b108e337c10a8529050a304a68dc72505a20b541198c1511aa234c44f8cab0eb6234454c8d1a982b08cc39282d105aa359c48d88ad0eb6324460a4d6981c6085a6b3cceb1ac535963188580953308041438a98842300f411982010422085a6b1c03d04660804655821701c634426b0c15d0bf5357e11a8cde9abb0a2c383818304bd31863338c609ab70b544994d599426108c1d04d578c46202a12ac255109d355639282d50e121c142948ceb05160fec3e64d3b880611aa69bc283161909564418d3704aa35541198d3a972313745c84d3b9a6e095469d8d55907e354e6a5883c9a7734ec43a4d5191b20a241008aeb04c212c43924d4f89a62baa409c2890402324465f88d905aa093c4098aeb080213644ad87931266207c2828d2d193e27fc3124d3b84aa34a66948ba11a761c926a6c4cd10e534a66948d4b899a2baa69bcd37110535260d681389a8f13ec4994d379a6e21d26a2c20105122bac38384011922350403f82609a8708041448aeb0e0e10046488b9b1a8313a469fc781101934f6144820115d61c1c5cc8d338802080414484e91012203c3d38d33003534de69b8a1c9a7713fc57584e11922256c499872304020a240da825e9a6f34dc4194c9b89c2326a69cc2d504020a245758ba10e0e2ccc270818d09fa256c3c08a8d0f261c8449987ad0f8a207c3c6866500c2189413280e902cd34de12a82331a5d34d62f181669a67060c6674d3188ea234a697c4ad1a532bac2708ba105aa08041448b33192234a4071895b0f26099449987cb09fe059c3c687209a5b2ccc6488d2b81c62532694cc911a4f1e043d680609a4b281c3ba8aeb09ca139c6488a8c9a470804144870704be1c8c30185df02ba19542fd88ec9a43337c0304a018a0e280268fc5071461334611a820105122bac3838cab1666337c20080e3151a1e3c3bd86eb0f4e1f142ad8cd09a3b13745754ceb89fe33aa1a7c775069e24ca12ac255109d346e60985289a332a341a989529a2f218c32f885e9a2b218432c88629a2700ec02c4777926632b43bb84849a231dd44998cad090e00ec1a7ca8d069e2a52684c423093530de2a985511529095612a8c3711e6342423a88c89a1320fc1008d09114609f4116896c9a1f19a44764d0d8f520182685c3fd0911342653288e901de1c4c6198603157a23b2683c8ef0cb223b261bcc37110134066568a8698ab03740bb4c37986e315442682331a0134165e188b09a032134100803d1a0222c413e82149a071dd40ed8a8c9a0329944808cff81de085a67ec359091133de0d781b902691f5e375848906661f5a108c72509fe1c8c66f80e3040233dc07580e301de080426d8cad0f2624cc37586710cea06d43eb833304be08442444cf799ee121467dc3330dd533de3be877b0f5a1e6c0308cf699f3299447e4cf7836a099a67ac7750f3624cc5468cad0ef60d3e1a7848499e70d242c04ceb942614a2502c261140a097a62acc5504662a4462a8ceb0e2e09ec5994cef86b215c2675c0ef19d603bc27e8cee99e3197c4534cef8e4a0b4445287130c6218ec4548ac9115533b64528ca70b72197c4554ceb8e26298c5328643127a33a647d865911f1339e35b86b503ae304a62ac4fd18a933960b585fa99c7137c670c03f090d337e100828719bb00fc10a4cdb813e0ca266cc00d0271335e31485d499ab179c1fa85ee992f15fc2bd80d9192d334e3d487c719a3059c667c06104c933363e38932999718a46624cc98c6a1602663c00d074533162d2857c9987186422686b498bb153c3388c5c998303bc5624cbf81de2cca65ec0ef0ae130de12a8c37110132ee48b865f121130de61b8cb988ea235a61bc475107613f461b4a05836a281261bcc371196299465bcca5113d30de077882f113e190c4688ac5186d32d624284b70e4a1c841f8841f18b132ce3388722996319fc2cd4caf91d6197c4774cad89be136c4ad4cab846a32461008c909953136c64d4ca7914a169c4534ca585a21c92651c62700362082650c44f0cb21ad264fc55b0dd51fae3ba87ea993b132c64dc4490a5132662bf857b192f068c0864c9594e611aa649c1e105f932461428c8f81d6084a646c13b0272032408f47f58fea1faa40ec1e11039))) (q (ReplayFast.packedGroup 6 0x21da3ebcd8d1195035639086650e4a0b5456489cb01aa22f2275cb2104aa13ac6d987d7122e370445747d78fae36cc6df8dc10e422b2432a865f1152229c6bd8c31114913ae59082011896371c275891b0a06238c23a8cf911a61fc6077823315b913ae12a84eb04aa08d410084f30732148c6d886eb0fe236e42a885531b791fc611a82010dd6337c28187f09b93196439147f1807a2a1c244833307fa0d7c27687f1101936c611a8a651b6230c44654db1893a15042318db09b8f245448b82350402140c470847514ca234447d8cbf04f61c6437586030aa2154c65e835b1b7937162288dc38036201a6decc9119be25326dcc35b0c3232f24e5c9cb057a1ff26d8c9df0e2d36361198a99192236346ad4d0b919600f45438d0b18b1157e001855e9b5f36bc618cc31197d36be61988f898971c941cc82010e42126c375833718952c8612a8daf1b7a06d66d881b51b66324454c8db91b6e2c8444e4db985a222740068dbb1b7106d66d98201122a22ac168827d19222a4c12f8a070e46038c0da802712662a543e58c9f02cd36c66d98dbf1b8236c44564dc185a236da6d8cca51b6222726dfcca5115536f63ae891b122e36d64618db5046a2c826ddca1308420e82590ca99001a32442838db90e46199c4998d5108962c826dcc71f18b2112c35a83ff198d36d64618917123636c6392872105aa199406ac933046a08040068d2101c61bac06a81369b5f09546d78db10fae1da26d9c235045a22b23ebcdb30fae1c8c32a86590cbe140c6da4db784fa324a6dac233040236d46db84751b72354c01e827d042e03bc4524db9913e20bc4654db7914220bc46d4db5840236d423a8db71aa609ec13e8d6f115136de4678d7b119936d646f8d7b11b91f5e11982d1115a32ac54c82d10a0e140c3eb88a1150e11d444f4db3922a08d4455827d197e23ec10082151aa600dc4688a4f893a293a6d8c75d1236245c275cdb3140e1c8c33382351532148c28187a11266203c6a88db107fa2a5c2754db3995608d454c85070fae36c628188e5150e11d446a4daf8e4a0b4439086551b5e22bc4568c2111562b2432f86651152229c6ad8d7b114a32ac65f82871b1b363462c4daf8eba22026c6c0ef0c3236326d6c5ad0df936ae6d18da9151a138430e87049b53138c6d3c28d0e1135de6bb8c9b0f9936965ae8c9b1519368e1458da18c3e1c1a6cfc1af037204e26cec18d0e0d366e14587069b330b543d08c5910520a2c33b8d978c2a1c1a6cac0550271364e11c8b0a9b23186c35b4d8f8ab2045c2c64d7b8c6216a46bd85fa989f1fb4627895a84ab09544274c4f81da2d9a613c5a914550956108825515d623d468e88d708ea301a12ac21104aa247c6138c4f11e9358e1c2839c8f0f1e1c3c74d35918a2a0c4854c4f8eae22c413e884d0ea6207448c4c2784222134100891d046a309c46b8c4f120203bc56e4c4f8422247c6138c4e9a5311341ff86b499e703846794ce78cba24ca627c21104aa23d4426891d189e235a636c55b0ef5313e2b08d5f1956080401e8d5304f609f424488b10eb6246454384db1ade1e3c48987ef0e361bac301855b06be113c35a865b0cba358a613ccd3042223d4426891d123e0954613875b189e22c2634c37d0935313e11a827d15a602c429782ff07f20b3c6a88b551265309e6698211109a247411a891911ea0804613890101de085c23a88e70402126c37585510aa615346274c27842223d448e884d046a246448f820104aa34a4613827b0e2225f41094c27842223d44268919123a08d4655891f1a6a2a6469482011ade244c64f849b18da1bac070855d184e31a43048ce698db126c3758c6d0afd34a61a4836d1a52231269ac47511cd035e06b8d349b1b30dc2b64d8b851208046a94d898a0e3162108c875042220ca6c1c57d0b0216fc1b84d53846625b2108c2111aa5334e23a8c1c842313f4108481383ba187c35b42119026084412a8cd30ec2361c39287210cca360a6c3cd4b11c136163c987ca99a712b410882550ec2204c390872510fa2b2433282331372038c648828904020b545d08cd31ab5360e16a8ba105122bac383877509c2187c5464d81889e197c35a4d7f866e0e2a6a9cb63143935461198a991922256a69ec27d18f134e6215846e9027204c4404d29889e331a409c81304aa08443ab8bc310d9204e12a821111021d5c5b142118422204c42482331a5134be314857a9a5323c44248d2f1a96238a691ca951ab5204e1088d29107e08d440984ad1a72232469182d519a1204e4098d509a73120411a84ad1a7934a611b82111a52354c2568d39143934a669482109a5f34bc50e4d7d903217fa6bdc8190af935e62d2863b0af935c62678d70989f013c5aa8c4e9aef113c56d80850a5d084610888749aeb112c30486b49ae7057412f4d7180ba12e2108c21110fd35b6006839e8423220410888329ad714bc1fc852a9ab300346ac4d21952a1bac42cc3370935084627e821108ea216268dc3cb0bf1216639282d104aa346c42c88a10eb62382625c5871895346e11a8a9919561c8439286ab159219943b782d51826356c294895b09960ff41f7840111be32f44ef8d6f11b5320e4ef8d6e982b023c0188048973324f438d4a0584022e62108c20104aa0844479883f11e2232411a8a050e4a1c8416888a30eb6) (q (ReplayFast.packedGroup 6 0x39ae54a8cd092db0a4c4b64e698b8e0922733c6fb0dee17041244e658ec2171437f4e638252168a730c66f0ee9397e50984509cbb188465e8e5b87fa1c1272cc2991b410a7e14f87df8f021f7a72bc4e50e0939561128305044d394e20f8e5186620f4a14ec7810fbe0a72727c5130e71393615182709c97070c0fd4e49846e25b2723c30101060bf2722c7430e69390e1fb83f90909020672082ff010a02042434e418116021c2434e3f8a0e27fa71ec50d0e7138ee3ae87169c730a243834e3781e20a3c1094e3582e617ea718ce310e0938ce2b384888907120c10b4e318dd6158c2424e2f88a602b42984abd81de2af2716c0ef0ad938ae288898494231d8c5084e298b36389e2d0868b025138962a8855312a507f60ab815b037e07f2711c65f0d6d38862a885531299387e2a386ef0a853876272894c9c3716cc1c94e1985be1d2c39c4e1789e61ce270ac5cb0df9384e07880e91c2300fc707c35b1a31383605082e89c17031405e8537013a1ce2704c4fd17e5381e0788abc9c0b18d431980229c07007c00e86509c0309ec1134dff868a10ac1cb4dfd870e0e2449a4dfb857e0b040114df98e260ac4159840d004537de23483c69beb0cf41cb4df38caa1b7a6f8c273032e09e20d8c1b101a205926f7c27304ee071c5d14ded821215f2627c451189e20126f5c29701560c0a6f4c7070e0a0a5c14a83f91b89379e2b68de58dd2084a275c7130e2e06942758023081615042a583151bc7027c05e44eb812a025c2754de18212377e31a8633044208946e3c097004536ee14c86230e0d36662a982030dd5348e2a6865f1a46162a6c5c3fd0116062c6a14d238cbe1c8421083850e46348c2a686170d6a1dd4401856b08420fdc27e84509a87256c6684d23836e287a690c69b0e7933462108932996b0d344a649558aaa2552648c5750aee103a4e7cddf1b9609544e78c911a461aac65a88fd04662f1265ac5231956334465a8d209a47093c38082c50eca21fc14487070c06080465582350a4625b469184690b761b7432a8cd10e4132466cc8ddf051208046a98c9110fd14162828a309923372c12a824f1bbe1c044e782c50a46348c00882891b96095438386031bc1273e4e78d8b1bbd273e6ef8dcb0d5609544e78c911a4132fe11a8cbe9a430a2410085230466379c24e8d429923080429182331922234c6558cd113721c840718d209923148c24e8d23192136ce33f859c992308cc54c8aeb051226e407087071922180c2008cc518b2347c4834d2384660a2416a8cab15d61c1c54c89b90c0610040708cc51a4600346d987211b760a245758707080232ac62c4db39ab21f32691c8bb18b2371c51849cf9bbe0b446e582551a4636cc45682d1051232fc452889f0a4600444e7889d1956378a691cd231b3337946ef4d43978a324410a88fd1172350c6688d989bcf32fc4654de584662f5a6f0c76508d216ec1e3854b0dce1b7421c80b91ba307bc0174d2384aa372c1198ddf059a148c4dc8c9101c2038c6f08de508ea374466282010dd6379c6a1850309360df41c08d229a8708cc6a14de7916a22ec2ab89bf1a45379611988d31166378e668872115d6350c6ac8dbe9bc30b342dd8dd10af9377e6e588810c862d8a6eec36f15dd376e3ac8c709bb314143904dd788ce152a6e8c7650c9602ec6e84dd584f61c626e9c1f50dc5273e23489ce9a43126c69084231ab5374619486d50a95373e3ac87169b9703544194d5182fe097a6a2ca07126505fe065817f02cd014e02982189a4b033c07a40d581aa09546a8887d1b9608cc69285231a89372e6c582331aa2372c43e4dcd8a0621ca6e5c2890a462bac3838da30c3a28146e3cd410a0a31626a2c5031a8935463928d5110f934966258d249abf185c35a4d3388961ad22efc25f0bbe1c8a668caeb05121c1c2008235140a0b5462c850519a234ca6a8c9ff1ab60a246a8861d0e0d32d616a8cab1abe33442698cb49b83139c2728c589b7f135c26c8c589b5f135c3e64d9995d6126c390808909ae0e141c08d9881ab03544194b2183b20bf23fec22f12d913ae3aa84970a96151421684090dee0edc23640d581aa09543fe84eb1b5e245c59088ae9b5f13cc12787551b7e36bc2518dc10e261c5c5a881a50586024404a84c70a8e10a42364dc18a062c844504dbf840222ac13e8daf093e354c4684daf8eaa13cc12785450e261c5c04a8cf9834a0b0a275c88110fa13ac67c84a30ec6141c1198daf0cb2312c66088b9126635d46a84dbd807a33f267cc76309e61c4c38b85410816277a3fec7fd19f136d61a18431072533e667c887c9a1715142a5842d08d933e64368b21845a37023fec0d504aa22045f6876318651f5e3908ac90cbe240a275c763036b298c3fe40d5906613ac0da84eb164221f406a8db51235035612a80d50fae13cc28188e319f211d45dd843f1866243c32c8c5b8c0a1ad2625c2d51863199c39149f58c8a27d23ebc2351956141c2818a651862312c32c87231aea316c23a87d71a1636c61ac8aa098b708d446d8c5b197d312e11a8a650a0630c46258c3311f236c44674d0b99be141c68547d78fae1c8a6d8ccbf06b209ec65e8d8d8c061c62625c4751866237a618c503046a080445a88b908ea03bc56e88b281ab095406a887e93970d541ce40d581aa1c8433287251b1a) (ReplayFast.packedGroup 6 0x29e280bc4690946150280ac1ab1bf9404e26e8ae8a023223c077883497af2f5c419500f845a20ca806c8950c2e223a581c3591605402680488cca01715342b5500990be23ac75588a69e0b218c782885e97232e4446484d311b1401e1d583af081d4016214840308dd400e0ae8600a0031a5c39a4fff8d321cda7fec1cf0d453fee30185f917b13fe6170802e9c0f2e4438247d985261f624e7c209139d035609880d49b971c746e54211841208425f2c5d917c91a863088e068d3f1a7c01686a08fb30a6c3ec49cf8262273a06ac71d01a93fde30b86b69b9708246e542118e3a084279fc54f1e7d25b6117896c991f08b46474ddd8c7a377220dc335083530d619c8c3497f310ec5fc4ab98aaa2ae20c1c6910b45035e0c180d698ab071462a4ef581b63bd27facbc311d5296e52d802e9fe713743844ff1821a16027f7c557070e162a7f6c00502062d327f5c1290b413fa61c28d6c9fcf1f844994fe58eae1c4a7f1c709031e110a7f0c55912a53f7e30a86130f993f76006823902753f6e22786570d693f662c8855718893f5e1a383e89fab13745434049800a01224ffc4ff13fd3f4e2dc89c49fa313fc5184fcf873a14945414fcd848208827e5c5a70df93f2606d810e8fbf0abc38d42a18fbe0a827e3cc130d7d3f160ba85fa9f870bfc18181ad03c93f06340874f1f7f0b7c39b4fbd8cc21e5c35f4fbb868a0e5a7dcc745145930f661e835c9f6f001406c8b4c9053154c064856c8cfb20a433e4fb58c0a1ada52bc68714ad3ece3f382d69f6319d439181b71f413ebe070856c9f5b125c7d5c47706e53ea626e87049f4f13f424d4fa58312063c1814fa388020fec2984fa18a9a16327cfc60d0a9e2aa47cec56d04f63e6e07082209f33186c5464f978cb22b427cac15b02b203640884f938c561c4a7c8c08505fd3e3e2818a829f1b136426b895a9f1719547c4c2cd0e453e1e14b8f8589ce1c221aac4e506aa1212780c1d91e013e0e30f81df0d6d3e061e586030bf13dfe2d386f89efb0bbc06e8278902b1e8440a85089b430a546d04d09884a34227bdc103044d2926006823914913de602f833109753dde3828f758692294a7b9c2830e0d3dc602582269edf105c21286b49c6738cc56e4f6d88fa012a572cae505f93dae0f083029ed31acc2974f678eb628b27b2c18905f93d8e3a187169ec3180c357871b04f60bf27afc62b15593d7603982769eb718342b645dd896e17743904f5997ea0f0a7abc4d314f93d5626e8a7c9ea708dc5994f5196fe04a26b4c2031ad1081e3be82069e9f0d242bd4f4d8cea1f327a5c3c71bea0f227a4c0271e8f1f0408e4f45850621aa7a1c1f70dbd3d0615782709e7f18142f24f3d82ea17fa79ac2250442025c79a4f3b84423ce615582ad00453cde11282210afa15fc04b840d1e6b069401148298f4220a2799c4fd0e42126c211838a9e6305cc13881cf0bf530c60d68c309e5f16d44ed4f2d8e0a1c2430e828d15193cae12280109e531294793c01107853c961218f23950e213a612c4bd096e01fc6124f218e2e1c4c1598a0e9e3f24f416087169e3b11a424e85409e3704942ce4ab18c422ac264dc76119360c9c05a802299371d840fa83248fb30a2414c82d70fb22a32221cc9b0a5214ac22180830f993c6617187389e2f1d1478ac69d05c21cda789c74b13e531ae35a88130d6e35d42228c6a9e231c8c50381af12653c3e23487650a953c3600d88210c493c2e2b28de49e13011402380769dd7113426d8eea9e0f02bc26f852a9bff0f246ff83c4809b00cc0264f058cae2182781c22500662d32780c1df0f993406197849a8f0b00f40588ec100b234043c2800e9c27384c2434eff881a0dca77ec5030e413bee3ab8c329df310141f44ef7812201d277ac19502ed3bce04983289de3105c4994d9383c2364a777c223044e09140874eed8b961292775c4fd0a513ba63a187129dcf0a4c387494b86b60d4c4a54e6b836e39aa3cac0270f293b9605e85469dc7153476e8edb1dc23b8a76dc9b510163b6a771cc45126604d40c4895a9dc3046467b858c9dbf1d746194edd81da3b6e072894c9db312240778ed706a6085c10d86e91c8215b43bd818f0f1d3b5e0748203042d3b562e28ec29da7128c6264eb5807a3ad2768c5c70dfd3b3e2e389bc9d9b1a5471a4ecb8d221cda764c7410e6d3a2e402800d198e3a2c1cf4ec78a062b22762c6c50a8d3b0e25186f69d830a3c078821a9d7f0e14522c4f509350b6652282d89d7b076c07681349d770e141ac8d6c9d730a6c01c821a9d6f02e41954eb581de33fc37489b69d6719a43914eb1869a15442b74eaf88c21b72756c1d918253aae26e8a7e9d53127c3a486fa9d4f140c3924ea58e821ce2751c4dd09093a863ab86f89d3f1a0c2fc4e9d8ab21dea74dc43b0bf13a6634b85150e793a5e39e86c70e713a5601e8e829d270e1c6224e918172150a746c1b71d193a3e06980c904253a360d582fc9d17105422a4e8986962532359c6b306053a1e15782269d0b134c3844e8389a6121a50bc75f142d3a060f0844f0d79323e1478c8e9cff0a3c1098e7d830a0bf273dc5b10b3939e63db80f49cef073c1774e7582e60b9413c4d2b85260bf2075c0eb1a5533761488cdc9ce7141c1c0849a9ce30e14541839d09e610fc2a04e6f89e61cd2736c3530ef5)))) (q (q (ReplayFast.packedGroup 6 0xc448afd15f122e247c4888ab711e5457e89f915d0e4628744c6515d91ea3a8c46b515b9e7a1a7c21e512b8aee43bc0048371226e101479e84c70d3e09bc2ca80de862315042a1831122554566486884711f62af4431512388ea448a8abc8f9156e23a2891d0ef06920b1c79e91230a16454c8aac71b0e260aa43b75153a25e45048a8c485229f137443a5123869243bc163800906ea0ddc1dc8f3d081244cc263913104de1a7c2ca80df01c2448c2a0854306221da28a6ca911191452e27e88e8a25b13744745123a29644b48a59141090a1374891514b921a23ec8a4c54f0add450646588cf15422342891c8e9154223b2877c02d0012145489990ef224616fc2bb85a70b8204b423a80df06e209bc20284c6a24711d40048515226643bc16f802b06920ddc1638375003e102479e9131077216cc2e5872f224603044408bd90caa44fc56688cb187615aa566c48509ba2b3456888a2a27f234475188eea26744cc1ec9092a267131c135871aa1df11d489985770a2a00b489f8a1b21de170c09680df04de131c21a8734a1df15dc16f8009059a0dc42ea840508123cf4263826f04d6037c0a382212282151c054914321de451e48b88c312122f2448850ef90fe24ac8779145915622744538bc91151450e42f886310c22f2442a5141910221bc43e887b10f22d3c43a513f8aee145416f802d059a1cbc3b8913707720edc2d485c306d6150c09680a901be09a40b480230126089c427888110fe3084877886ca26f15dc0048371080a1024263843d04de0e5489ac59701bd44ce28a913504d644cc26351358a2a0b7c89a8a1b0b9e17341db84750772150489b8349058e3cf489ec84f225e2f6489dc9370e0a227c89cc4dd114544de07d82c7098e09bc110814701bd44d628a80090e5e44c4899c475058d44c623a837706ea10241d4843ca25f245c896c911154223fa7fbc6571fed44ae1ec8009225311d41bb85bf21261da2893c2b300454496287809d0a85448e0e7899b0a86150404e872f005e1a7c1f28f3ca2430ed488fc40906e144760c38d40a2370fe46a0511980d6025c13b51178c061c125fdc02307c22fea88ac5fb0c5a2ea4826cf392099444e0e582eea2230464887c66d0b19375e3b28dd6a21b07dc2d88158a2171b8c36e81bd032616f40fc502181f64082884c59b0b4616ac09451078b56441607e89aaa20716ac2ce510180ba2532649c23b192543fe0e58128a1fb0b1c1e150fb8e8242e287cc84b122e2c9447950f78f4e017a764c68f1d9143d61448b92a1e714447224e7b8d0e39ea878c3e70bf143be14982fea1db070437150eb8e2642dc6e7499b887602944cd4d138156344a874c6e50dba067c0fc50e78f6e1e3a872c6870e9e1cea871c3e702ed438604a80bca1bf133456942818502304a86ec2b7017d436e00883c6a1b31a5c39e50d7847e003409b50d5833607ea869c42b072539863388e609397390c4e54f1185c61cda17bc4fd09ba1c2417b8a1c9acf134c25d4d2b852634ac17f893714fe062478880851acd434611e8b0ca19f1804866c82518a9432e23e800aa1930ac45d350c7847a21b2862c23d1151378e2a58de30a81430e25085c516512b2e2648aca9d53090c754426784ce098c102828d05162532860c5b31d4142fe07e857ea17b18cc2d38c6f0b3a418c06e8600a17703ec11050b98e2e1c4c85bc6411bf531d62ce8c750b4142d608185809f1b095c2f34dbf98963e346df90b38cca37626dfcda31b7e1dd47964f8d9896368c503877512663e347964e4f8e9e42b4347868d005e0b8c72750b180220f02857c171005d42b639a8737014a14447fc50ab8b6e0e4a854c0ff057e089a853c0dd02f600b460090a58b4616742d48392a1471a7439b50a18aaa30e2601d0a1057e0b0460150a1a13627d438d509f8dae151284ec277014201da84dc047044d426615382a50045425e2d48a5aa12b16041b7909392ca1c6a848c7170e260acc4fa4c03804627d4601508f934e17ec4b381a5080e194a846c7411e41422e1268220a1131d6479050878d361cf421b85a29a4314446904f65831e3d9273ec18b1cf942160b48270a1071a0c342802ea103063c14e507f81e226d40c78212a0fb16bc344838f0b3d41ee5f888829eb7153c7ad50798342044283bc517005d323e54a895b0406323a83ac60d168d41ce0848ded0afe103479a4f278b663c9a838c93d0bf53b163618ec4959b134c26e883d159a20fa837c10904492eb60528baca0db073409441778bfe17e40e481769b23077c6c8506b838e05da834cf1f0e25419e0d18022a0cb13f457b4ed1848e1d84768506388620d0c1f4506180120f8c0bc505f8b6a167282ec0fd1801416e34e873ca0b3024c05e50578b4a167282ac2cd1d4d414e2698704a0a30d641ce504f8b521672826c06b04ed412e3348860a0931d947a1504785063a12822c0f3023a1eec3d95043852a077c17e4d859b0a06c2820c4a7077d40fe02f84baa07b144481dc68d0e6940e62e486e6a06f153c375503585c63fe2819c603087e1b72642cc850dc905360a68010a06310a469d502f817200ba816c3930b3540ae2368540a053348c43150278dbe40960c981f8a047026c05e50218246055a80fc4dd1501407607989530f65406e0d08270a03319a4512441f8e4a1c8425b81bb083e) (q (ReplayFast.packedGroup 6 0x214a906c88f13ee2292905c9b1044543b60e790eca4131d846e9477986221de2868c70911e643444575207805a0bc2902c48511951de63828778a4070d8c00552019e72089a8ffc5c50b661a9a8fec7750c3a2a328fcd1e723f20dc28fdc89b10d2080410a512581c244928fcc02102ed47de7518870a1eb225c48790f5123547d648788c122f2241a7f4c8bd108a3fa448145df9d66224410082890bbe38e28f6d1ed110547ce38484dd23e3233c5c988d0a3df244c48f88c51232242c5a788f4a3db213c6e5886aa3c3226c8f0891ea3d7247c48988d712323d5447a51e9851239261008e489a2b345443451e7880a0cfc1b850f5922a43d443251e59122197c44a51e3912e24746e58864a3c3244c48c90f510d1477e44c891f1b96219a8eec8c5109a3fa448550f9a1f2230a8edc8930c0e22528ecc9130c0e24628ebc8ab169e228a8eac20104fa09828e9c86310be215442d8b4f10c1474612a889aa39f22a475988a6a39b00b417451cb867e002a8e4d01110a1412e825885ea38f011400543a98752470a8e2c8951c72218a8e1c33d072547064888669121131e61498c78a37f01cc0054e638b6a398a8dec0e9129924b6496887e962f240446b8913118a247c48c854f162d0306060896aa3771d6c37151b99202244c5508918a31b00c48c651b7811a02f28dacfa911d146ce5ec8706a36300a4016851ea35f0edc2048378a35b007c01082c8a3570ea419e8374818311d406051a990da21ec8ca8832a33b07844524acd87262ffa188cbd9233a23fa060c311001203045668577130e469c0178071014a131c59b83e102ea0dc42fd85a90b761a9a8d3c1cb234705bc06f518185ce00ba566c0c1062200241a482c706ea0ea48c08acca33b24443028916a303029401782e523012b3679e82cd098e01c4137802f1432073c17280df17fe03845665199967244962b7887681830c448ce83b707720d2406085770b52170c1b585bf0b76466459b919f005e449405282cd23460bac8c49137234b1c943918b850cbe43ba8d1d19f005e0b8c09680df0bee1cd43b8871b1bf609ec42791a3152e234a8d1cb3d1842085401e8870a343225c7248888a33f073c0e385faa27f095443540c1862246741db83a900120d241bb82c72336007c8cc802f039e17e40608bff227d3fde426891f1202242c48988b1123207847fb513f81c20b34566513d8eca1b8a899d1331239448e7b988b0959b2ce42b79123120103060028075098e00bc0e081cf05c21cc428686e317fe0304389913d01f62ce43bc8b3917b244fc2b588f9119623dc32b8acca33b00241ba83710aee10148ccd1992337029405084c6a33300bc50c81c701bd46360478074a30f00740bd431188ea0c4251bc201146d46165e4889286230c44016802b00120d248c28577230e0f2c1ec83e5086a10a42198371077216a42e185bb05e246342a0875105d1465e4218891114e34f442f519583c2195c8c9c6070d6d46368c689d105d146462aa858ca31f22544558863178623ba8c6c12d11020ba406f815d02f6065c39a830b0442462c8c78ea311da4634475518f919e23348c6c5550c0e17b28c5c8d1152e218a8c3c311005a00ac8c382f0a313277c38d5187a30a15dc188802d005600240028515230601d400f801d06e20ea41db85a90b8610f434b817b22bd4616188802d005600240028377058e007c03a918305e144b689688caa3071454263518189e631461668c50a2ff00b401582eea2fb2ce48b0517b91f223dc45c9179870a2ae28b0c56f17ca21840778844862311d41885133921e3acc483513197ce247a891cb390e4615bc5f7c8f90cd223da586c74d0a810c461888009161a17142dc8374961b0c44166834917de16f4898912309e6142c89987df0c861c6c13d8725123a22c447a8c21161944ce1669132a26f457448f512386222fbc00485bb06e210142d285bd0aee00b489184c6a26316ec28a868d226d2fbe188802d00120ddc1638375003e00842048f3d0b5e17248bc91310a1610ec2608bef0226036c3ef8277054645ca5f7c4f3005a001416691610e363dc45f75175a2ea21a2898c00906220b1c8bc834906ea16bc2e48f3d16720b34263913104de19548bd80e10e4645da8bdc02d22bd45c68b88908a2f314543469130a2ef15bc4805175909a2404077856e97df2ce4440872517dd45ce0fc876b0dc545c647588cd1faa217a5f7c84d12022fbc7168868862311d4188516f848a42ea8b3c2450441406648c8905121a23ec8b19018a257247c27e88f2a1df13f44754b85923213f44774311862243bc5c285bf225613cc2df85a722cd45b68b1849aa2d7230c8b4ca831211459e16687251a69458e4828385117d4586134915ea24709bc8af4b85862243bc00482cd06920ddc16383750042102479e83a90b66172c8ad84f30a162ce48918779170a1f7c38d811304f609a406f811522c2458c8b388f9156623da8b3ca1f22cb2a844815163920a24343348728a2c32464426886918f222c2891c4f322452ce659c88f90aaa23da3bcc91712221de447f5123859a448a8afc12d01bd0c4623a90ef00560b341a48311086e10cc285843b1e7a45548af84f3059a13042d180dd222609dc15491339102448e392915c8623448c87782cd069244cc89583b907520edc2d4915b07ca) (ReplayFast.packedGroup 6 0xee4937854b012a0b240cb84bf0bfd3fce13d836d0b860dac4d8921504aa477c7f9888ca5d74ba4857800aa5d317ec4ab92169d23143c74852e789ba2bb296fd137234a4b241688899111a0bdc44452c9913e22bc75188a2a2ef240c45e8c899912358a2fbcc3b22ee1c4c7748abb0e36484c060847508fa17dc9648ef725c6145439683a925664b4c13d83490b860dac6fd92e5109e462c54b92dea5cb2234475885b214223b2971c73d252a131a964cc3b0aee030474c90a70bf212fc39e50a7a56e00ba2fbcc3b22ee3ba423e8abb01820d2428b90a700161cf45bd85f7259221f22fbc0290aee17da970c5571a59062635e81890d694b7e41d881d113d49c6464925b952e216a8bbcc3b0aee030493880290a2e4b648538b7b08ea11f439c873d001619548bb87510bee496a0b3c26504c206cc0b3525b987615dc1b885d523ce007c8d681310bfe131c7b8815d00b621fc921892b25be496c44c52dfa48621f492d888710a22244442893f25b70a4c7c187731bc945de0148c3b0aee1dc48bb85f78b860dac8af85f702d6131c0338022a2ef30ec1a485d523ce17fc263815d00b62c1496f924322ee4a0c96d52df84823fb2582c91711e6242458288c2a5bb0e142c852db911a3a8c44450a78a2e00a4015857708ea11f439e800b0d4616a42ca837101be008485352d98a2e030474b527188ea49c296bc29311094b5648788c1120e2f2448a52d390de21f4968c879179221ea967c6810e754b264378875089e4b22647cc8f12654b360468328a59721bc5418878a59321bc6b18878a4e330ec2bb80c124e2143423e873d256e4b1c2638435005d4b1e03a801f011a0dc41dc83b70a8545468a888cd150622ca95bcc0112d549c61a492509de7025c779517790ae3a8c42d4dc3a3ce4af40174c4384f622048f98874987745dc61d847508fa1c4c38d837706ea46bc163827b003e0ee495b802b0052370c93885f918861dbc35382b90b6e4686921825523422142621d2b7187611d416392710bfe11f4005815d0bf246bc1bb801f06ea0ee46e180c707de1c6c13d91ab22ee03041a48517255a274426385cf16a2016c09882091886099437492c89887223c4468889112a310c90d84df258d4b2643892c310fa21dc963c56f0ad6186c962d0e701e54b0e2448089090946768ce8840a56f11d41bb8021003e0b1c23e92710bf217fc95f8176a56700bc5ff800aa55709345365271a2ee0d2472fc87710f62a8443e4c3ba2ee03041a4927108ea11f41bb8375235e0b1c00f802107de0ee42fc85ff257a05dc95f8c3b1b87143c9554c3b80563bd40ae847d08ea370c2e786a70a2e1ce4263877100b6012c72f924325724acc95b912d18761534960c4dd11d5397e12082249b8719541cc84750d2244dc3908877170a220430b8ae90d6a15c438385251cbe022c0c58dc2a57f01d4857843b098d4a5e465929711a94af62fc81c90bfd4aee43c865f10f94ae646a8a9710cd4ade959912d0ad640343818264a56b03e406f52b3a5622f44574888ea56322545758862a55f185c71c52ad96f62ecc76585170e5a060c2fd81c5005d4aae2638543013601d2954c1050441408e3b490230a8d4a9e43c92a591024a8e43b92a19a4621f294fcd2311554a7671c885a8297088c0a58226a5371da46f15299a4a61c8294bc8d11a46233294ac435166d4a461128227235a0c5c18a854aa2ef45dc948929388ea3e4c1638be0a52345dc1a4847506ee0dd416380210bf217fc5f081770d021a0c857928d251f143c937528da26e1954945c721251313f443a528781723c3a942c289109d4a0e1448264a50342bc2fd527f82d617fa93ec4f324e549ee4588a91114549e68c68226a4eb030c04c525b84ca483c4405243967a213a8bbc34924b611d423e837706ea0b1c00f802107de16bc2e48b3924da190c38987592486131c2798bf3120223d4485884d11ae45dc24284df24ea3b72921c0750052002c0bd812d2486037a93bc8ed24c6287293ac387093549ce5f98882925b24b44275271869249b2937c3b9076e1502935d26b10ed49b643b888124d721ec6058be2a4d3223c16888a4a4cf226416888aea4cb19a457d526391260b44454525b81820d2423a8e9706ea143455d85af12e61a3c39b874f24b62202930c0ef10cd497e0f786e2961b1434586525ba4b62f9492ec8cb225a121292dcb4b24b3233c7f988eca4af48343848a811695494e929865f0cb2240a92ac905117e28fc4865253920a19a4486525190ea47dc440524f8486088a926c50b0879492e397843ca493071c0e081a6a48f181c4555141890a4502922c8a514fe2172921c0e12331490627e88eca47f3acc877523d849a088a5d8c5150d2e2ec291dc6810bf548e68cf816d0bf617fc1f286a6a46f3cf4005523590f6181c43e52339e7a25aa918ca7d115548be4878849120e24548ca88aca45b195c568522b94fa21ea914c2e3005d29963ab8a64a44f21346a98868a2c7181c8b151dba44e476c382521f919e487c46b522795d648964318a7d10c147868f0921b1b96121442b4e5580963952911c03d0919488624288d4a43f3acc46652078056481a90ec1cf0e69486e2428888a4330c241858548a42f037c00552159112235c6e58856a4271d145324bbf82d62efc017521188f2002a907c2890506))) (q (q (ReplayFast.packedGroup 6 0x17141bb834900420b1c8d6824326664664110533384f64ccc99fc311267b1c1c440533384864af42ff847d1dea2d328d6c021003e46b4999919981c2043c06d85ff23313fce23a8ff2a66b20cc69e886c9fe74cd403785bf0b4e16e49968fe51fe6220c99dc86b2673494c5b251eda65a47b299ac47526694cde44192531b854cd60378577265a360c00f85c10b7215dc99a91ed0aee090c7b68224a66b007c2e085b9235a47b4999c47d1ee14cb69968aa300dd2f464358bd111f6211c5e28862a66323dc42188a7105e217a996c475265946a68d48878a65b0d24996848510e14cbe96088cca65b03040378e3d26532204993d14f10e14b5e48b84dd11dd4b0696089089c7b1d2471e51a1890a227a7e7c8b711d628fc4764c3b8e121eee90792d710a117de38487051696181c071c89513ee22aa037cc3b0bee01bc389871b23423f3c2d285ab01c61dbc15c91d104aa4c2c9848ab71119038e61d8fcf0b5616942fb91a100de1c4c38d80e304f61c043ae87bb06de37ec441932710fd1eee2d585a504f60d241b883ef10fe148c2c284ad0f764ca444988952657196497a5329895a161429187bb265222ac44f84851c7e312c3ba92c3101213b2994c2d11066324c43e47bb9136246446b884d118a22c411d81e1090a4b0c276880919261eec16791e3801a32327e7c5f7234230ec03787130e36038c8f18fcf06de37ec4ef876f0b7a474412a93259126221c8bc88909f9f038c1a492d30c863f3c91fd27724ca4c9491f8887262a2242992c8a7262a227291fc2d1247e32927e7c90b118a23d446b8485070a3f3a8f1c5f7234230ec03787130e36038c3ac92d2a34321fc8f18c3b0b5616942fb806f0e261c6c071827b264a1dbc8c482b906de4682992c71b04f61c4c3ae932506de37ec4419327a61621ac6e5885310620b446495325a3ce17e4991c6552643220c97acb6510d5478e61d85f700de1c4c38d80e323c616f497a531f8cbe2bea98ec93f0b223d1e01385591e8d4c6e2798bf0a63332944fe872080a301441cf51e38e261c6c07185d517c211d48f340e384f60d241dc83b706da16a42e1836b0b7637ec4ef876f23c64854071930b2632197c97f9196a6330b245ceca9710a10b266e58afb10a5038e610889b1232242c4268869116234f459981e1059e038c1818dfd01522e7424d406f8bee30ec1a482c900de16ec2d285bd11063fa443c931795720e14437526591d6223493288a2a62b13f454153138a161502986c88705a22272948c085060501d6263847d00e9496639091e10cd224244668ea311d5478648888ed1d46233a8c6d25912211d9e39292630cd24bfa037c06f059217dc3b38c3a988747cc5c988ee8ecf11d49869313261a479c2bb8349110647843b38bed09e6131c8c68c43044d478644192df069215dc986888306e210248f384c7231a4a4490a91df23c24c24985927f0c0e139c32c888718d620d2948c4a925214c4e2d592d2a623221449b8850a61f13cc5f9530d8b52220c929872110fa21e443d849915cd4c2e44a8dcb10c544763038b9314fa196435b86b501160fe488e53099126372c4304767a42a477c8f0825509ba2232037cc3b0ece16f42d285f7059216ec2bb847500dd2cde4418b6310d501be0158b3700520d241b8802102f604b406f800b00de131c279850f226e4c1e3908879260b19a443d53039132223426e8888a60312a42a152ff91220b444534767859217dc61d80c108ea1d9a97bd28917d94ba644d891f116247647b9527b8c0e3dca3b3c7670b563a462e192d28ecf00ac59b8e9106e2102493d92f723d61d9c96fc4f317d91d9e2638767005200840fd809b18860ca293dc7691d3647ac9398b8524ee19646e14e9186920ee41db85a924f63a44966d137251f494c945527b86921da494792de859311d416451f98a760ca28a8d10b0bf5370e93d8afb152222325dfc6c90a8d0b2661d82c90b4a16ec2fb834923ce0dc48fc85f90bfe2f842048683215e3a6c89b888125124542164c5f7187603041648bbf0b5216ac5d984751b854b1e34a802ea4ff372c4274dc38692479c1b891f91b8617e493f84090caa392c96392f70ece0ca404f809b098d4b1e3b48e9b226e4b24937cafb10d53a6e28784c70136151a5dfc5f725ea0b242fb8c3b0aee03042e1836b24de4b1c3b392ff08fa25ac974802d07ca3a6c5df85f90bfe4afc26381fb25994bfe01580290d4e2f5419480b500464bf6672896aa5f74aec39052c7a4de0edc1dc8e9118760db42bb847d12d64ba41f2850b258e131a937cc3b06da17dc1a4926f25bd4ba685792e8a4df17dc3b4927d24dd4be685780de9d370f9474d52ed85a24a3627e888c99e321a411888b093fb33c445542c98bee30ec16489fd0b5216ac976928d06de26c489f528d8692479c94685f8a5db2ecc97c848106de26c48ef91e3183e09ec38492430a4612b49768089042a213a97cc3711b86102497bc4a91d2127f62fb89fd25eb11d47f952f389e64bc697792bb11054bbe3908882a5db1c1c38484011a82187c43e4ff3a3ce0dc48fc85f90bfe4af400f8005257e00ac35349fd859217dc61d83b9076e3fcc74889fca5d715646fe49fd8aee11f477b89fd25d50b2661d91ad059216a497642c9a35a0b24976c47506e10b262fb876918760d241b692df076e) (ReplayFast.packedGroup 6 0xddc01091ab058e46bc1ba806f057e16bc2db8113157a1c6c1db915525b211f400585971a412af618e847506ee008415f83750b6e044c2d783ef23560b1c8d7847d00de03041a49177246e11f4005926d1a4211d48a98311210a23fc4258867157a2442842c41108ea12b4285908504e205748b15177863a0ede15f847506ee00841ba85b7022646ac163847d00de030495683b70015263e636879a863b0c741dc898e98d71d945dd498f88ea12a21d4ca3f10dd0c7623e800b057e0c744c784750b520dc420483ef23ce16ac2d2857708fa01bc0608349095a3cf41db8c6b25b20ea4208850b210a09c40ae92b922c7458c4678a9710c1458e8c591351a2a196454b88d6a26b2e4c53e860701161adc2f385eb030e156c3c54c6b88ea47848f58c6b0cb22344843848498d71c845c284fd11e622dc464883f14fa181c2738c6aa10f4b5c4685085a10a131c21e826d226942162ca843b01be09b426343b7a5c60edc5bf90871fe5263e23e800b00de1c6c23a85a906e210248f385a50aee11f40608f3d076e455496c83a90b2f142c263826d01be165c2ca924c876f4b2413c80df0982165439e431d8aee0c741db898f12d601bc23a91e725b20dc42048021003e0e5415f80c1210a44dc16587651776142c9a05137a5b209cc5bf84c11fe61504363924ca10b11d48f3806f1e7a4b6415f83710812008400f83950182175409892590a1649342a0915b0caa1d44165914304e2057496a9147210a243445e8903115224fc11892daa10b4214453890522530a4c5c950858aaa162c8b185e6931f11f40058475057e0edc18e91e700de0d2479e898f235a44dc8b891e11f9f19a45488fce931f4784582898f119a23445e488b2931f121475192d725822f2445b43b788ea0c741b88409072a479c2bb847d00de0edc8448ee925b2175491b869f249a496400543b788fa002c23a806f0e360c748f3857706923cf41db8abb0b7a263c59ac4f32595263e263826d23fe47721dbc47523ce01bc79e871b057e03041a49155259209e406f84c1022a1cf432a9271228645dc8c88a9711990c7623a806f06d6424c15f806f01820dac2dd831d08fa002c1a483b722e2263c79e92cc931f0d2489b83cb098a4a541398279182e09ec0ae9253231a15542f743b7876e12fc2608f3d04e64b2413c43b78e722cd43b89295098e01ac01182a521090c7623e800b0b760dac2e183b70aee0afc03780c1245e0c74285850f131d0c761db806f0182150c2a09129063a02ec9a3522f8a1a150c39c873d01521d4432a92951e7a131c035802302d209c406f827b022a48bc484891712aa2442917d22f18423dac5c9919112093dae48688a91ed6211294ad295098a4d2e0ba8278857f11d415f534984f6302c3835347a10a008a15fc2bf07720dd42bb847d268e1bd45a65347857e0ee42545345923e2424488917911851de6188856b0ef14d0e43a84dd119d1de659c88ff225a1de2971c0710a2e4b8a936c02b005201c4352827906e703742d142bf86e601bc06082bf0fbe0d2423e800b1e7a49b29a0c02f1fe630040df86e2a66715bc92ed25d11fd4cb67d887cca5b301c428784c6a4b33fcc090802ea14f1d4405e437380de030415f847d0fbe15dc1b985b90b4e17042df8d83003e10247b890a724b248dc94791eea4b34afc4b592c924b2037a964c26d02de4b8c8c19076a4b304b406e8c0104f2130439e51a3920a233448192c114f9429e23e9237072a38f434f924d214e143c72f81151fe625aa853c47d098e09b472f8115242d397e43d887912aa21f23cac91f1216246442688b11226476491643738aee01bc06082bf08fa1f7c1b98cc50b520dc400f840923961e548539233057e16a41b8847d0aee007c8e5879523d64b7c72f514d8cb221f272fc5a923d611f42bb8371003e10241a484c712d601c48f083a9234610f42cb80df04da089c01b8e5f091219648a651a38b2a037c1368f70875315dc1d450a78aee33143b4847d0a823a6c28583a9875234827f9d1a3005d348685392b28f2b1e543b887370e72428c34d90768f2b143469084c720b626221b9c57700de030415f847d0fbe0d241b985bb06e2007c8e591ad1fe64afc104824f226e4964877896b018e4b248f08ab91d66155421082d30f2a1baa95fc47d246d3fce03780c1057e0dcc23e85770b760dc400f84091fe6142c287898f00154a6e26082789fe711f48e58ff2a3ff21ec8ff811501be25aa8ffcab310f1472e1518f70a35b4b6403780c112d63a5c28a898f8982263c0174c438d022fea1b9c06f0fbe15dc06082bf08fa0d241b985d506e22dcc00f84091ee209ec621929b246e47ac8a39259170a2e4c8f051998bf24af43534c4380de030415f847d0fbe0dcc2bb8371003e3dc413d84090692466491b91e118862c128ccc0c1057e17545b9850d1fe7131c2a180710179397e24488d086e715dc1b58f39240209cc035804a857f10141638f390aee09c4139920100e624840b491ca80df01bc9968ff323321c4c38d87550eae0afc5a883730b9644fa15fc47523323fcc037871b058237ec20282bf0e261d4c996834906ea46b472f51ed84aa4c24985888f106a3304428519988ea46628d6d2bd0bf205dc2ff847d23fe00ac95f5199a33201bc7f983750b9617148f6519980de3fcc1ba85b30b96)) (q (ReplayFast.packedGroup 6 0x204c2c68d8581160fcc6c253579226242c48c86570aaa476453e8b931cb22fac2f3808b07e61e4c3e581b112a90c6618c806f25c50c6618c85c31a264b4a9aac87d172621ea18ccd13269a175403783190b022064551858110324d3413c827100d6130c9499099081e10b423191b1005d4d4e0ae82708633344c9a6806f063201c42c0881904f14d369298f8886334d446899353103209c413c80912526008c23a827b021a036440c85d50d3e4d3401781d106360c641de925326aa44ac39053558e1247cc8438b9311d94d36037934ca6a7206492981a11f1209c29a8c06f0b014d3622b83d9081d0ef62a383bd0a89402680489089a27344c4415271903249c40864bfb97f60f84364840e9a2701bc9718d1324be3a7c2de806f269a16029a7c65519c94d3640c85fb0caa1c8c1668b04a4bf1a1471a501ba036043274fc3e51d3d344e68985bb118a242c8fa925ea68f242c8fac4f31505344e92f85bb0b7a344c8fa518d85b64632689c4751a0713cc1278fe30a16143c9a08909108622ec466802f035228041aa87250f221f943cd87bf047e003416b8c8d1a26340a9a0c7210cd24cce54188bca6274a543908725226e242445d88cd10be06ec33783552626139c3e68d978532365a989c4870e1200fc14c87cca52b1c8433491369fc71c843928fe3037619bc3348909117623344758b5d1f5232a494a530585321c227f1c7250e4206ec48888bd119e23b426e8fe31f511e3639086710f19497e23a85bb00de497c7e792e38b024b6e081896a9f9f4d147e788d711ea3f544344fcfa2e23f3c47684fd226d473e61091cea59b09cc13b81c702f1497e23e85bb0b7a4b34635846708c22cec035802324be042c8e552d59ba6008a966c47d0b7616f40378fdf0b024b2623d92ad8206002a7efc883255a241c469891b121e22b4432913305a6347c7c38fdf126d4ab661091cf260e21e438f83a9875221ea94ac6150f99473e8e7872320964a547598d2b12114a566958910a5270684165528f80e624ea92fc76524be0b3416d82dd11061c8c32a8dd324f311840175271834209d2536c24314d9491e27e88c8a4372d8c44151a1a43627dc8d052258e121c1491292610526491a936c04b240149864308a7f1151497e3b281f52132092c1925233890a2332917c485119d47fe230924ca2a748040ca9152a3df0a0c44d51ed89fa2dda8f5c8cb1982215a8eec887150622428ebd1ed23a101be23d806e8fe31fc443351d38ebe3a6a8d4d1a910f932861888ca1122d46be21d86a4a35b142c2cb47f191aa212c3f888fe994324444618ca111e5468e1518243234546ae8d58be310c146ae5f18cbd1089468e13881bd0649464645e884510c23ad4467518d83de0ca28c5c4f31fd145de2369300a2eb3bdc93c509fa13e150a8b2cbed11051d9e3b38720a2c7215c077883aa2b72f9489b51539e7209c28a3ca83117144de45e8a83120544968bd8900a14f09ec99f50858e8e2d027f4c87911064c143904fe784da17fa72fcfe70c4d3226421866910892e06347874f24bd2c160178aa380e209e22cbc50f005d0ee68a48be30c1a34821dbc4370876168a0a0cff3024e00ba060c16901bd01be037847508fa0edc1639237076e11d40a083750b8a0c741dc80c10e261d549478882857f21f4660883281830d2423a8141076e0dd42e283b9225e11f418e800b06220afc1bb80210b96044c8d582c7235e01bc060859700e21de413945978b2e1de613d87068773050423a83b706ea171418e80c106922a8c71e8b3908ea1de21dbc475028201bc2df91e72466050423a85771b06102418e85bf072a479c2dc806f06920edc389873f0eaa432c1dc88bd1206322447643b9877201c426384f311062b248b643b99106494c43c872110fa13cc8ad8ff3022a25521dbc14108ea15dc6c18409063a16fc1ca91e70b7201bc15f80c112d60edc34f8475077247bc8a391a31cbe2c140388273098e09ec5c04e5f921a41944764b058b2e09ec23a9147234647bc5828b8189e62e4c8b64b05a2b63fcc08a8ab28b2f09cc5bf84c122b63fca1dcd2d9249a3fcc08a8e5e876f16fc2e085b90aee0d2471e83b70e962c147f491d30b720ee45c9887c877316fc2dc85610526329c8eb889c876f1ce439b851518021a8a18ec5a70b660dd20a0c47500de0afc1a4831d06ea0edc1dc814115764a4c2e49089167245d42cb885b157b412c548459788ea052654b8870828301bc23a831d058e11f491b83b7063a173c03783b908ea46ac16391af08fa0afc060800b0b2e455434f92d9249a49640178b81029205040e8459786920afc23e831d076e01bc1dc800b16721c6c23a82c701824b2413c84c10e7a19542cb912501bd165e08a8b39231616348b288f6877311d418e82c708fa01bc91b80c100de0c741db859708ea0ddc01082bf06ea172408983b9003e46ac16391af0692432c84292d91579421659c925d266645f4690d26110952af689b82cb0eca4c4c9a04597876e11d418e8375077246ac16391af08fa0afc03780c10692173c2cb800b246e1a7c8a992d9249a00bc92c816f024205240e8459788ea0b1c23e923708ea0ddc010801f06924b8c8658b3908ea165c92c85150e720c4455e856b24b92af685385428b2f11d40708b81266609c428682cb0ea215021dbc475063a) (ReplayFast.packedGroup 6 0xc6419c8de113ea0b0438b933b0eba4bda6f0d2530e360ae497a4ddf90fa20cc649886c9b83262418c8e9124a64b7c4354bcb8056143c59d431986720c644fa82b300d626243188fcf059a09ca4c4c3390ae618ec18c898917961604085810302ee35bc1f08dfa99ab13f49324bcb867218ec18c8ddb0c8616ec91f49898672376c31d83190b7a15cc4c482551122224c8f6888c931318ec2c089890e250ce619c88828fb3139c2728a8c86730ce443f43f9821237842c043398fb20ce45e585731b82170c1fc886a902715d46ef43f999aa220495d87230e4220cc43e887905aa204c6c78fd90e0e1c1435a8f6f051a0fe462c4fd990f221f4301861d0b02042c081817707c2008c03c878f1a861dec2ab858a99ab2204435925325323f3c43d887d10f248d42aa8b931ede33526e0c7d906722f2c2b985d525a621ac44081090b02180c7b98de1048227f45b24cbba46a22023f2c1871a851f6619c8bcb1fb246142e191df0fb211d490a91df261632ec16a8a011b461dd46e08f2c8fb3170c2b9930b1122197c41a8851046a1c8c68f8475242a1f9430187070e0a1adc27281d70fb11f9672c858101c2206475c85fb0bfe0f9435381a912661e444ad87e50c3a24dc16b4cbb8e4632ec1008d1692fb38e44dc860312f946165e585d50262461443e88791e8f21bc57b865f0a0e3d1a65dc7231a2e32ec912c2891c72180c58a5185867221aa7ecc33917963f627efc8871122461444a4fd990d62204942935497970ce42b98fdf0c522f2c7ec891f113616f4314857310d208041448581123a2134434823501c2084a7ecc5810216040c0bb8d0387ce432a5e5c57317963f7c31492e297970ce47ef86290b7a2f2c681891a9a1b1e8440392249a07219444b8201051221244e78b1584be1c8c0ae8b1497970ce47ef86290b7616f42b984ad26262f2c484884310be0a2457589cf046a340c3914bcb895a2f2c425883910620a2457582011a3e3d1c32a85fb02ba4c5c1328d5b00fe34327a3c3850e4624fc2c882d51e8d2f2e5e58fd8a62f0a24100825e9fb31c8c4e78fd910a94c4e4438891106a3f645e5c65517953f6668f83851fb224fa6a4c1191a914b7e3918833139e213a912c39f07420fdc22a4fdf910616ec7ef4cd585160a341298cd518b1487e422917910713f7e43c931710f515ce2b9806e9a07281c50288c68bbf21ac427887b0bbe273c419433986320ce43198e051fbe340a8e5c1e11c453f7e0358f392395340e18c83391c0a18cc6818fdf00d6487c441806b0ed24bec27984c7226a17c42fa8095145e0ef416691a49fbf01ac7ef921fa132472e23e847b04ee45c60ba800aa26b131c2fa82769fbf220c301876900d644d42f885f507ca11b497d84f308ea01ac5178277059a025439185471fbe45c432f9086a26b131c899c4f325f5408e32f88789fbf1c1448488c3122e36044794e55a046131a19cc3391a060c642ba8fdf0b8644d472a864f003e11f423a91ca9cab0a8c00e819922663d7423a8e54a26b44d4327801f080e102c44192df1106494c2639023251544d6155908a9f9f494c39143399a060c647e7860311064d34899864f07de220425692530e423f8c383827b0116141c138815d0672218c89a886086730a6443d85eb0bce0ce43c55133854a06641384fdf9a064b4a7e7c3191a063f3c2e186031102450c49b91449f9f180c1278fdf24a63f3c327801f080e102c23a872109e6131c8118721170a44ac35a92252276149442d4fcf833206947e74fdfa6b2247a7e7c883269a09c2681c3190aea18a42de85bb0c7e18f432586cd0d9e01ac7ef8fcf243e480449d8047059a220c6819132a43f11d4279931311053f3e0358fcf240224ec04982cd0a8e4d6c4414fcf88ea2eec7e74fe38e0a22027efc06b1fbe13cc9a38f3924024b345d68277008e05bc017850b1fc6487a9a3c4f30c064c1c48f88b1126e21a290fd34711893f7e03586cf0d9a180c23a8fdf1e7248041398093059a151c9a2870526b6487c26e88f49fbf11d47ef53639a262a0c9974d139a26230a804d00909364d7438483851a2722cc26e88b68db301bc2c092db00de16042de831910324d8c36c8d130e9a1d3c440847510da21c44278eab10e9344e08688191a260b9416f826b130e07e48c1868d08521b8a689c0d904f201ac038929326ca00bc28a8d12a6cb1a3c0f781d08db301bc36c82770dae01ac01184c5081d4d8e080896aa6c3261c138535f903209c281dc51520754d761c288c2a57f1a343714d138d1a1cea36cc27704e201ac17282df130e008c0fc868d08b61b8a18cc06f06321b642c0847b1a2635bc159802307c24afa689c1a11add26262de86c7103217ea36cc88300de160436c80fd12d51b6618c806f0b021f7c36c92530d3e175440c8d130202036438991550e361d7415981ff0046118c20783d91f122622689c5810fbe344a9abc2dd05b600ba36cc8830b7a01bc18c85810fbe2064844935702020364389871b0dae1b1c36c82b30046103c1ec8989059a4d6e39290ef1d6649024c4c27903a226229abc3190fbe01bc18c85810b7a344e08681a10e350c6618c8d1308f611f491b83e5098a25ac0ba934b0bf6467c35343199a260c6448f824f26ae21a4037858102124d6642689131216246432b855523b229f45c98beb0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc33a93590f99206e79c936e8a5b396c9ac8fb126d9096e79c82cd26dd075623a887903aa0b2412d85d30a5a206c43b49e192ca18ac38d481b8c5601bc89383990d563d7c40d89e110754dde805894b1369278641f854d0e4228c433a845309b6137c3f387cd04aa05f441a89e10045206e315806f10354dd61ff8ca2a6d310542c5481b903621c2893c62b26d11d6e3ad8c4888a714a43ba880308a60d6c1fd856a9037153431587010bb21aac40d93690fce213a864d36f2192449a3f3cdfb0e3514b6164887703aa14b4425854d0fce20ec39086730cea4d646a2537394623164392536987c2119420753659b523162296c52d0a9a07543f3c7210ce619d43f35173851a3162296d36903aa0b2412d85d307321aac9b5917311aa23249ac8e5b146224cc3ba88030a5945ce179876b0d561c849b28655004218b41f0846522e61b8c0de85fca6d3096c16485d308d236540ea93730d5621c49b2c2f30a9a176439293691aae4d929b9d36b26e3153451887e78fce1c929b7c27304e201ac9ad536985e64dac2a685d914621c946a29365a6d2206c4334d459cb649020eac25b03aa3d7c94441d5a6a60b2412d85d31a8a210c48481d521dd374e67b8723035a06dc09a41d589e6374c453823b03a9374e2348d950eca374c34191858d0a00bc717c0b90a8d3656316806f261507569ac88cd0a0e38bc8b081d505a60c0439181b91b2938be466835b09ca48ca6a2d3530592096c2e983990d56461441d884b1a8a20fc27f84dd1cb63ea47d8862312661dd44ad88031c5d351641d84690a9a13cc56f930b1a8a20dc3b28dd326ca19540be93550e4535167d88e5b1f0e35149acc623248f0a543835185a30a4d4c8959359248d4db627f893312b6138c14b87089a8b256c9aa8d44a30b0b242e993530a9a096c56f918511014dae08c86751f414da616692671e7209c45ba827302da043c4908226a44323541ad922126cf10042b55185a6b24612932d35524c9374e234876526ca18bc6e95365804602ec1de535b82da008a985c62d2409461672d8fb11aae461411f87230caa281c234893312b601e45d48f91113e1d946e9930a9f230a5c7c88708a30b153438f8d8f2309396e3108e5b20154d666ab9355140e15347d98fb122c14d562a68fb31f621c7c2c5842122c14d4e1648876a69b3d7c8a5530b804648161f0840e9f13232c8b084e5240a3e161ff87048bbf0a6c7c2425b8592177c12d8f8908ea4c2a9a3c4e10c421c1256fc34915be01ba296c95b08a6138c057852ca617211448188f916724c2c32188a9194a224c39282af059a3d044fd933b80d601cc7b89313832a3f22985c8cf122228c439287210cea355c7d992410fcf1bac24d80271bfa1f9c10282d6a5bf3ea426e8b5d1aaa420438452419f0e1f327c4c25b12060b2447c85df16723e244cb92409f1324444228475119e3ecc7d88d571f1249965039161926643ac4ad4f89919e355c7c490eb89ce39043844fb386b618842b54f89919e1c7c2c58d4306b61394917425b84b621e26c5ca8d1cc21c824cbc75921d51e0e20e8e5084b7177c1648b390cd21e0c12d8721132e190c41b8c5d8cd23e8455c8eb308420b4c01387c1023a034c375499790961e7e7ad8be515022aa455c8fb11b15096e59c866904123e843908ab91d66045c08c866919a2096c57d879e84b7108408c80270fce0b5c375825b188a0cd44cb4783859221043348b391f11177e1648b390d56177c380878311f2240c430884508ea233c40dc0ef046a15bc1a98e2d07fe3b8462e8673046a1dd440d8627002a3b8a62ec0ef0ade0d4c2c5858d0e42108462247838592177c59c87831086217c47b8e2d0c2211d4466864310be210c11a88f701de4cc444888a71f6619bc62e803f0522086a7d9c721211243ba3c1c5df0c861e0a7c4cab922223a4e6c78dfc9b832ae42108ab30d422a9c75981b71a86009c66f8fb28f070b2423a8ab31d6606dc33487211572308459c84ad1d261e0c418885319a2363c168879f8f3e1baa3c1c1b708421a843c1883b0eea009c5538a8d0f8200fc76b811c8f071a840db8421139e38b40778dc08bbf0b243c182f30bbe242447f89111096470443387211f4204647c48ab88bbf0b2423a85de9f133acc21089cf148d177e59c85df11f2218442288cf046a38b407786230c4245841a986eb04063ae44a64e93908228045598e931571177e2ef8f891086217c47b91cf81de3d6a7c4cb390cd23e2443b8aa90c1a09ec7ecd3530bcd3706668856f0c1e1f1c3ed832f03620f4c4cb4b63813646da3c1c2c9095a1e0a4c4c85f114e267447b4783a39e2ce443b930716c621ec43c888122c23ec47ad871f0c1a2acc55c8a8115520cbc1fe818b0192267c2f384210f06059219cc8910cd2224a164c2c911050c667ec8d6e85930ce42b989890632370431885810592241c48a88970cbe499407e810702ee0f848c492dea4cb225c9858edf24ca0952985c89725bf2bec45642c98ae60ce46e086310b0211ec164928581fa432a164c57306723704318858113120c641649265103217fc1f09188a4cb0ae46b742c981c218c438d827b03423f646108819021a17ec2ff80c70caa0f9435381a9059222444288de5230b37f42c54fd9834218c40818dfb07c205da6f0c88915f6227a6e0cdc11312) (q (ReplayFast.packedGroup 6 0x26dc7d9856b031a180c39087250caa19d4166924121e24a3c456425b8bb203e416481d50b921aac12d8453088619dc47f88cb058a223a33bc5d908a6153433b9185113119de2ec8677146232a4444885704020a2472d8aeb0f3e1c946ad8c590f8e022403f821901d2059a654c54d14620d644db8e5b14f61c943118ca92616214233bc8871166215472d879f0bbe4dca229c8bb11ee2334484885f1b76177c390872503760d5454688230cee108c20c9050888717248a385d90b921aac2a68443118623549c9886706b226dc078922308024e7a221c54d0b921aac2218e5b1f6228c42298d451192215c5ae936c9a8b28c472d854d06b226dc53d818d1a8a32a496f885a88a7114c45944438b9236547d88a310e421c94221865510e20b342a68359136e29ec0c686031a8a32a442981f721321d9489e8271065211840b9902e99531bac56fc20f0911110e45988551cb636ec2ef87cc84b7176407c82c903aa1724355825b0886242447f88c311aa4e4c44c854d146226dc0c68725059a499c6ad8cb70fc223cc65486268887096c07c82c903aa172472f8adf11762334448879f0e421c9416681bb25fe32dc96088eb08861c2272fc2090b9222e4465888f0e4a32941669269196e23a465492de996f36549124adf84b6082407c8e5f14622b7c72d8fb10e4a32dc46488890f3e4d9265bc7251cb6153453d86231a8a4b7c985888c95bf397c12d80f903aa365456f802300f228c439087250cea0b349129233196e2222919c54d1cb629ec3118c5924652b7e0be8a310e421c9433a82cd15be48cc652889f1cb64c2e62c8da789ce369a919c8891a8a221256fc1f315bd397e2a6825b041203e40ea85c9110e397c6ca8ca50e4a2274166922583ee09043b289b1064936562338d949cbf22cc68988b713ee3ecc96f4adf84820ad43b2832484b70b240ea85c915be230c46a88ff272624242a689b7031a176407c86ab14621c8412d867511e632a472f4adf83aa03e416485c9244a2b7c45d88cd06b21c94166881b0c5a01bc98592c12465489610488cb0e4a0b3440d83ef0c5a01bc98588e905ee4b7a56fc0f903aa48949c2887084b72b7c392930b04b54e162a68a31041226dc0708e5b15be29ec7d887250c460b346a2881b25be4c2c4518fcd85463f32912c1d501f21724459854d0d562b7c7d88a310e4a0b3440d930b08a7344c22988b6a36b18bc9c24ce595662ae475981b7084233441bf879b0fb61efc54d80d1023903e623a80f88f3f188c6cd40f981f20b240ea85c922f603e41648b3903aa17243cf89091222230c46a939315662ae47598359154e18448da479fa44a33943068a7b0f3e22ea672cfb3120622f47d889b719ca29ea912c8cd0f3e233a8f4c20504bd46d60db92c31a852eee3068379917a36f446740f989e607542e482c901f2180c36686cf06f211d447f88cb177646d21bcc0f90c5a2ea431786cf0d9a180c9c482c903aa172423a807909e60de45dd91e927261c1471c9302a3d348949d087070e0a0a2c68991e911d62d1c46451e989fe1374270932d119903e623a80f8858b47a442e40f9858a4e2407c90e309e60754164914b00de4c2c01190cb0b924e2a162c0f900de07542e48475058a489646a88c3121215344db9393031a0d642ec86ab244a23cc616939fa586328a912c8d5118624242a689b7031a1764355930b273a008c200807919450b169c480f921c607542e48131273e4e94162930308fa489427f8da909ba138446688571f624db2912c8eb11924e8c1008dbb26aa4892162c7090e0a063c16253a5a1c601bc985802308fa13cc005938ba7164d3a9cfc0f9271207549cf847d0b920824871813109fa4e8a9a7ce9f269d4e8e47588b71192002c2a68e5b06b2031c53d89b70c4603cc3dc92c30f254e864438889260622445a393a10e11438e00490e2a74318844438889111a22441ac852d091a021c840539f88fa13cc23d806f2616008c2e4800b273e1b1c3648bbaa73f3a7c2e49281271702dc254909ea69f00bc3429280a4cb1d944f24ce5831a499207cd3890592075407c88ff111e05f42ec86ab08ea232c672885d15d638e42ef84e51e19339623a888f08f64e7c67288a481f311d407c42c58e121c14310934f09fe0b14575828d265a217a9a7c88d15d6216a162c8512716224207cc2c52256075423d90cb03e603e413d92b5a64e1c228c2cc3910cd339623e8afb269e002a162d38903aa4ad423e84f308f607cc16287650016339474f86c923090b16162800b01f303e40b581a6a56b4ad49cfc105003a008412089b11eda08a295ac47b08fa002c0b58ce5256a195408a87231f424bfa911c8c311aa219c1ac9222a73b230c4ba88d4a73722444fb88a6a733221c4fb889ca71313cc16481d50b924e243018ba908ea01ac9ca9397a72623fa9cac6030e0e09ec89a53939212230c5a388d4a72301ac89a938f812a151a9c6c3e11e794e2e5d0932ca71311ec9c4817521954e262fd85ff0caa131439182cd04f14e1e82683e10bfd41368268022a617119c9855385855607cc0b68105034d4e0e6fd8716a1e3305c878800a9e9b2e845188f4d0e414e0679e8b7507c242629bfcd2b26fb0b4c920537b8ce60e242c541d583aa21fa9bcc8511c5a20d29b7d09926dd4db66dd87cca24f2b4c39084e309c2) (ReplayFast.packedGroup 6 0x2c54482885f1206181455086b50ada1c841fb841701d23cfc728833118552c569298e4922c239ac23a8b1524a634443028f3f0d6a0f2c21f840f2311344650f88ed119e08dc543803d1dae494c3eb8fcf13fe14940db81891a212c563b78dd5162939ae9298b850e413926929847522c21c6c13d8b150eba1c4a6e0c8cf1c92224a58acc5d144e287c11b8e8f162a2a5c1a987d71cd63f3a62ed25318ba23441798dc0a2c3218c43086050ada038423d847d134a287c005899382ba264a6e0c90d046e37043904b15913e4584467467380de335429682c901f21734339885f046e4a5458a918924ed4a568c28475119a2a5c8498891040230e42b38adca4ef23ac453876f18c61c644b288908ce701bc16480f90b9a19cc58ac3e1240a115c8cc4673859203e42e685cf026214b466a806f231219cc3b787128ce7153438d8b150cbe287c9bd8672962b2c54431524182da3d72911c1c501ba04ba58ac8ab230a259458a88949f5f229c118885e962b0b4413e820116293e6e38d82210c063eba66ac52d19aa0ae471d82c901f2173c12085cd07321c6c3018f9b0ada26d42a8890511d643bc4ff87211e66199c4e04cd58a5a0b2407c85cf0262488c3b790691672317438b82af24ee33543eb522388ea14b416480f92376494c91182af25e9488e9298b390e36180c5b0856d01c24bd47b8800500e637ba8ddc2c901f2173c2e6852d2376488c920928f81f625aa920d27309e648fe23d801f0fce0b041108227028e010c04792338016131c2fa80dea447007c3f382c1003a01ac864904d226a071c8d651bb927a01bc38d90691bf61c448c2c4632409317692989051156243462e8720a2c331745bb452d8a5a220a8a5c7070e0a062c04583fd1b4a3502899c7071f0e1bac14a878f019a1edc0794da58e0e1c140c584e7053a3694546512789c21f3288ccd2311dd14b69a988790a5a2202407c01b101e13b2339c7230dd606dc0698f488a5b11d4296867305e63ec49b8467381f23e8c72d8fb10ce61534391844326a919ce2a686730886458272ac17501bd14b607c82c91caa14b447d88f721e3197c8a587208a5b14b44828909114e23ac877861726b21c1439089ff09c2138c33387cc8a5b43c469188ab11de14b489350f1a2564bea72ac4751ca93e2657b88fa9cab03e489980f9059239547c4890511ee242442f8939114d3e2607c82c91f12395407c8fa30a9a4dec8788917115e219c32f8a271b321c8c3908387152a0b4c66850f18a9a348c72d8fb1088649044554e558a4603e416485cd0732395448288f7121223344538ae909ca185c4668a0126b237a435a866722c1395607c82c91f12395407c8fa321e2348c72d8fb1112a22ac3cf8afb0ce64582878c917115e4c7c44c4e5581f20b2472a8f8991f623fc452865f14023e0c39182d31f1139562a682c901f2173c2e690f104f63ce415684631caa0f2c1f0831124a646cc2f28910a1e311f487883111f9e15b416680e104e601ac7b850f188fa11ec00580fb02ea3dc488c8226a0a3118c2a04fa391a2348c46a4f678fd60d7269dc6e31a7617f2772c62d2719397e08780db270d36961a98d8b8dd608144a94ce58e2e1b3438d4cdb8fbe1b3479040f981f2220a65bc1bd0dc52fee367938f141d2eae0528cda955b071c13948979756426236bc3d9081e1b0421e448da1320b6c194425b800a012a0eac241020a054207cc25b03aa1724164917b059207542e480f904b6123436b8475112222ec59c88cd06b2225c61c885f1ece48fa44bc997152e217a36bc25b0592075459c8131112e1b5c256866919ca2dda36bc89704b60b240ea85c901f211d459c8131119e26dc53d818d252a180c46787010d5612b455688ed196e1b5a44bc25b091a0b240ea85c901f222f45bb8b39112e221c4cb875b98722152246c87903aa172412d929501f20b240ea825b167211d42e481310d5612b45fd90890eb61c0447688cf136e29ec0c6848d196f137c26d8ca298bf119c7724bfba112225a36bc89712ea1b5a246c897091a1b5e3ad88ce891b0d644db848d01c200dc74386d70eb719a467246d786b2123401e886084b732dc07c81d50592096c36b888f0c86329445246d78c5601bc4f0801f00422fea12dc25b1b4a317a12dc4750b923694315806f1ebe1b5c315825b111232943ad889e84b718ac3f387210caa17645dc87210cea195451887250a9a1c04355846b12661f846c5825b261a07dc8dd4da58c5601bc39282cd21921b5e1f0840f0dae1c4a62fc891194a317a6c5cca90dd5356e60b800a996f0b2407c8cb72699351613e823105f932de65b8f5f21dd32de2a68f5f0c561c4c38d86eb0d8e2f842fd83e1032e1f9c01182b309fa32a6446820110b5225e27e88b68cef2be44374449813600ba12dc54d136e29ec0c68cad0a9a0d6453d848d0c4e11247d18057074503e612d80f9059207542e4934522f62ce49a088bb12062ac42218a811552022c6c54453810a3f0a221c6230ada062c383437f90a2329442942c58eea369212dc4750bb203e416481d50b9212b412d890711fa230448d88d314620b1443283590a9a26dc7d98dbb0bbe03a4546878f0ff60f5c3bd837f06750b1648d88d3058a234c2a6889714623ecc3cf8725194a0b349b288ad196e23c2162c91b0b9223042a68a3106b2))) (q (ReplayFast.packedGroup 6 0x1d6e92288fe89df2a044404191807234440c884ef0a1a3752277c03903220b2427785c91c9213cc23a8b3919ca1d6c59c888f1122224c442888d1112317441a8f07154e271c30891110f991d6e61c884e89df00e40c8847505922ce42568e4909e644dc8ee8ce50eb613bc69fca8311ed13be8ee875b1c261c0455d8603141e15ac53d807907fa215c27786a11a7d339655d90b719c9384e8ee8e6b1166227442a84851c262a4a735cc691576180c507856d0ad629ec03c835710ae1a848de4e49807234446ea81909c6700ac016868d05d21cea6eac7350d822aea0c8cd11059200e40c88dd5161b11a428683bd161a40ec705801f011a2cea6eac0391a22064423a850d0e6a1b242548b0c9ab7490c37541918592064269bc8a51ee6223a688c2c900721d043a68191967211d454c890911fe22bc44c88f31222235437589c7040a340c2e4884b222206443bb4d03921223544e388ff154e230c9cb8385127e0d64308858f03724b0c3e64a99a4ae4c0c89693430c1a3dcc44f901f114514b6126888110f63e7c43b42c980721a0429686cd15320b22678c50d19ab02ec2a34a9980722fac39a85151531252613d933c859300e429686cd05922ea40358e750d0225cc39a478985ca356a164c52d0d9a00e4340878908ea14b431582c91291317644788910a9a4de2621d3111857483c383452d88ea14b25d8c6810e691e2628687348a5b00e43c486810e9e14b23c4c03915760b243c480390d022ec439a850d12912ec601c82c90f121d344a4c881264e30ec4404789929200e4621806b12d64d3c173934a859311d401c87890d9a0b24340852d97d61cdc261d03b1ff10b2601c852d05921a043c486cd0c5a18bc5d486cf0c0630ac2e48c5d272e1c1c13d84c3001203ec1ca8bb10e6e1cd428b8a1925f1130e66a87370e6a41ac28b80c30132130c3004cd5808625a265cc8c31a264e6262ec06b103639d41738414985700e416486810f121b3431686cf0ba625ac00483770022129c1e08bf50e691e2601c86810f121d3c5f5934f12d52fae17185170e752a667fc87368f130b2401c852d0f122fac00e90e318561724865800501f64d3c28b8b4d1d2e08ac1668a9911aa232444f8d3711112a6662e8037044e09ec54c4c5d890e12246898359189344b447f4c2b80721a042fd878917d600748718fc9185600141268b4c9857002c02192aa97d700e46218949929200e254cd0d1229e22024a4c68125f91e2601c86810f12007c00e904d0bf205d468147898072310c8da82ab2482012c91e452d8e8241a220ad03b005d0b2601c86810a1a03e63a68734807303e401c82c91216173c098878905e6105465c89191226195c4808605158a2c548dc86b712aa0d4c0c281e30192254c3e744158f120bcc01c841511ea0b24480890b0a9a03e448c852d0b9e04c44a488691532180c49e80790ada03c458a8c131f7a1ad258ac6631f4206ac35b4a9988ea00e44a48869082a03e41648901123a242c29688d7007a08dc8aa889b04022a649bb82170ad212224a4c78900720b24480890b0a9a14b407c85cf057209047cd47898072105447a82c91202242c2a680f9123214b42e683990b9e04c4458876f0f12244c3028657129221a4550856d0d6a03a4078844d088e1adc57381d9065e1ddc7b349499232244c32b89010c0a082423a88d7158a46e435b895506a6077c064901c8f132404485854d20d221a43898603127a15b48058079129632e220ac2c90072240448580f91232247429685cd0f121d745168869046e11d446b803d1dae105448986050cae2b9c4aa90150d6d10564a48603127a01e420a4789859200e407c878908ea12b446b89011232244c302890b0a9a46e41ad8353158a1bac5f580cd138e30ac1e9478980720b24480890b01f2247429685cd0f12180c49e8079237621a423a937711ad1e26458806f08ea461446b87e710d233c43c4803d113609f48fd4285850a06145994039859200e443b49498eba01bc8c28c488f1301bc8c29092807300e443f467392ce1c5a01cc0f9059212b43398603007224143c48b3924a6240c2b586b50d6e3cfc56483f7142630c472887db1de11e2629680390ce6335449e807910be180c20a84751199105611b803d082a1ba471944158ada252c2b54039859203e42e785cd073233543398603026212b46ea92531c9225247358b15090249dc20a80172016289c11b80ad00720cbc02c835d001e1e243f94b15a4a649dc20a86b5162a137c2928b77119d252607c82c90b9a33542e783990ce637549298e490c0604c42918c5d082b344400b89b520161ad451380e9082a1144197894898bb153423a8c5c9c9315348b04dd5859203e42e785cd073214b466a86730c0604c449e80791baa392493bc65f1a2226d435b86b5143e03c40d58c129c9303e416485cd0b9e04c42968cd50ce6180c49e80791baa153480584750c0615b449e80791c91344632f89b520161ad451380f107ee3442724c94b11a137562a688631a2e375442d856d0d6e330c50f818510524b126eac3990a46375423a88569bab15342b6900b0d6e1ad4513835b030a344620a8dc4962b2c545438870962b494c431885b10c2215c2428aa71e7e1adc513929913fe394461887db19a119ce66a852d059203e42e78131095a01bc3398b3924a6) (q (ReplayFast.packedGroup 6 0x155463b86071f19405638286030b02040c8ed4b0d894e42c24a8c88108ea1f0c86885c3202a00e434c86970ae600bc80e85811dea25442ff83e108fa131400581010206008c60f912f260625f4586512f98760b8c05a80a6a1a31f0c80a857300721a5c34c81910baa11ec017901d250a160280ece050be2019c2634cc9820e332280ac8810322405423a8da5a64e369280ac03908ea4054771819100721dc439a501587ca40542fc43f984820fe280ac6031a7d3b8e81a873c97d315545f4482587ca20926d2d2350e091f0e4408039032217343e18ee30b9e405480e84750262369439c9009839e48a26d2c523095a3694804501d805610d41de9183011a01d280ac0390f861cd2771cee311012f361f28bcc9dc71f0c0c880390e721cd40e784751dc61a5c91493271db13b8e1888d3e8f87220401c87c30ea211d40c885cf1dc6402648288f7114e22447fcc6171ee53b8e29181311dc536966d288769dc721dc2568da58a9a3a5c771887d0c2e280c8058f731c720ff46d2889e9dc73a5c44a888512723b8a7e4c87d1f7b185c7cdcf7310d93b8e2a68895201a280c3838c4920153b669068e978e0a1c248068617050622aa65cd24318ed1f0e44081910b9a11d43e186550ee20bcc2568cb91db23a5c843912d1b46153430b8a030e0e38e48058b150d6a452c0458c129d2f0e6474b87089db34c0c80687049d2f0a3414587051cd623ec92e861d0f1e1fbc1af8333065e162a735c61710f9392612080fb045125e6120920a8f8706443e189789973241447b932f15d1323e043829c92f300e439e90350ee11f0e0c885cf026212b42088cb916720c4423a89790caa323c48b890911fe24448978955134a2c549108f3f1ca2034408e87c31001323e0c885cf1972392401c89790caa1d442918311167204c425685f70e0e2d2c37585e704ae223c59e8c8e92f300e40c885cd1c9211743a88cb906222ce44bc8e6b07631174015843d230601d41d8808d0a8525e648b890911fe244432b8f3f15ce0f2c4bc4e6b879639ac38388a705062242735c7071696179432b8e53912a3dcc4554e4988ea064465c83111ac3220469fd3270e0932e6015819100721a5c1f28bcd178b007c03a46d991aa2a1c433446b8d1e0b8439d4191832216ec01c846b19ca2f1427985150a2e143423a86d90c7a192c035802f05ca09cc13d8f39213240225e2c19108d600e465c8bc50db21b044c3873a997300e40c8846b20762f1636686d888d7064401c8ce500722f1428681910b76145c28a84f31a7e11d48b58cb91ff200bc9b181ef0e121c1413d860306522e04235801f017d34fe01c8bc50a1a06442dd84f30e9e220423a8cb999722a0c46692c127352f160c88039178a339631d8aba978b00e45e28e9698bb121c4384bc5910200e45e28c5d1c9e339439a4d1193ee21aa672c6c90d1e151c04e82e898bb11d401c8bc503223174261c2e3098531762b98c5d0b7632e4993870927362d2c7248a3e99b73e443e64c5d8d0218a44c44bc5910211d401c81910ae61b343a6874f0d8e16ec4c48cb9264e4e6c3848705031e2d2c3098a3f0cda19ac4388e410f992c3642b84dd10b526268cf875b8bf63bd42c0452d8c562aea164c2831ee6097c3018d60832321fc43b8039032214b4286864305920b7c74b42c9807206442968475059221ec3ad84690e9e143474b888105c633c42868075079639244cf475b8a1a1d3c63586c90e6914b60c88643032200e429682df05922ce4256887b1c262202296c1910c8611d41648b390eb6233c48888ed1baa47844498fb30e0a0d4c6d48e310c4608144a644ef859a1cea1dcc2351789064643b8039131213bc1648191161a174a0c8c52d1312148c0c883b919b611d4104824f05922ce425681310b92317464788d51ca6230a647caa90c1a3d6c5f28c4987fa062c045829d226635024c4c52d08ea00e40c8908d10ee1d6e62488808a5b0b2443d43b9807206441648b3908ea1d6c279850d0a5a17244c4908d077126266108b3911f2240c43088a911da233c42280ef1e0e275477089c7185a0d4c647452d807211d43ad850d09e60644164908d0a591d6e01c84ef05921d6c58681910eb61724672847500720b2459c8989077334fc1dc88fe99cb423401c43b9984234fc1dc890911aa219c425922106a63b644e3803f1dc526268468d108eb711d401c819105922ce4256875b0a462624846887719ca230c44e899d10a9339662e8ce511aa394e9cb922106b21844681d2c3101d33965588be515523d6c1ac808b1777062c6a04989967223e44818861119e22f44db8359070a03c491792c314f6272c5dd880e8eb700e40c8908d08ea0b2459c887b19ca344c681847509de00e43ad898915f2392632a87349c272a045f28aa90c1a3d6c1fe827b0116062c1388a8d02ba1fec2f38e530bd934fe709875ba25a1d6a688c91110c222a46ea8a7e8a5b44dc6728d131a7e45a48ad860d06b244ec42b44ef80720b24688852d09dd31269938a808a5b17243a0852c89df00e43a0874d059221ec23a84ef189200e416487411a22172423a887b0e9a2204709c60d1eb644ec8b1901f10b513be277875a9a2300e43a0874d05922ce423a8d1110ee31749938d029bab4d0c4884d1191f2233c45e835923c133963ad8c5d24c2244262eca812739) (ReplayFast.packedGroup 6 0x51c8dd85c1131a3ed48ef898d028e46ec2e08fb52486473443591bd24294736428927f10d146f61448dcb244d46ee4c691b990ee490c6144cf1886a10bc6785197922e197c48f518591f6197c4805169a4ce2f0a80cc8811a4621da4c6c47513193fde39c873513123ff27c6c243163d2d3e9298657122526364409169028e3fdc7da8b4f2032051c2e085bf1f6a3e343a5898c9f1b3ed47c68734a2c3233c8dc88b2969f45a40a38ff70ae62d3c71e87490e6a1a6423d916105d240742c0847d25592d3e7fb857310e221d426e87050c064b8a4c6d185232e195c303898d10722b4444e498d8c0e2d3c4c651b9969e23228cbcb4b23e623b28c2d0870bed45f6214840308d945a67da8ff71106051c43e886b0cbe2bec436916192d6090c7f6514b86b223127fbc88122963ed48b091691fee21da8b4c147203338f43a487351dc63ff42178435131233c667880749fef45847da81471fee172c8b48d23203145a646b88c522630d648984ff79f6a45848a581470ba245a49508ff6a2d3128c508516190ee452c0a391690b9645843a486778e6a195433b517590fa348c46b8b19118945a68a58fb5028e174425191611c7a1d2450887350d320ba404e83bca2c33ed48afd2a11105452e8a58880968f2d1c437514b90ee452c8af498d907e228c4c68ad0a2bf21c443a915ba03e21ea8a5c86b10ee3ed48a5814711063f248abc74b0e721cd48a7c2e105c6257a8a5cfb5254544ce8ab88fa9f6b3ed443c50b190d621b462988749f6b11d40a38fb5208716e443b4fb5828e171c2e2886f10e23aee75d88329def088407089b69d2303640054db7910e4c544464d7386b245f2649c93f10dd2fae8258868932722f433488c48b9f21e433b887684bb3b8c5f5417b840a37f20a3c87f032209742e789931dc625ac0a390b102064adc3514147828e00e40c8825d0b9e15cc4c9896b1926195423d92131f6a007c80184c701221c6c3018575256e05ec06f81151ae644bc899904315a2229c4aa88a89ae706447484c938c8e04042c0499388ea051c01c819104ba1f0c2e785730e6a264c64985d525c619143888d73098e2cec80284311619324e39a873d242604244c485810c8a1c446b98b3a932700e439e82cd0322051c12e85cf242615cc4c98c211926180c77b91332086465c6db85550cae30e489bcad110a53bde44888951126195c8974c9398421c6c2c0827b01c23bdc89990431666324a4c9c0390322051c12e873d059a173c90985730b86264c7da805b003e262459d5133920a24348508862a25f225441a8ad11109438e921887b0dd643462aa88789b6f24344308db71151410e42188450aaa30e44185003886a0faa6b9c71b13ea15d46b94fb593ea1c6c2c081a10585324e64988529def225441a8c93110935ce0478226999302c447649939fbe450c8ea91448f871d0c7228ee308fa1c5c39c8ef713263ff22e7c1910b9e09743e14993886a131a3e1c77710f621f443c887712d6195c4aa89a501f6264a3bbcb391ab5112642e8f051f6a218a12ec147032209742e78039242618c42b9858101c20c6443587c310d909760a3825d0ae618c4664858121c64a1212ec147032200e42e6825d0e860ef472286970d32112426382638be23ba212ec147007224b412e86550322051c23d847508fa3704435800b018e03ec91f893d1ee201bc3f3827b07c2481426385ff087e016c0ae887504ca1ba4131887d10e221b40c482cf10f221dc4e3877692a33c8c438425d828e00e412e892d8e8a30ca12ec039028e11d423d847d0e6a1cf412e892d127a002c07d923e925b1f9c1f085f884bb0b34921892d12a235cc301893d0e2201e412e90029ae71c6c2fd827b1ae534661fe936684bb01e412e86e9040a0804654885d10ae15b42b58c2d1cfa346212ec6eb04ba21742a6885ea0072294453889f26ee214a12ec27d05fe085405480370132016c262900304b937069218879185221da4a8c88f185222423e1ca93109d051e44087c312a206440a3803920863b8c6e090150ea21ce48588ffca02b405443550b188fa10d44b584c7020645d26e0c19108ea051c435887d109e0a245c98dc0a08725440c88147007221ac39a8751202b21f443d86071f3537066e088609dc700ac01486a2931300ac8e643b18ea23c620a3c03913121a644a887c30322051c2ea83b10ae600bc80e847b08fa002c34c85811dea04042ff83e1098a008c05b83bd1b4b1cbc05349898f86051c6d28989110136962b980290eb615d4702806708f6131c23e85f522be002a4c4c03912a21f0c0c881470baa0ec42b987350e7a1d4416689891432180c2ba847b1b4a11f48ba92329b4b30ac44a883510a222141498c9287631a5c1f283b097731a5c5dc4147910200e44a887c30ae6170c23d819108ea369423e81470d3200bc00580fd203a16020a3c47d007225443e185730b8611ec0c884751b4a3b8c39e89890c0615d480a919b001617d406f81471026310a80aca1905d2071c90b4da588f615cc015802d08221a5c1f2875b08fa1cd430084c700ea1cf43018575072a1d440ae805b00f20b348ba843d087e369444c8867115e080413e825c9b4b30ac44a88871112214444286bf06aa08c482181d90f9925464a8819108ea36944404f8d8caa15cc4b59015210e4c0c9978dd51726)))) (q (q (ReplayFast.packedGroup 6 0x10a40a683c29787052439f8b2b0e72073c5e18efb242d29a6534886a978705240a3873f17861be439c8ff7060a1c5a5e1c149216e14b439f8c710eed29a6436884f178621d20a4c14717ca0524534876313d5436e203857a94d3436c53492329e6f040c79b50db828e2f940a482430986220a7f0c5571fc129a65f291690291130e3a586f8877b4cbc575414997ca0ef40a484c314d221ac3b188831beb27c493f4a698986051c3b18e3d07621cd437c82e10612257c7fe842f0a8d130e0a390e30c5237cc74f857b094611a46fa924521b5052644084c3029229a4446914f113529a6261814914d248ce43a914fa5762a42534c8f511ae3474434414989862f941de81470e961ce439a86f713e229a417084a5229e0044351884f085e0f0c1a4814889872f941de8147098649749198878a4bb18a42bd8df3227e49163b08ed103ee0ed43735233a48648cc63b8892a4670ef45f284c304aa1d844f844c38ec2130c39c4be597ca22026f9d23324ed2f96435886d077a461c9228be51be6220c43c931f10f937ce5f281470ebe21ac43691bb1be6220a8ddc109048a3cda6f9cbdb05a20a0c17e8f730e46074c3018df297cb2f948dd4f759eea235a922c86d24ba49148c391bb077946de2a391b7098d46ee0a387490dee128c71e8735039e3fdc174901d0af615f48f391baa48b461c92283bca4ef18a42bd857d24c3479c6be5245a48a21b492ec86b110629bc42752458ebe051c59486f90946092423e847b220a002a8c3d187110148fe13e923d84021ff2589c44f162548ce314857b0afa479c08380fd02ed3dd654b8f751c7148be2528b28a443040c4d55215a3ce477695e91bb9dea17fa8c3c86b230b21c48bac87509ba457e4fb886c931b2224981898c9d77270c61d88a310b629bc47a49c39386232275ac9890e793a5e04e80c297cb1d1c0a389990d1e292c5a2812d08fa11ec0058103135a461c06f43bd877a220233bc35917c90ef643b88791d6a3a5c1de86770e9245d233bceb51d2e21f4691867711053ad643c83bd09463a5c75a874922bd3ad60a386f69d2f21e443b83bd1d2e3aec4388eb50ebe11a42a04ebb877a3a5c43884a31d6b30a492182451d7621ba5c7c2331d6904460fb815902b6036483c8111065a068c5c7500983ee05640ad80d9025e07340e586e50a7a0caa537c2d114dd3a5e1de814717a31d7c37c43bd91023a5c80483bd0456090c123932717a10ef61de8e970e96051c37c4e97910221dc43a900910e2137474b4c3b89ba30ea804c3bd0e8e266439c903b201222041de8a4b15310ef61de9185223323cc47488eb223223d28c2c87911020ef444192a1206746145484fa39f46232a537c22f1a550ef61de88749387235c629889e877b36dc8b489c3048e21d41de888109ba29ba6b1c54d06b22be46b1856b0caa40ca4e1c147138545a60a389c4a28700c4047804a92ff25fc1114e09923e45a44574db79c12220a5fdc883262a21ba537c3bd04aa26365438850877b0954444414788ea26340a383bd17f616e439f8a6f0e2e1ce4595871308f618c44fa90031ffa02448c14bfb828e26341de873f228636dc38b8ee9034a2fec53182c30f86024490a4db7931a051c1de8b2b0e7e1ce40e78db70b8e48840a38db7077a172c4c6873f048e46ea6dbc98d028e0ef4595873f0e72073c8ee8db724433fdc90bc2e90142485639f8b2b0e2617c4263520b8dea0f028f0c85d0c0a218289bd137106136de8ee83bd131a051c39f8739165630cc7fe84351b6d47768a1898d028e0ef439f85c50c8609248ddc4a50df5450e4c68147077a1cfc85b906923b63fda6dbc73f0e721c4c5b091dc877b051c4c683bd1b6e1d5438b8a6f0e2618c44fa90f18122025459d84c70852151a6dbc98d028e0ef42e085bf21e236dc91050f194ca16e42b993370c624b8a828c71714de37ea1dec147131a414487887550e2e1c4c5fd81a514c62d44161864d01220254263854707ca0ef42364a638e2e298c4ef898b08163a6c03a50f1a0a226340a390f10b96171c43c9243237621dc8a1920aa377241461488faa1e341444c6814721e217148f092172442485477d91baa3c3478448250f1a0a226342e890f10c86489e998889098c72294447885d1202318c47451438d561d5c6199143169e153457c8c39110d488612a8890a42f1aac447885d1b96240290ad21510d221346608912a42b1aac8e682552612330441a51e1a0a2051c87885c5112a23ec43191258a9a30e2878c98d028e17443a990f11b9e2fec38950f1a0a236de8e882551b6d41464c6814723c241442e5887921e2476c8925051a0a221e28f0c14723c22632907c7550e2e1c4c6fd840708163a6c5e25125a4164492878d1e120d23bec3aa920b21e22402905c8830cbe47ec57c8886a3f7197c5b251e1a16e21f28eed19b00e941460a3898d216e174443e91db23761d54251871720a237ea8edc757145946f60d18220a37721ac43a886d1106197c27e8726a16f1d4c85c4fb5a16e1c5a4c6c98d10f133c661b856a931b11d47da8147237646f44c691db1c7a1d2439a81cf23ba3fdc3518ee319e147760a385730b8238f43a487350d2e073c2df91dd05d2407404e8581103217fc1f0846d0a8d47761d8802ea3b722044c6884f10d621d468e8870a39b095442851bd88ea) (q (ReplayFast.packedGroup 6 0xdfc576899b168e2b5c97e85551c3a21d40a484f31a7614748d882430b7e3cdc8a7891320e62f545fc8baf0a3e26c4052809f064538762a691192066220a5a3c96d06fe2bb44cd854d1fa621da56bc54d1f1a090c2618ad710ed266e576814910be214442d899b0aaa21845a388691a2e2a425a3c5150a2e1d2c70e4aed90f2356c5768b47171534ee7ba8d34971748cc44143b5876a15ea5a3caed138a17145fd887495db052428a85170e96090c01782e10e6e070c19590dd0649266e97c82550b8e2e2a1bfc87910d625b4438837f133621f48fd888293370dfc0a4899b09e61cfc427906920a22bb4436887d10f621dc419860524592bb612286f90b964b024bfcaed12fd266e8ba888086ff0524279899b168e42dc1bf8868968f4614440499b933642dc427499b8292145c28a8b471336410c917499b8292171444085150a2e1d1c4cd92df005d266e4cd82e9038244e430186de968f1d1c7c4888120ea1a0439b82e90382071c69d8603168d41d643d907510dd3e263a385c51f121a0439b82e903821b7c301888122733dcc89c87049f1322042b08a989be7073439b4a5d9e7e2a9c1e9496d90fe0ef652e83bd255625b44354be58eaa31f24b6c50d0a1613cc4b688790a9a15544418be51be63dd26a9cd53108d3dd657b887c9be708248a385b91be621ea5f2c76309462f946e58ebb848e172c37f496d8a1a13cc4b687550e264a8475d931912153aee2a685551c123aec3188f749d7715347c44e09920218c4489496d8a1a13cc4b6890b25fe1c924b6c4f30a1a08242a6855512da382498c8eba9eeb2bdc4864ebb95062312704ce091d7616e46f992630e493aee93487249c13240448985b91be525b62a684f30a1a142c287896d2632247c48085bf1ee925b62aa854d1c123aec4b686030c5224447b988a892db25b40174ebb8a9a23fc53788a49c1300bc48089130c5225b2631c603126d2f962e28a55894611a4768898d80223d2a088c24702223b424b6c75f0b8a11a452a464183da49fa1deca5d255619041de889125fa229c91f88cc877b190444883bd1211190627982090a9a15544b6864125fa263444d888f11261c8432f88950b7249724c6c96d0c8215342aa898d10e213cc5f2923311e92f9668e891f232e1c824c6c643041226342dc925d10f52e2e3b0824703ee2edc28f80a51715263647f912d15d519064b6854d09e60824320889b111e263457b8894931b10a44c64b658c6248544e1cef50bf519064b68641138615542a68e09041209545f28c630b822d9491f88a88c8325b470484290c822ce2704c2091d7638224e1c9c3111125b62aa85150a2e25b43a592bd25064bf65328efb16714af670e8892a5071d2c2aa802f05c21cdc34c89111baa2baa70ecfff005d25b628b85150aaa1534438896d0e7e4a0c44788931c3a00ba941c73f0aaa1534017923f1152229470ec6310d32467c39b496d92da21c494192bd1a3a23bc4518e1d09ce2baa4b6c8710a2e145497e85550a9a1ba44b653098dca2d265a486dea5fb1d1c950c4291f262ce24b6c02f110221ec950896d11494a8695092de9fff0b847ff52f98a2a145c01792e385c24b7e3a3868f0e6d4b06541886ea57b48fc45752ab987221aa950c629233d358e4378d6310ed382670488f2a52b102c2375285982614ba941c88926062a1a693cd5d1a4d49fe2e386de94c7298c3894e1d8ab2155c6d18e1d14fd496e61691a512b632b467051a58c3603c44da4f2d9b463cb27cbc6051f2d4546314915089d71d542754b4f8d562d3a0dac75d0369231e34887490e6a14342888737014a28642d1802f038e18048cf840720c51e161178784884b109446341118eca04426e1c71d1b85273e38e89ce89d7127c27548978eca225a847c175211d405e3b0901681ab082406a51a38ab2469280ec50f2039454e16d91a2a22300848a951078012441a3c4c55522210ec634c878883e3144c1d841d583e207525a7c585169d486e10092829ad308d46b4446b8e9e11aa3c1c50d1c890fc61f88782a0c300b48304e5187e2394277cc33f1df1485e4ad8a8d126646944a94d299a520d7a90ac6310af94696331811b0b193fd63318e8d0b193a7e330893297870b4c33a872894bb052443f414d8c523a7a0a4c1470292053452e8bc31df61d5490787170e262d4449e8091012a1bdc263854709460f942364d058c6215ec5ced2150af92d96318857b06923bec6828b9d16ca27f468b865f05a23fd25cecb9d11112d9677d8b64a2d32a5c4274bc3a2d22f0c0a48a5d1df60534435921b234934166828894a31f18c418c857ca2d32f0c44150f196721baa871c47b135529764358bc3029a052452e87550eae486c8d288829fef101c3264f298a5602c44364d0591560b448c74be590d248fc4584a5d82922974161d20f0e2e1c4c0d28a6316a243c41614a5d978605340a481470df22974532905112d6092443580fd2436270c2bf834924b64ce4682886894bb05240a386f70df21c4c38b81a508f605345b0864d13161034205807500560e5c52e8b51048a3ca252ec2471e5105360a4814d0c831d4c7c9414d8292190c85b8753029a1c5c3898b51141e0254048854708c22cea214c75318e105360a48753028e31c43a987130e2e283c320847b01221be437b8377098e2cec2528a5d0862) (ReplayFast.packedGroup 6 0x44ec0a6c1b1029a3f4c917414d83621bb41bf922f0ec2053486ed2e321b905360d8922f0dda0dfc0a6887510f221ec8f68882829b16e40a691850c52497c2be923124ee2064890836321323d74017800b05ba4e02918c7610b7207dc9228c950dcd48be4388875036229945c5888110f6137453e887c9fab21a47ea891e971706c4376837f17161d2c16f807320f6459e74c802e8e1f1c3c4b54eab80d63812387c633271914760849166836321c438781b11d5642dc28e91619102456e43a9151a2b621da7d1c7050c1a21ea772c74716893aae438887d0a3a1bb41bf81b11d563b947b5c87511023e8c9154cc9915233247b5511591ee2294420922d11f13b96157873f0e2d3aae28e870f222a220c3878eab03621bb41bf82af10ea147400287df16c23dc406d8f41059a3b92755c51d0e1e3aac88ac3112232348c7d488809f4713744404ee589fa3e8a755c47d0dda0dfc0d882af0a3a1c3c7558ee500d63dc408781a30fbd3e8e92987289dcb4b3413b8021003a4c4c9364eab8dda0dfc157824522ce088c08292aa8a3b1bb41bf81b10a3a39d64b581751cbe4454341802f00e209dc7728f389cbf1a140b991148a3b1bb41bf8e750dda0dfc0d8896b000a05d428e80df1cbe04b40e581cd145d397e1228b4c9a473e8c466451d8dda0dfc0d8870f12d6348c0ba80fb01fe397c8268603080e269c28e84c700e239dc4a48b749a4705d400282af1e8245bc13b806b127a3dc491c8e5e8e1f1bb41bf81b11d561c3c2dc90850e8e48bc81d8d2325be11ec890802307d600bc0358517098d448631e8b689a471d1c2dc8b2908f64614340912122a11c3e376837f03623aac9188d2308fa25ac08192f90b7e15cc2c0860322c24af47b888750e1e4bf448452bd803e4af2387c4dd04f61c3a97ec91711863f6c48852f98afa15fc206926d257b00743275161919a23448b088d4a46301cc704812d12d640660818e549d571bb41bf81b1203248c42dc92df1d56002408189ad003e0ab4035904d04e605bc177802b07d6466a755d2df1d564af296fc01d021626b295ecf39004601ac96652aba2864b32755c63d1d5615ea918d01923774bdc441514f9192234455b88cea03306c45c585b90c524b6c2be4eab86ca432a704c5c12375348e6918ced055e1f7c4fa86450c8e01ac82689fb1bde05bc17780a500562cea676c6310fbd1aee2c0806f0af906c60d888788a4f0bf4180827b0a4e1aec38d41b190ea1bb41bf81b1229e38244388eab115e33b480c8e751156195c4544ced8ac222c46768ad69d5721c49188eab109d48c6376837f0362453c4408e098caa10a46918e091232494c31892309c13348c32a85610cae197c5a78e0924634aac2fc85fb23ce05b40ba896ea29f21c40d886ed06fe453c45192bd115e137454888b11cea22a480c9230a57b228c6918a9111614aae31885bf254315ec1b59092a29f453c43a529f9be205e294bc5b9245d3da638d827b1ed1453e42781b110e21bb41bf914f25072a44441527f889e3c0435e514f9a46453a92ec3fd187d47ee27e8882964b0e1459251858b7234ba8b8c06b04f1453e7558880a1bb40ec017907b8a2e0b9c39c4d479e022ad2691c73f212106c643b81b110d9137e26f80ad815a14aa5eccbd90a5d06c60d8887897b31ca417c86bc836306c443a4bc3841a121a2f4d1a50f9908b61c28b02836321c411681b1110613f432f8f07178508b683d887c836321dc4278bd90dda0dfc39f87130ce6180c83d84ad10da21d44388b39049e21f443c873f1a4617a45438d47088e1134293852509be1c5c13d822d0cae1adc24d81df036108b6422822d1ed5351e59386b50cae21122f4c73f150e136c26f871704f6351c2f44e3583b21ada691cd23150517a626f84db117a195c35b86b503be111c29285e89a8f172c37c822b15ca077c0ec80b112b6351c71a852e9a4713cc57c865516552f6683d86ed06fe2f6442f885710b6217443388631a4621a473a901f10c12f6683d8bd921ba44ee48492a5123d2f6683d86ed06fe2f64479890911aa22bc48b8e7512220c4432b86b70d6a077c0ec8e348bd3126c0d8c79300360e1c3e5880107a617a40d8858c9c6b338c6094bd9a0f61bb41bf8e35114a44b473a8bd91dcd39d66c883b1930e451c0178073876201cc73a4e35a0f621c4376837f1c6a185c89d4e3591de22ac96b8293203e1c3c48686031b22261c8a3802f0d3238d28a3c0711dd711f49a5896887631a640b983b107ce18026c8c3e50d2e269c4b547eb8a9a162c6c883890fd536462a6893f0b16330c1c3835c9787126c1c48eeb17861dd46c88a8ca1bb446486e8fd5252d437688c88d71162240448c84dd0526185c387507b8dda0dfc83a90778ea63c8283ac84f110221c4821d04310e941463928721059a195460b50439d5621b280cd0850e8e40ec83b9018a0670f9c8b850198e8e42147dad1810e713dd625185bf0dfd2d1e0a4850d1eea21e48ed8b469f473e8c46b4f7590f205242858f7509e64b027c4cba922792bb6576886a9eeb17147ba4f778eaa41427bac75f094611a437f8f2b1e953876251882a9a774a7c4524b4790fa40644414aed82921434279907a95af13747bb8ea29337042479b8156863318c418c9351231d055e0ad8157037e04ba4b6cfb515750dfe43f887912da))) (q (q (ReplayFast.packedGroup 6 0x3d7423386cf1e72413492480e1167221dc43789b710e13d7616580bf211206740f587d703da1d7c6b18e5f21da462c7ae8aad16c6151a7aecf3904d6101c2634df1971a1b7c79c904d1eba00748b64d63817e173c79c84671be213cc36d8677a2d64c1c46b88c5120219dc48945cf84e64cec13841eb8fae07ac32a85ce83d707ac2798c5103d613cc0ce82cb1fd21b6e0b985fb22e22ea20f5c1ed059602fc84481eb059a358c44141eb83d606740f682cb017e42243eb847d1be21b6c70f88811d560744095934916fd37c60148df083d706740f682cb017e422444181eb059a358e436884f201e49320f5c0bf1ac6119c844875f1d562644035802303d61b7c0e881b116fe04aa70fcc1712d1358e014875f0dca070462f419d859602fc3af91ad1ac606743648fa90d92387c320419d817e0b2c0f6819d235a358c89a846708c21b3c29e802ea26b1d7c89a8fa8a2db068c93651358ebe387c038899d04e609e437182ad132a4b620cec0bf059646b46b1819d226a1b241778e1f813a387a89ac19d017e46b46b182ef013a387c16580bf235a358c0ce82ef08ce1b3c29ec07108fa4b645e590330bf5067605f82cb235a358c3af819d0d92190462f419d859644d40f680710a7a07e40ce819304e944d605f9279017e46b46f8502797462654004802f1ceb0e548ff4d83a7222ea229ec1ed059602fc8d6875f00e2451c12480a70df614f48e986e3080e2f2a6b1c1ed0fae0b2c05f90890ebe360c6b182ef005601c48138e750d51409e87484671e7209dc8138199226a19426b1c0bf05961d7c6c181ed0fae422423e899d1ac62e3436f8f391036194470181a31ee1360e0f682cb1b0602fa6b1c64125f926760fc8193033a09c2320c02b228e1aa20f6c2cb017e1d7c2e380130c82142c287802f03da267412286ff02b214cc0e686e4933b0b2c05f90890b8e1904285850f005e07b4009899d03da171c844875f0dee14cc99786e48c830b2c2e3801322da07b4320824502b204844b54641859645b40f68029017e171c00990890c822676166911325920562320c2cb22da02fc3af85c70fae42244c8806b0c822ea46b1899c8c8302fc3af85c70c821a14998899d913e233c46a88cb133a215a998c75f1ac7358c43c532f805200b40e4895704f209c40aa806b252545b68b6824508fa2d3407d8968a2db02fc165875f22da0bbc97ec02f08c2317a979c467179545b605f82cb22da0b343af85c721121be4964c22b11064936440886d1a56213a91bc723110545b6038802b0ebe171c8a386a9014e1bdc29e91d31796101c36e4bd5801232623ebc2cb017e1f5c287850b005e462c314925e8faf0b2c05f875f0fae2f5401684611f530bbc62f4df18ebe317e2a38b63017a02541394bd5817e0b2c3eb8bd51be200bc3af847d18be4b2497e4eab88fa05bc4b44c5f9e720ab462f4df18b72360e3af82490df12f5605f8bd50b721d7c009802f03da28a46c1806b1675360e0f685b90c96008c320810712ae05525eac75f230a479c23d837108ce46da3ebc5b9017e4cbc8c2914723ce466a165c0bf0dda0b2c1de8aed109e2d1c05f86ed077a2bb442782430ec60524287850b09e6004c7f68fa917aa34d43eb916c97ab360c5ea8df10382467c19680bb1c0937c619383250176070c0de8e050bf52f5617886a717aa0c926c1c9b1056a0f8431981769a771d540a642cba5e60b2a4b7c75521210b2e96980bf263e4a9c165879507ca1c3c9ab936e8f2b11ec23e92371d56131a165c0bf263e0b2c953469f9a76229a165c96f05960b347e78882859711ec1ca847d12de1a7c99b80bf263e002c6f8806b098a0b2c138816902de008c017845924990b2e23d879505964a4c0d880211b051e56704810321c615cc2c086030f2a21b443c887d2397472c4194df1898e37c413c91e702de036c017858107b2193a4b7c47d08f625bc03584c51c0a48da4b7c0bf0e1e11ec1b89337263e131c4b78e77266125be9a5881b1be209e42fa896ea67315fc0d1857aa66f02fc98f9337254f4a9c4415337817e01c499b9339013a466c5e5932f0806387a99cc07108fa4b645e591e707ba101c005827901b6160299bc0bf263e00ac01486a700e24cc623d90cb02ea17ec13b89498c062522997c07125b22f2c8f390daa63f1d5438b8713177a0acc4b2840b1316151c96c80bca22b445447d531585be1ce2988c9190c2e2402814c85f10d2219c814885ca617007c00e8652a5ff091c3b085c70df14bf67b8806b155b2ab413b52e38dce1b740e181f8a557235443388ff10962e3c46152a38e121c1c6ea860d225949160f68158a3c300f402c513b94fe213a88cc3c7078a102423750dd8f6603d27d4c5c1048a266a560cac111513c9647488ef116e36c44764ac191da243456088bc857f213c15f887a9a4747844314bfb90ee21ec302887c86cb15ec38d836512c92e2e083857c8ce7068408941b1834a0b2a0a6c6730e2502fe0d880bf0ec21bb41bf90dd10f221c443a80bf0362190c440876117f6171479286f8817f06c4376837f171605343a582df0e72097439b85150d46070c691887110ea02fc4408f2589ba3c9205fc74b05be0c9419582a7017d348e3a58bbc829b05345c59245062244646918fa9227549160d886ed06fe48c63ab8bbca45f220c9518878a277) (ReplayFast.packedGroup 6 0x2dbc5bf827102d2008c207842f0856168a5b7cd631941293645b88bf156e22f2367c5f516fe4264207842f0856166a2ccc02d086a1b6c1ec84310b6a42647a885a288e311ec23e804d0b4e17d47488b7f0d9e15fc1b5909882270b2c918847d009a11ec5b7800b1ae6192423885b3171229542cc86a503864adc0e4899104e213141519099054a401c089824702b111c6165923116de35cc324847b08fa11c41c98a4c9ae7013423d847d16de002c16592310b4e1e545c48a5506f61a940e4827104f621f46b988d71faa23d26b9cd73172622026c1d32712a135ce7d388ec857f0afc43b4d6384f64a8a683ccef11790b2e02682cb18be46ea676c8d7118a21a44268b8f1201317e23e86931c3d1f5e766802e85971f5c23e876d009a2dbc16585b30df22e241c6800b14aa1a9495b89911d5601ac138821d25252e262d0859b039a1a92165c2cb08f60e4a165c4710fae0b2c5b7864908fa11ec526c04d00160dd44c986a513223aac95b806b098a09c42078a4c96df11f4026914708f6002c5a3d2c7182d2c1696392b295db19644674aa39a0e23d252ac59d024e037458249938b464acc06e8aa2912f22a45ed88968faf1f5c8dd481b956e21ea3ebd0c90c6e0f8438d8fe7098d1c3e5fd8875153a21ba33bcb0311790d962d089570b350b2e02685a706ca1db423e86f9059600ac01685f50e1e0e3c4b58a5b1346036434992f904910b2e02685a706ca1db437c847d0e1e0b2c124847b0cee1e562d392ad25f119de40d836b0c6629cc90242cb809a169c33b86a700e20b2a33bc47d228e11ec017867700151c3e02684a513991b061c986c113550d9602685a706ca00ac01685f50d9e0e3c84b842f0dda3c9c1b5896b12ca2dfa376c12312d51b6e21a84310b351b3e23e847b1d22438a2fac59d087216821b2c04d0b4e0d942fa85a70d971a9c03589f5254117d63188d6f0af614f61b5896486cb01342d3853d06ca33b42fa436588fa1a9c03589f50afa15ec1b291c30d833a442d046a7898e2cec20290da8beb18c490a92610af514f60268149a20e25aa05fc98708ba1502026c0bf009a14340a48e3d05ce38643a48735130e10d421791b6877b21141198896833b264c45d404d817e1bb4026819d077a2bb4427876304863dd45a3419d817e01340ce853d0b8a295428590168a7b067491892a7017e06743b1804d094616fc37b41eb813a15220cec0bf009a128c0ce85c51379067605f819d03d64a9c3aa81ed855e1c5a0f5c04d033a07ac29e80bf1a7617d40f686a71e72194c00e924122d91a9e1f092d91cee0bbc0e386008beb1c3c0f68635209a05cc2fa92d905dd07b68cf9239270e0bbc23e903325b107ae0f5819d03da173c15792a683db067402681ed0a791a1600883c88d0715542f3453d8b7e11f405f896f12d6040c97c41ed8e1e206a0f5c19d017e01342518a0a833b07ac0ce82cd017e25bc44088831f9e07b48cf86031c0a01ac3bc8aac83db1c3c0f642cb92d603f492c41ed85de00ac28780710d4e4e5429e419d833a07ae02680bf254e128c3aa8717056625942318de2833b02fc02685bf12de0b2c0f5847d033907ae16580bf12de01342df81ed025a11f40f541ed83da02fa165c2cb08fa00a4016847b0016048407e8ff28cef417460b42cb809a02fc4b785bf03da25ac16580fd257a06c42bf8b7f06d6030401142cb968625aa0d8d2bd036107b68a3802f0a1607b20cec2cb02de09c413c819d00d606c42be42cba40632620f6c3e50f2907ae0f682cb0cee0d8c1b5857903d6002a33bd35f0afd0b2e9af857c83db07b42bf857b257a4a4a0f6c36306d6002c0ce857d03d70304327419d903245c4949404d817e1bb4165804d077a2bb44278fd3168d013605f82cb033a013451d82a30486088c7e98013228609dc98985c703d501360ce82cb017e42243af804d05ba0b6c33b8111110200bc8d6887108c207b43418d830d9e190233bc0bf0ebe16e401784610a1619043288bb50c9602ec762464188c2142c372806f861a151a026c2cb017e42240ce806f009a044495588710c821a140f6464185960674037804d017e0444844887125561b6c0f6c86f1ae621da026c1ef017e1d7c2dc804d1452072436b406f859602fc844819d0ebe07b432a867702222204320802f08c210d434187d70d821b2c037840f21320c94115889704e2057459c8c0b0bcd1f5e16580bf03da067433b875f022246b4320802f0d062ce423086550ca22ed430187d7064a08ac7ec8897a32223e23ebc75f112e0c5437c4677817e1d7c2dc801303d649dc35484610a1619445148bb521322e2432546518ebe151c18f86f883db0b2c05f9089033a01340f68651235a2dbc01786cf1c06409c33b86d7a13209c2367c4610ebe4824037847b0a8e0e5405d86d7004519466ca936e83db02fc02690890ebe46b40f68b6f005e118437286dd03ea194433bc47b07b239d20f6d1ad228e00bc2308d830db904462e380130221013605f875f0b72004c0f5804d08ce42640f6935f18f507b623390990c961b5405d806b1de60262026c6dd0c7a192c84c80bb00d6013404c41eb8ebe091c8048ed0833b0b2c05f90890ebe1f5c0ce802903d607b434281c9039e09c479c846718be13cc33b41ed817e0b2c3af87d703da07ac0ce90891ac607040e38df11cbe)) (q (ReplayFast.packedGroup 6 0x3ea64fa80230e3606842be416f805e05bc9b04cf996c233e27bec1a51fed3dd647f88671c5a212a7aeca1903051b363488f5d07ce0e4c0c18a19038a3b2c36685fa9ebb0ef45f081c71d953cfe34e905b0e6a0b843b84d3786223cfc8d98b4b133e34da79fc91712223cfc47f4f51a53a2232793c9371c72221278dc1e1156a38b442a4f19a4020aac0ca82769de70d0c2cd4eeb8d363ad2755c74718ad39d634389989cbf01c44bd4ced90da33b44404e1f816228d44374e19964e20ca6cac4a11415344e8d4888096ff4834958861716fd33b672f8b8c98f3180c62fc86d11022e367b9886a96ff30ac773885096c72a744868fdb10f92cee30190ec963721f443d8a558cae21e2520c4a10b961bda28ac5151435145e28b802e939316fc4e445178e96145c78c4a3b8d2a3c6a4cec39306c9264e3aa86f685871d5416149718db60d0c1b247959112221c44788930ca30d645f144158c0615ec18843bd8d2a1802182c04d02820c14015851705ce01c483d8e1916f638f439f827316760ab44bd430582820c143a3908508290c161828141009a1d2c16f8e19214625c2182c141009a0c1428a83bd0b6625ac004802f07261a745ff43bd82820c1428a804d12d600bc4c3869d14a90c7617290a2860b0ef40a0804d0d9e11f432885b50b4e16cc4b58009005e0c7434d8a1b18be2cac39e86f10c920b34182804d02821a6c5a680d901b603fc2d1904d085610c4207430586224aac182889710ee1e5444f883b18f2215a3cac7051b62344a367c2e520b51946328802f009a050434d873d0bea036436d86cf098e01ac1358f708d9f1944017804d02821a6c2fa812314b60ef42528b1a8ca30504026800b0b2e2c5c82d802e8b2f1a6c1c8859a877b050471e804d0a1a1d241baca1b130d050608984f3009a0dd42d685cf02820294328896a8283013408983750b5a173c0a08761077a147a238ca71005d0ef62e785970d1607bc5338b8d0a7612321bac113077a01c40528eeb02260ef40528071005205040268375005200ac35280091cea386c52a43bd82260134238847b08fa0ef40058c5f0a3d0ef6260847b009a142c1de896a88e305049188113009a1b3c2d385b308f611f4260800b077a0edc28580dd08e209da367c113009a173c0178b1702d24a6a0a0c11309e601340a085ad0b9e25ac538802f014a194652a865525dd173e21b843b0b350506089804d028211f44b5800909820ef401480a526961a9452a8e1b132514e62cc88ce877b00bc0b78279162e073c2d98acc86eb4a7c13c426d838606fc2ce41b18a6614e437b4169838a07242ce4141822601341db802d005625ac2608f7c8227044c026814102d216b43af868908c21b6c3728547098e19445b14169809a044c0a0899d263e25ac00481b10ec627cc13685a70b660c743248169059a1e541ba8a3b01b603fc8264375860a33b43918659077a3452182cd9510c505a63ca909902d109b63b18009009a17d437c86f701b2037425190e306ea19241368305060e069c5bf827684db1b6c36741b192d60024026811302822674016802b263e06c42da85a7063a192413687951e720bbc2e7479587b22902136c04d02260504015802d12d64c7c4ce81b10b4e1924004831d0b6a0bbc3ca81690ce6037c13684c7086210d42d1416984e209cc0b48b7f80d6131452080228f2b429c5bf41b192d60024002804d022605044ce802d00564c7c2fa80d905de2dfc8538795036215f26cac8d111f6211c5c788be95db2bb44684b05950e235a4cecc5f12d50506089804d028216b43af899d12d60024538802f00e21bdc25192f30726168406e8279013a151a4cec75f0b5a32c423d8d9486e705b431785fa8283044c0268b0512d600241b9876313e6387c2d385b3072639d4017814122a619cc4ce4e758012001401482dd0d4a264a70fcb891b2b1bdc251839286e725ac0048b05009a36542d983931c3e26740a0802900e21a941b98276933b036406d899d0b45387e13d804d1b2a044c98f8b050b4e4cfa6cac96b160a01346ca8e1f028200a403886a504ee03742ce4e1f81b2036c2ce899d933a09c26cac04d022625ac0048b0517120e4c98f90a70226128c0048005263e01343ca81b10afa15ec94983a5012a150a683cf5b1a0d33a6109884e968f33a44804b05809a25ac00280091b2a16cc1c98b05009a25ac6ca85a7168e05d403882771c3e423a6cac04d022625ac5a38d951c3f195470f4e5f9cd621da70fc2cd246d37c630b88769b2b05d45a38b1700e209dc04e80090b361674847839301b215fc2518d73874a150a5a3d147168d2cee59d8bc1803e2f02089c113059a358e4418ca1a5121c9262fc3e50d26269a5b7c16904ed2c5e1b28a19135216724cec1cf0d490c5632c8f3e8627153c2f24113822641dc23e804d0b5a0c54015802d0d1217d452d859b072210ac0058c17024603745bf827900d626743b086e506261be24cec37b0b5a26745ad864b0cee235c4629131120119de7d38874862b01342d686770ec225ac538802f00e209cc37c8315014d19de02685ad12d629c452a802f0cfe01c44bd801f16751666476890d0cee23e2238cb6f162d0b2e3ab89f282270b2c026847d2462044c62f847b001611c42cc84c700d632842d985f516fe09ec9518880994348c43248b1706ea) (ReplayFast.packedGroup 6 0x248c13788930b3223e445e8d45070230b40ec852484df248c9218cdd1cfe126479f8d4504fa2a4c0ec825f1826058c67a80610cb61eac62d8e7882931304588807308ea386c16682e704de42443979097029221f443688750e1f364c419426f9c360b9c039900709822c44137887c8543182430582a084df130470d82e704de1c3c0398877230221ec302838f12d6168c06e8925087a225c4364925898a0f644b28276912f10fc70c470f80e616dc52d426f9c360b9c039900709822c4423a889710e224942608b110e1e13045888475112e21c41378925921a23ec45f854f06b226dc244853981c200dc743426f88ea13045888f1b08ea1304588889710e20abc13780731c360b9c01782cd208211f443b8f250b2e10442fa859b022a3a441bd8925160614e4616889d107219740408ebd0f99225e13784c11622225c43e4f1ba17e230244bc47500e613045888e1b10e23c9489a889710da21dc2a786051b623c6c41c513585ce00bc820c96b1cbf048c2fa426f89822c442eb84751c360b9c039887d08f611f4017800b0246168c1bd8431098e09bc06f80e10a722b1443b4e1b89821cf4039900700e209cc1598e5e884f0e042134073898211d4039804d20b6072c23d802d2082421470d8182a08300b423a8073009a1a74260905b03960c1423d90a516560b848715013858e40148204f3f8932295c8ea88551b62217252bc89d1b62229224cc8871b62223a1bfc4dd22be21aa039c47509820dfc24c807310e2295c0a38d2991022b9e56b887494af1304039847506fe295c235918694af1fac1bf888110ea260e43b901310f901ce26082e500e61a3c39e46cd9c822a340c7818b0ad901ce1bf849900e61fac4c186cd00e621ea366c6cd049e462c48b92d718ee1c2424387051c820834309908093070dfc26082e505e61dc439c46cd91d624144848f5512051b2e4d681070045104e46788cd11a2181c32b8a7d23e62fa435b86b51fde1384271818708261e2a24cc47506fe00b4260905b1e7e1b3c34e82e1039611ec85290e320b6072c014802d210a295c366437f898211241bf8499242621b224cc4c1089221f489a8499098211241bf86cb125a21b2365c87b167206a443c917115cd1266260844906fe21b417287450e7104ce5628605154e032435b8133030a078c4ac87d119c61ed407944498d1e260a1bfc37f0932112443e4499805200b434c8631250225aa224d135089206a443c886b10f605ee2aa817b15cd0dfe43e81a908ea44d43f5844909820dfc24c869910ea21e417986cb09f621ac43b8c2d0e7a0b3486385248d9706a423a91350fd6130443a814709363c1c1bd838910ee4b2c2a68c2d12663c044ad861b0ad61afc1a4843f208114968d48932893321f443d913508922ce42568879138e06a432b8955004e1e843e08801236e223c302882915a20472224c44905ca13048e481c91e8219543f58073226a48143658525121a155424c858a8a4b01cc43d8fef0ac206a42aa8a3f138e21d40c4c7a112661fcc69484850a4a062465646cb835200b448188eb120a217c27d8ce3241222ec3659203108548266ba927ea40b01cc43d887d0fd644d403988751e0e130422491c90caa00b40d492d30d9620cc901cad11916182c60951ff9826322a8e4c2e50e7911263f582e500e60bcc89a8475035247fc0e48f4108922ce48e489c710ea21f4499887724b6213a8e4c90311ee2a9c8e451ff85ca474e260873ca393240c47588f710be13ec3508ce30f9946de32b8ae71fde2a6c0b18dfca1fb401487e46cb8b861b2a89acf1710da130482d86cf08f61fac5888875226a21fc27d802d0d3a072c85282cd1e2e06a443e886b10ee24cc61690c7235302048bacf0112b609fc17e51358982416c0e5869d1282168a4b9c5a706c91306260897297ff45d443544c18fd613045ff892d09e621d4596888097ff11d42608073230e13042968bff0fd621b489a847509e606a4260807306fe21ac43a8f0710f20e2443e90c712662b4c05884db195a3c0413f8302a3233dcc444518ba19221d28b8c86b0dd608146fe8878a2db1d145de4b2d89ba2cb28b5c2950f99454e1c38952a26b13cc24d51319126223c44391c90a9e26da871ca991101436e7b98880a1a3330445244c190f62ffc8688bff09e6126c0d4887902f6130443550c99eaa22020bdc17b0dd542fe487891511fa36c44694bff89e61a7424d837b17fe25aa782c3811a8d1fae23a887088932ce40d4844911a223bc486886311f624146718c2d138e1a843e644498fd6215c430885b1e0a214c42f885d0892330c24d8f0707123c023f5c7eb119e23b447c890319c6126c8d28389185a1f323f5c7eb10ee2b14550887519c6252a3f5c8c91196233455086570fd5429e7f98894a11f153c6ad50118a9e2b1461c901089830b942604cf9917e29ec47d49918e2e33e438944c189822642792cf2511914216014802d162e2dea82ec1f50dbd413685786008da71b4c0de85faa067310c44048479096185c423502791fe289448450178b8642fa804c5a92671401e34d802e9fef103c79c4ff38a9e30e27f4c34317e93f9e1fe83f70a513f6e5a8871a9fb321844318b9310cd288e4618a2311fd270e31489c30af936ae3ba8daa9fab180c2fe410583e604140ad4acf887e2b3a080c1010af9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9742608e75197609747f1463f88ea0c1402685150e963baa2b9c5b5158513ee1a1839284bb11d4001804d09821cfc595873914361a4412e80a109f6169c35344fb84ba11d4001804d09822cac348873f0e722c4427d425d88ea000c02684c10e7e286c12e44fb8e261c5c7be919a831318fc37041338b4a166a001c87f0982000c099818909f6149c34b80730e6a3a641858573028e0f9423a88810cda20945dc86010c063bd48358f370afe0d248fb8f508cdb000c099818909f6130429386970e6a1d3c44083e50fd621d426e8ffb0e0915ce26080030266062427d852707ca1a5c015847516f62ecc28a8191104a18045e2830b18aa2f342ce85a3209e440c1bd88131b0643e2293c9891d3113ee23a80030266062427d8527110213040398573028e2b9c43845999b461f647964573a4522dea293c4fb031204cc29384750982051c69488708a4f000c099818909f601cc26086910e6a1dc42d289c289f711d40c4813300e6461c9148475031213040018133230e0c643f588751306062444043198e9e4b3a116c0dd0251062600181890d2e1304099892d1d69062600184c1026608b434881470312484c18c92152486248c0708d6f04f633a20c4c003125a000c296822d0d2204cc3f5865510da21d443c887d10d621dc0c48fa10a9a13ec1678b15218e186c616854d1fde0624040921689f721d443b8c2d10fa24cc3cd87750f7e1b34293823b09f5149e08e80c712d513ee0f08ad10606186c057895a845b04cc00180730982474c23d87eb09f6051c1cb8b65026613040a38003125a01cc174919b0a5a11d443a887910fa21dc116901310dd13ee099800300e613ec3188b650ae61d6a27dc0030fd6474c49682cd0a5a21b443a887d10ee30b4293859d0b360dec24d84fb0b321bb4493459981023c045854527800614b48e982cd125a11ec43e887510da149c001892d00e604cc174919b08ea0b1c296900508f6060c2cb80030a5a11d458685d68b2f048c8654527872616dc38741338006364409982e704bb01cc01741338006451c0399166800709742938003026612b43f588810b2e21ea097c0d9025d165e17988751d46137424387050e12184c30a808712b6006c40088790aaa31dc0c48b3d1ca224cc84081610cda17ba293c4c102660b7c293859710f9149e23a8003026621c429382df098223cc48890c9122e165e3a7873884bb1304099819110fa1fac12e852790ea3d5443d425d800622020c8c6870e9e1cd20a4c07105ce09ca099c1330006052443e81910fd634a48b04133829211d40018073098204cc775887d0d0e1cf470690e30b4a1a9a099c003026621ec23a87eb09821a1c39e82e700e6149c2d29097005e165c83a847504b9149e43a8881203e21da12ed2db1355052623a800302921aac2568f6b04b9104e6f486b484bb232420988d482f72c543e6414980061aac23a813310e21aac8c58dd50bee2442099c0030ee2130439a807320f6401a001c17b0006190c43e400388ea01cc0a4817b24261d14355825d22da00bc20882f3095a000c43d86ab0cae255443a887117f621dc58a81328007233400188908543391c6094003920623dc8788aa1040a0d4c001877b1002297432e879a835b06540bc417b90fe21ec0bd8149035a21e443e855521f6356a0d6c17b211a21f20bdc17b10f506261c481ac82f70524256818910f2195c2aa8fef138e21ac37582050ef61ffc54d816102f509460ef860b0d6d06260c4814904a221b4157892b08ea21c4104824f0e021c7443c86570aaa271c2cc80810a4e3fd415085248a4f020429342518312052443686ab1672082443c865712aa2fec43b856d162a2b4435b882903be41120c4c86d0292248c26087eb049e01cc38e8189082209442cc8081082221e42aa8fef0a4a182430592168b3321e44aa81b705b1149e49985250c123192292c6b70d6a390c7804251829229520c4c6ab0d4600bc173873c829301cc26081490e8a061639c8a1b245105262608b1110fa21fc260807302923bac0c2802f0312248c2928928831321b43d584c100e605247758185005e0624921887510f614944198d9303c20b3416782510e7a0c0c32a80af240506263d587eb098201cc58881491dd60614017818910ea21ec04086eb0b3214944198ddf03c209fc44b8e8115a2149c4378603090a16a47a748978cba176c7e345998b324cd442741898ac2130477582cd10ea0b3c39e887b0caa1bac2ad88970a4a20cc7408ad11916182c2238c1303123c1a44bc599109e20cc6718cab23fd1eae0a4886a8a4b16ac6f685250d4d16662d586a700ce27d47ed8fa88a4b019c4fa418589822c4443e818510fd06b627d849a830b11d40a484c1162221c443d886d218e06b410484ad0a4a195443b8605158a2a8462d88750d6e2b44223818503b21e6c3d087b7100203cc72880cb0bd51496260873d10ee0b3443a8ac51cfa2a9c040859912b609be32e8d09126506b623a9243124621c41378655109e21ec3d58cdd035a39fc29247ab914a3fcc44245258a4a21dc2ccc60518b63ab435b4525911a3fcc47441ad90ea21dc43d860518b61a8435b81ad182509be23a8871098212b439e82cd04de1494436884f10ee48fc80888928a4b16dc584896a84df21c47928525109e09bc0988d3d2261149652b88a884df) (q (ReplayFast.packedGroup 6 0x16b4704892b0dee295452b84a109460e9c63383ac94af434c1c98a1b025217d21d6c5ad001638244958a550df21bdc96f89c5094a448401183a7071e0eb48c2857f043a286c017806308fa4b343d58a0c943709b4533492b8b5a382496f8a1b0c96008c2bd836b081224ac344868b07263faa50dc5ad1c12286c52ace270265286e3af85ad001611f43a380350066271450d80c301320ab460e92729437002c23c847d006a38240158029072604a43af87530f5616b496f89c50b3a19fc3618cc50af60e9c6d6821d259a28364368d111101270e5a286c31bd9262e3af887492571674370826d02511c9e43d887d10da21ac32c8726924f2ab41774925a552008a44bc6191f312096070821a8fff134c58247f18ec22832056c4cf01591eae5c888e511e6132446a47839b32080c312855d0dd51cb636d83ea8cdb0e341b183c28a3f008c4fa8b688a37146c001851e83ab07540114039800600e222bc38f08ae0f0a320cf5b0a9e2aa410586ea8c7f16a42bd45978e26102c2a54549885e10ec2a4452788ee484228bc243181d14563aa87128a1b088c79d804720cd12664a584888893169c2fa90a4882721ac71c884e87af1cb46d2425d82ca17b20a4c0031105051e46b914b1201000e0a48147000614343a48475009a14543368516829311d40a3804d00061d2428a850d0cda0c144638e3d1c1a104c3538003028e38f423a83050a1a1d24026866d1c1a052412e88c7058639d41eb441388ea000c0a3804d118e0c1428682c31cea1d2471e866d1c1a052412e85a707af0c447cd425d828e000c28687490e6a195423a804d0a2a39d418288c711262254303825d0d4e051c23a804d060a000c2868e750e921cd432a8889118e224c44a860704ba1bdc251849884bb16d489741498006051c2868475009a0c1446382c31101051e43f81490006143412e9001029209740a380030a1a2ec443e43b18c5e2f4c36f4147829209740a342c9a286029a131c10b0af9051e25684750006143459183b1028e098c1648fff0f55098e001850d08921ce401780030f06098c8cd425d829209746c880030ea2149a135ce4304d61ad212ec0030e9a052412e887d00061d443a183b10a1a051c23a84ad05931764440886d10d621e44388f730b32130430186170ff621dc16486e9040a271c4a983d7070e15ec1a4833a85933f84375426b87fe1004242425d80061d3443e814900061d343a88743076214345bd82cd0d222204436886b05060b247b992431bbe180c30b887704af16ac6f6414990f6104c001850d0292097428a81470b2e095c34686410e75095e0a4825d0a2a09ac209887910d621f491a865704ae31da2cbc413000614340a4825d04d61c04719859684bb21ec31f800304ba21b43d5c1f1005d18fe13584130f56000c286814710d621e414185551ab625ac38386030c7e302a3d5c26b08ea052420980030a1a1cd434387ab10f9104e43d825d04d60524209907b005e40ec43e475b8c2618543c7441380061434209931510d9104e001852320f61d6c017841108251d6e83d875a8293052443d42578d06095c5c941498292000c3a8886c8fd7114435a47d983ae1dd20a4c14900061d3443e414984d6052423a87ab8c0e1c1c6d08297050622242608a8d0f56196c3e1cf6f16a61ad23d5cf010eea1c3e32e91928293052443d44c18c3a395a0a4c26b0982052420880030ea21d3423a8523095a1c3c3d588ab114e181c2aa86570b160e1c53e8b9317d21a0c27384e507a6060464347ab80061d3443e80030a4609ac0a484110982104e303841310f11c3e46688d1113e181c209c6571792104a260c87b0292000c3a6887d04ba09ac4b580030ea221b423a87eb172609ec34d8003082200ac12787510a4612b489484c1109e21dc84b8103220e422a260d12914fa2e4c303854f158a36c45f18c491bd22c9a0a4c26b04ba00bc43d80030e9a21f45c9827b029109ae26088810e1e0974001850d0f5609ac3e18e2b005d09ae387825d005e000c28687390f0610d48c1826b0e2d1eae387825d0eb71454017470f8006143439c80a12336262c5e546cd82061aea31fc1030af91126001850d0f06073c39c425d8006143412e84490c7e19b40a386cd0e1e11ac43e470f8e02165c347873b03821b7c376c60300e51b3612e80030a1a1124380863f0d56165c1708738889318fc22488808cdb1a7439a4449800614343c184490d3a1f0a31fc25d00061434172873884bb000c3a187510e9a09742cbd015110109762cb80030e8609743a8874d095a18fc336884f110221ec436912910f919b64b58103256d18fe1728b39110221ec70988768b2f0b94001850d0e79130600187431101097600187430ea21d34016850d0d9e1a7482d81cb08f642941888c5e80e72e3443640038006130423a804d0b4e19b4348859d00e6165c09480d90afe0d2412e92508b2f11d4001804d0cda1a44260847b0b4e165c2ce44c188ea000c1828073098201343368b7b0d221cd43a5825d1cea0ba423d863f0b6616748cd90cb07c211f406e80d90bf6194c00e81a51ee20c144368881264e2dfc440463f84ba11d400184c1009a19b434887350e960c1423d8e7500e618fc1c981830b3616d43788e63000a03644388b4d24861fc4436887509ba2dfa336c47504ba4ca423a8003009a) (ReplayFast.packedGroup 6 0x5d413b4ffb8cea0b543914cd58eca33527f9c5570dd511e63a6903c877f11e423b800b06da405a1b0c38d06c20efa7f5c02f024e42bc34a81d09fc3049c600859c93f315f42bd810b13f13f762a090690e26102c3264fdb8d6e21f27b8c40720c63dc27e3c705123d3f0e45b84f911893f0648088e909f2236a7d6c2dd04e11d765168c0f0eba0ae41208fc1044600dc7d64fc18572090494782209f5b21c42438f9b90e63df62648874981f090423c8f7d0572303c1104f998cb224527c0c5b103ee054a7bec949048201161118221008a303e07d8477001524961208c0f136224927b8c5f10b353dae2558496880719fc31686e1080617e27aac4d311ad3d1631684670db93cfe84c82dd065104be2e38013025e0562796c8d309a6238a345c68b0d1200ba78dc5470a8a11a42544f098d121d3c5918fc108660edc86689a09dd70e3c5fb4ebd91c2218c47789171d77133453f4193832607ea75ac0d902513ab6458800311413a8e54a832f091117862f084b69d331c840dd87249cff16b42da8dca9cfb17042614e778b8628aa73ac1f10e923ffc731c02f0a22400272bc04d10e6220c6d288789a6b3bf4441479995aa1e641cf4bcd84861d8c37f4b638a063b1c5e646af8d5e0c0a59ecedf0eaa1c5c13d814d167a1ff63fe886c95e7372c44147e993121cdc21d87388a3b090c4ee41998fd2147400282af15e635bc0cc4af38a3a01a44fa87de83330abc13b92cd03321f7a3f4c1ed0e7e2d8c57982cd0fd12d8e0f6873f08ea0502579c51d000a0abc4fd803122223bba377c1e1047204d228ec1ed0e7e0abc377851d0446450c13982cd060a1fa64418ea710e514760f6851d0dde0c143ef87530e7e1d5c3aa82af048a1bc43f482271ee2450c5b08277155a17cc0ba81290b3a220c56ccc1d25f51fa615781a32626043c7a0827714aa398c00480a1003e2d841778601005a0fa228ec1ed055e1fa411186f30a391fa63ef86470c620abc377830522862bcc966451d855e147400887df0c621bbc18281ed0ea61cfc3aa82231d0e1bc4081857900160d1460e8c87078a4bdc69a46ef8fbe07b415786ef13ea1914023850d1d0e1bcc2bc84968ddf39d43ef81ed0ea60abc73b86ef0fd22d8c56c80230c9a011c0ba8eee95b307b4206840b08ea395c0088ad90de20f225b1c1ed0fbe180c3a9873f0eaa39f423a8e57183a11dc56c86f118ea34d443c925310de2d8c43a4e7d927a18dc0238fac8fd30abc0e280dd17463bbc023893c8ddf07b43a987570fd20abc37986ef09420884286801301b64c4c31b8179038a056273bc1ed0fbe1d4c39f87570eaa0abc7a08277014239dc11184751e1139de13b80a11e561bc43798a5505de444c016929508ee11d42ce8f4b1e123bfc24b4e758fbe00740cc84751cc70abc7314ad9855e08841118ad92626011c731d09d1e81395e157824522de4aa4111850d008a011c31b8def00ee00a405081791e81391e43d8db110ed38f630b8b7c99e73f746798cc69c6713e46524e2b9172181445e4b839706232a714c34d12a5389e2728e1b8c261c1214fc2170426021c0c7829e9c333f9c2424d0d801a3432709c6e904061dec622879b0cea1632706c4bb07ea1c12404c80908022a34274818d151d37de2818c2509360cd41ea4de9846234aa6dbc0ab1f8536b60fb85c916d536962818af69b2312843f84d83894617146fb4d459ec606947744bdf88c62f7a694cf81096d344600e816d20e12ee61228bb8825f04bc0ad4ce98812151a65dc8d709ba247a5a4ca1b04da1a2c5a44c8798de319e83685a098cb04242bc868498bf1d8c2518eba989310741ea4c0789fa13d44418bd3800621ca5e5c87911062c3632f8afe92db044c43a8b0d12da13cc73a8882961b2c3427e8bca979b1c943908bf310f60b3432a8c170a4d2f2e089896d10e92ee608988751d5647ec4b6c5ad138a25b47944bb39de61b6c8164bb1980e247a5c6c47b08fa002c0918c7496ff13345b4c47510e52d968f788b096a7002463a496d92da044c85b847510ea3534440496d82262d14001874712da1eaa5a6c35910dd2d165a2830520ee044c3d585ad138a30747948b0c968b16b44e28db7161b044c43a4aa7943a220a089c9970b5a1d7c5618113001238a41a18aa70cfe167409481690c012a9e1d68b0d075a1d7c2d686f70946127c438887710de2a9c53d4b0d90ee2c2e2a7887a88ff21b47a28880822716b43af8ac3138a1bdc251847f0225295613b8271014239da4abc2cd04e22cda23fc39321a600b452a41138b5a1d7c5618e290b5a1d7c37b849f138a166c2d086550d0e1a244ab847f0a1e044c9904aa79816220223fc5ad0ebe1bdc24f800508fd262e438887710f6194443746c39b9a1c821d6c5ad075a00240818cc5131604cc36186f7154e128c24f89aa954f262c09986870caa2976941887493170dec52e875f131529762d683ad020615fc7048a710012271437b83a721a60e4c52ac68921d1262e3a3898a9387334c5f9498b8cee220a1d6c3ad13860cf457e8aa70b5a15ec361905702521d4c3a3837b16161d7c4e291b114aa044c4c58a5d1101262e4c58aa694bb21c426e8a0c94ab297444149c38b5a04cc4e18a54961711dc1d64aa7875a16b4561834514a929765ca887294af21c42698880925722bc269889e875b))) (q (ReplayFast.packedGroup 6 0x11244a48e0500ce11d402685a7098a2b3434990cf0be911267028475009a169c5a884c707ca17c45d98b0718de112425180d9005e15fc05b8d7296a3143c28584bf159b00bc85783bc889300240938448950332ec43a49499c0a01ac4b590010c622522534c27b1049296e017869314b51d763ae871a94cb148c5c24a63838243524d1c083011614aa4c8cc0f04ad1e563ca891892e315142a5851108d91e5600188e08e57000c3a488e1099a23ba393c0a5162d1b064758d0f11e904be2e382471da21d840fb84a1025e00b498446a7815e14ba352cd151522216a1eec68b0b3d0f66427822f10d90c4649b886c8283301c43a404b86224bfc025800302820744427888118163c9a0a1c59d02861b92188c04b000605040e883d90622220479388531a2a21a457d885087b30f643b18d6287b327cc026404b809a16d40018bb91e5e091423e86a50096173c5c484a507660e34810800a809711f402586a7098d012e0268bb90b6a000c4b883dd003e012c1ec46a788fa450c77943d987b2002a352c04d1e5e16d42518b8c87bb000c1ee89708ce721ec54088768587235c48982c312310eae441887509fa1c9a161c8c51b6224020e8c47d08ea01340018141058629947f2875713e6180c38b8a2d0ce611ec00581d10b660eac12a8794875711ec53191ad0a16300456641d188ea01340e8800302820b0c5328fe508f6002c3ab871713be102c4f98a2d0ce63f841d5802f1d3644fa1d5c02b0b9e2f12161c475009a000c0a0872b0b4e0b0c4fa8fa90e3615f496d8b50858711d4026872b0b4e07440018141075625ac00486a50b9e17d416184c71d22023c0488227227d1a9600184750e5601344b580090d4a169c0a086c10d4e019c0178fe102062cdc53446c188ea000c0a0927c8d4b01342d387551da61b021d5c1b108ea0134001896b0b4e002488280fd1cbe048c4d1901720be0eac352826d02a91cae0d88475009a074400181410e5626443aa8cc916c21c6c04884c708f646c400591af20ee475a664c00308ea05040d8872b13221d540e891d7036211d402685b500060504664896b1cbe048c352905e8e5706c423a897b00961cac779c3d912d125ee00f8b610fcd1cae4b484750096004402690a900461cac38b871b0446089c206840b0de21bcc06c83c916a51cae23a804b009a074400181412152008c004897b0b663bcc90784f30a16143c1c992b3166e220c32a872a9de706c46b1c003237533260018029236201d24bdc475009a000c0a0800912f6102c3888cc9000611d40a0892e99933b4c9078e9b0a1626724bdc4750006050428a892f966e358a0e8c1b108ea0134001814120061c6c7f28ef312e2007c1ee8b510096002c0e883d9848a24ba0e8c1b1000611d40268ef312e20f641ee800b200614540a08fe5098a12fc00f82eb12f600bc0b48127264607425edc8a917b63322779d0030e261bc423a804d0b4e16d42d9871b000614547f281411de61f9c16083dd07b2012c005822501b20e4c99185a2a00706c423a804d0006101c4b885b50b4e19340d287170eaa1bc48de8ef3836211d4001814123ad25c64b88ef30e5925c621a86a5200600a44b850f9915622a44588ab711450dd61ba87388397072c09650b98b8244125c8cb9114fd1a7e34f88aea16f10bc2a04e699cd240ae04e85449c47187c7114e698a8a40ac05e41ff8dee39a437d41d183a2037c0cd81fea0ef048c82f4f2191d223b430288ee9d93218c87c885c9afb18c42bd92151a0a479c0cc8d7c9d8b13e45bb4c3b915e227c61d88a289d71fa428d44298362127c27586fa836342dc83b84290362171c419886b109e20bc321886c954b12045524429885221da552c877109e20cc4388b8f10dd266601580290d511d4e3388934836306c43a990b90df22a945078717057a09220d8caa5141e1d4c38b82bd1e421bdc85c827b0362127c921913510e106c65528a0f0ea61c5c15e8f2103622cdc85c8a6883631d4c85c8f2124862a945078717012a0af431584290fd206c489791310d0e43c20d8c1b11d8a26620d8d02d03622cfa752cec9205a3a9289ac7fd109d44c639b80a50e6944be017851b0d1e2662890c2e30651447e44d820110d106fe0e681bf0dbd444e3a58fbea1f321546d88856999b10740b2cccd02c940ae00f902aa1c716ec89050cd8e1212e413d805b04e9432611b8830a183156437580d30b1d0a0645f88bd261a372213fc2cf04fe0a02633cc670b3542fe1b58012a00f0b048034b5f96be13f4001886883fb0914084825702b6067c08481fca13b0024910507ba3ba1b6c77c4b85970a13d44704b8580062e1283ac243218141b60fc86e0a0cf3d8c16089f51dd1416e8a18e868087010c0055045874a447a816c5112059410639f903d8e721cdc771843b8876146a81dc7490ded3a5e0218069044609cc04c82431d2d31ee3148c7aa05b144c0174c759df210d42fd4041808201625eac5f50b4231d48e18bd48d8f1b24363854b013e15022cac009000a3a442ca857ca03f3b0476b821b0522383a80ac66126d21ad21a8ca9506a2256a809cae1109d2b562fd8601080e0fa2547c293151d045608a8ad49883310424d50118616090c18b8c1504e533ce0f08b270c0633ca177c27704e20284177500796c21c52744ce83090a0d5401d8e88a003) (q (ReplayFast.packedGroup 6 0x44827c2c4d70e093d366d983b118a93cd62d881f71e861b843b290309de715343758a031d7b082c383456785263a12241c567090538462438e1109093a6e3aa8ed29d2f127c50b4c818b4e12841b683c507920e3c73149ed893e27b23ccc4a11899036606c810c847308e4006879919022922748c7631da526f62dc89bc9cc74a545154e5f8e9210a2162d35909fa0b1272bc4fd1e9938268ee86ba9be73afc4434de78eaa10a241ec4f910792cfe2e48b3e9b13017c25c4c039806040c2934d7389ca3e142424d639f0e389c546937d1ac339843914d0f9cb64cb2685ccc90f99337e30d828f01e2379a664c66718f30b4c3914c1ba05a1ce2600cb110b6227bc3f4872686a330dc2b6856b01d20d425f2ce0513f1106e20d855d0bcd2f166078dec9773072c6f9812c884b337c21243898e020e2254cc70115312e362a69014970b06c48204b35801242e2547c00922091b4e1178a8e8387070c3694acd8d2217e203bcbe503a101a677d81d0801701a4005406380c6002a036c06d001500d601a800a806700cc00540318062002a003c00700ed0016002807694c7210c45d89051492229a51dc92b11411b660b8862914760d16301863102e20d144c686d91cea10b481946d98f561c1436c443d887a239a4c6c3970b8205c4314898d093e40ec51d498d872e0efc2ba48dd89ea4b2a46cc9051f1e22fa41ec721263247923f2c095011a400221ec8e111ba23646c088b4872f10f41cb87e4864316fc41586f706420c5c04c443d8af218a43198e05087a26341cb81710c62180c41e498d8ec6127c05d8d0a907b20f448b8909232e230c54e88f2907b220c43e88750e0a133483288dc887b18a41cb860310fa220c43c91cb10d90e5e21e863102e20e5c1a287ab12a1204e032934a8e173af445545798b7e12841b680111bfd10f61a2843d0e9615e4378c249105915e61cb857582824b2a21ec39702e218c430189c9087a1ce4279888110de2a0c46e847396fa23aa21ec43d1ffe0b8c01786970e6a13cc4e492ca887b0d1431886031102310c4c386970e6a10cc4d38526872f10b473a863118f10d1653181711c0a18cc31886290c06382400883971e7210b42ba9113087a16fc23985270f563a5c0058341068a0f0c21f88750af2299427a883d164e22822bcc52910e911ce0819019182e469c096443d872e298c3198f390aea10f459a873c887b15e4319862914c60e5c21684731e7215d47048e0503960b9c1728731203200bc74b800b068a0d1c21e457994c60e5c21686310c663ce42ba8e0902e2180c39b81cb20322b322bac6990d2e17cc01782e704e110b63a486f305ce0b9473143979c12298c70286330c520e5c2df857510261bd43788243085a25c404a8093044d10b631981710fd23f5c3188603131a2b3439b87350c02029485743979c1205c470286310c52180c1cb8243085a15e45668103213a426c13d887d11021c2c436886f10ea13342278b27107926360b886310c061a642f9812d131a2b3629387ab1fc5263608180de8af310b41cb824314c605c431a8e050c6618a43a4903b0fd2127c236909d1fae15e4379c7490e721cdc34c902c8af3090c3a487e920d6180434c8733005e02dc2a1442d94c610b4251903a885b0e5c1218e090022298c0b886330c6218a421686f31312263425088710f562e342bc8fbb07851bce314863314c60e5c121842d1c1200440b88e050c622e145dc86f318362b325dcc9c90e6e21c43d5843b0146027c5c6821d043e02625c6c57f17130d242424b859c120044531873921b22b363798f4a872f38240088a630c6618a479a86fd09863cdc37c85790e92149c252842d07860d141cb8bf5159910b6237842d159b262486c4a6382e218a451dc88310e625a628192fa8a87150c3798546924f023405b8926929305d40818b75234e0bba3f5c4d310e11f963148e5710f917d641f84f91079162659b888325761c8a224c32d14c60c9a1c4d3031ee644e444f417188ea18c40b886031ac109ae51d8a5a82e311d400181710c6218a42918949095a381403c86030fca09ac44488d511ae17d4466426b8c0618a43188e0500f2000c4a4817108921f9429184ad04d6226c48f890b0982368c2cc895b102220141c48f6f0a110e2624d8a83071216243f5426b940209ac4488909189613046d187cc84d7280432f89d904d61ad435b81b70eea1e6c4018a8d0f7e11440ee838521820472224c00302e218c431489491c0a01e430184490fcb245c48c88d1120a22543838705051613945468ffb14021dd2224c171089223340b88631121225244488e0500f213046d180031216312c3f286650f991f96001890b0e42362439144498c62000c2918949095a381403c86030892222446a88d70beb197c35a87051b46446a224c6030c5218c4702807900062524224447d9e6e010c111444988922204441865f1fb61c8461884c11b46350c2c844499132226c32f87211fb630c438384c10fca16420b8c96b02e20f942f88449005e049c2fa444982e217c41f2847512d600242248e050c6618a405b850f214a036423e89ab0afe166c1d283a70a8511f62d4917682e311d44b584490c6a2524702817108fa180462a85f50056142c263808d0b46425c21593008beb0024852447d8d264074017417182e20ef2224c47d12d2) (ReplayFast.packedGroup 6 0x2c644a280bf11052c6e3f6835e928b306c001894510ea353443e922b12892c3e01680290a361b3a4a2c655161e2c6c4408c1b1656251405285cf0a3533b659587271289324e2cd8c4d86f60e8260dcb1911052e3e21b8b2a857f082415f44c38486130a58cc87d0cb221ea587c87b229a2c6c43e8b19110619544a2873f22622cac2da85a7017e146c5878b6d90f621dc4198b4f9982213a587c02d0e7e2c3c38b4b19963205248a68b190006243448889130cce199423a8aed060a21ac597c7750b312c6643d8881163221f443988b5017e21d258cd14d11052ac624f8a10942f13646d749eb9142133445748c7969e242a45ac4cd14f91d268cb89088e67169c2bd46f38cfe17ea364c2991b3a379235cc7511e2a306a2e8c7751cc237622a4c4f509fa3ab2028c37d0666014227bc36d0b7e12841e483c50856398a236c3670b01117627a8b2e88831334982442d89ee132c2208528875320cc4378e8110d90cae01086451fe10c768168fb48613041c0aa40bf86560ea473a8749063a02fc37d89cd137a1cd439c8ffd061215221d4c31d017e0cac73a8749207616fc4e6902d05c21cdc32a83a910f10cae05f831d207616fc3a489cd137a0cac21686f3068a26248cf902d1cd10cae3a4831d017e273443c80bf063a40ec2df886f10f602fc18e89bd179221f20f5c6631d3d02fe236831d0e9202fc34e869b1cca40b4815802e817f11b418e874920760cac39c81cf017e1a3436481eb005d02fe3a4831d0df640ec05f846d0ba2091c85b8e68865711b43998749156202fe35c884f08ba1d2418e832b08da02fc81686990d1e144c43b8a171102401c05e87170b2e37ea22ec749063a0cac23680bf205a0724399851308ba09c479c90e108c6152a35cc20908bb1d2418e86fb13d60924195c46d017e40b434e831d14221a640e487330a26000c3bb827104f20a9c0038005006902fe236831d0e9202fc8ab86fb1daa313439c921908ba3ff205fc46d0d72073c18e87490df627ac05f832b049102fe18e87490d7202fc3a48ed519d91ae63a4873888db1ae42368749063a2844351886b10ee21b458c888116da21c4463812f1169231e3a486b910de231c43c91f50e692db643780031d512c663a4846d0d7206c472f90691c2d1ae63a486a3063a11b4508903b0df6091476a85b310ee285c58c84f31e5621e443e883310da22042a681e10a2a41a4301887b0cae126c1bd856b06922db435c4b199656220250bcfc910d522d67fc887c88db11b443c887718521d2492186a38e6e1cd4172902c88db0c7450b887708da231c427887b198221f2236c31d207616d4419432b83321d2418e8a110fd214540d8902d0e6a39a47ee8e9b0c721a8a18ec49f0656231c45a831d10e2044c2518b18863b0cac45a8113063a324c25187491efe169c121846c916b0cac72385ad036222d418e886b093e128c3a4800310e221bc4278d83171e21da723c8b50656231c24f84a31c2f21c458cc86f17f621ec3288876916b0cac463831d1926127c25187491efe2c6470b89890492391c44088b510f9391e2d386871cf631bc09e91c30afd385e2d382e113e631fa58cc32b0b4e1d247bf831d1926128c0d881b508db262458b8727013a150c539846c86570cac18e886b093e128c3a4800310e221bc4398879163221ec73a886d208e31f44404b19800621cc63b8e172486419c440432b90ee127c2518003163206c4437887110e60cac4404b1990f2128c24f831d10fa1d24438886f0a9a1bac58c8e47248641a4440431d99260b9c172802f0e9240b439a868d10fa0c7421692d11d113b6e119884e916b1c0443580030dea360c00181311db622d44cecbd518fe00b40148127133a25cc19e8c98916b22d443991eb09a625d46a7885c98ff31fc5ea48b5916a21546a788b29db7237c4678d4f10c13aa64ba84d310e50cae2698974856b02e4193832b056a07ea744c4a310dd324e6498e658e920dd270bc4d318ee0814744828b0c2a1c32649c87909461d246494d83910221cc43888331a9e2b0c4274c938b0a2ac670b92ca86eb428c60d431d8e920dd418e902c93d7128c2e5903a82df372c429412f981621dc43d816f025e2ac44f588829563127c76888331d2e21e4754901293d704bc24f8ed100223a5c6c18878825f1d8409785ad13e627ac76d8832825f21e42a78ab110663b4409784a10caa324a558c8791cca2ac44374e65894239941218edba39e213a0b7c87710f6153c605906b20ee0044124883302de25b443c8ab110de1714250856b069237fa558c8750a9e15ac5588705069a138c76d416f80223a5c24f90970b8a21bc43c917911061c04383827b08fe405c29384790d8e05ba84bce9710f2127c59488831b0719a455c8a3f06f6360c4375077a0d621b46058245126e213a835cc0b10ee21b449b884f1f3e21ea0dcc58f0372162a82fc67518f1410662f8110934713d42668709031e268c37584b9151a096487b50338eca07dc81950398c2a2ddc6a18ab8a06711a481c4b9f89b22e7a7f1c4611fc5405e3a68b41202b40b439a4fe58a263f92801c68b1432167a7f1c74f257d2ed636f8bb50d513abe3b2868b1d5e3f8a7f2c2e321c93f8e345802f03de1b7a7c0c0fb1f013f6e0fa80229f7f40b439d4fbb8e9e1a1c7df41bfa0ae06fc75a4fa98172)))) (q (q (ReplayFast.packedGroup 6 0x2243c987810a4e1f2c3d680c702ce21d44eb80608467037c1048e6681bf0a24100816f0432220c58f822b137203843a589cd017e000c3808e390e12063420087ab140a1e4c3c087b90f5a149c3758bb90aca037c0ae826500c2275c97088ea8433091c5e3416f846605bc3b182190dee08246fa4219903e08cc0b787630432127c10486fb048e2f5a40fc23302de1d8c10c849f04561bea0b7c6f7103e08244558e390c2e180c45283d9041226e4070857d0b8205ba37bc2190466207c37b89810dfe22924c0c23304323a5c40f86f7224a229a37bc2330432127c1048ed10dee2f5c37fc49f13791bde1048edb106508ce43a828913ae21cc23a82198512080410486f7046621c437f8d1d11d238e430186bb01c2260410c46ff84661bfc9578bed0ec208cc9578a8b17db1c048438aea9517080414486f7009a21c49578c1d0ac208cc1448701049e38e495186030cfe3d342fd42338dfe1bdc02682090ec62a2c11988cb1d2227cc5e6c5a7133908ce54586ff0412158495788d120822f34119883a95171bfc37b804d17da4abc545876304020a2437c8c1d8b5a16d46a94bed8dfe1bdc0268a8b0ec63dfc43b4a8b8512080454546ff8dee013440f82890e020804104824f1876227c5f692af115616b43af8c1d15161bfa60ec4a31b7a22725f6c89f009a16141448201049e22946538bed115638e45c9860311521ccc2be80e123ba2ccc8f3822b1c392fb63af8a8b18ad2f361448201042a26e4104803d22c528de3d58aea93a73a54438481f840224dc1688603262e05745e6881f0ac2302c5f686f313a630a446649d385a224dc4e98201146e29fc256807f0802349a4e9c9370c060b4498b815d179a207c2b08c0b0de60bcc4e98561040208241278c29244d274e5e685c7183a1d7c4e94c1d8e3a30746524bed851248f240fc937179a1aac10082d11aba29fc2008a3700fe1e4c40f8625262e178c61c4bcd926e29fc20082d1146e01fc1008d5d0f261ee411789b901aa15943754bb18b623d0a2b2c5651a4929b626c870894bb15c42b683571bca389404181871519258e23b91c6929308fc42647f587161fd41ae49278aa619de10286ea8b2b111c32d8c5a8a7f1e043c787ad1ef21dea25fcbb10e12247a041c083010e0162163c009183506863099038824f06846e340dd80ee03742d992a681bb01dc95380dd058e1eac19080771106220476c8127055b3e8c8994127983a220c57a8c730b3616741c6803502522ab40b982ad12c5037619082c700ee220c02683050b660bac2ca8655163225ac2ce80dd024e433c2fd8a5b07c2131425f8653014e007406242c790fa150c03b8011064216cc76984a3110619dc32a8b190b3a249c182896b05d6049c8678a5b058e131425f83c90a7e029a493c077110221c443988e59be2414a33bc32111061b0c2cac6cd11050c8603b83210ec63a4451692a68643476c19085b30a8701dc953432180ee476c95380770486476c52e86550b3a3edc536896b006e1eac62e4077910616fc05b832100ee16542a18677183a4a6233bc4a31799150e05b85950642150c44145958b7e01dc05b82431e6e220c0268e91190e0dec33b4077816e239403b45439d22150a03bc0770642220c2ca884f0def21c474a8872864302dc37b832111cb0134182894910d50c8605b83210def16fc1218f370dee0e5c2be857b02160dac1b189b11b5e008a37bc5bf04863cdc7e58c87071a0e9c6ec863e8643239405b85bf129221ac4938af51c0a32646438363074e002c37b8fcb20220c824a4c2551a9a3b4a472c5bf072e249a2cac8e5122e3b1c48840b7816e01dc2df8883109e09246e5886b060a165449386d91efe38743b649278afa385c2bd459580ee02dc12488830a86128c7e58d12816f220c05b8b190b2a1b3618292f48b2b220c6e680b722c9162646f84d3119d150e60e8bec816f16fc03b88830b1202dc3b686f70df216542a1886b15ea321c1c683a71cbe00d42bd857f1c0a087455682730132027452d459582e21b344b54543983a2fc205bc5bf0b12220c4938949020615f47f08e0514b600ac05b85950b7e040c2bf800910d63874822931b0a8525262df8077124e2cdc43580110946391c2c48e1d1d8625ac643838d071e418c6328e5f044e2524085802300c600bc34a81690bf6180c44087051ee628ea72fc21f008638142be49498022391c4a44c65910608742bf857d208a381404a854309e61c924a4c227021647740118c650a7e0262493c5bf0022128c72385891e722524643838d006600d44934e4788c60dac1e449279e723c641398023124e02622c4c3970b7e15f42bd810b0206391c1b5802306c645fc2c48f39001609ca723c04d1df246624b9cef5005a3be22cacc870b4231bc4b98595203a2bd270bc81906d60d8c60d4077910616fc70b807718ea2c647238e5e98eb485431888190af631d42ff4e5f983a1c82723c5bf0eaa3b0a03bce1700ee0c1489f4e178b7e066470b918f03a1385e8ed8f770b7e06641d592150c6247742bd8ef906d60d8c0168ef5183535f62d38d7c9bb318cc70289b11b5f010c9274b1d9f960eb458e82489b3b02e479f4d838a4e05d44b190009a9b1d8c12a4c1b8bf617fc21a83e896573a1443849f18ec627c24e4c245178d20b64e4882d0eda091c00884f6928b) (q (ReplayFast.packedGroup 6 0x48c83c46c38d9a1b0a3c3c57f067a26aa3c1cae910ed178e2da86910aae220400185e310e51cae1668b7a8bc702fc789814110da166686f88748aaf166c5c78cec801f1e1c00745118e0e2a1439144ef88c22edc2a0431d8e9a405c5a0868d063912ce08482208963002c01144278b7a28a2202c03d14c10ee631486f285ab4854318857b23ba10143f3428998fa06c439f828918ea11d405b8d7c851318c42bd92150332463c83d41e39862078a117c91f2382409a0bfc6b70f861f620a4c89b00a221a206bc0d709b2135c3c940d78e121c1414b86210f2501fe2be805381fa149a028c05100a6220a030c49d1e1d014e06f887f05121c240308237140a080402982890e1238e420088a080c3014c71c818d05121c242008061077208d45028f0d1c72037c10086eb139e178c98b405384020a24029406185120804030805380a62cca030c061051201443558e590e1238e420084d90f261ee410086eb0aca0354441406180fe120414480510e1238e42008e590412035c0308131046a095450285231a81018606b822f1c72185c14487091cb22e4c03040d781be01fc2408d3111c501fe06f807f00a2234c2cc87c50f4e177c48e8149051238e410082d50dd6035c130407f829201443558e390c2e39641448b930e1208bc21388d701aa0186030807f243605fc0658e790f91018671c82890e12100472c8b930f021e4c3d687cb00c1109e11782891726177c2cc87a70f8a0186030817e85ab177c030422f85123d4a06bc2d501ae333a0a4c28901be01443558709095a3a1479688d701aa3d4c144870909b238e4200820111410146144800309de38e43848401045e08dc4dc8a05031a1e043c987ad0f9601440a48b9302fe109c030414991c23a1446840518e5613bc028822f046e0a243848a051c7210044dc818d0036208429184811a8212c4455851102921892258c2890e1208bc11b8a051c7210044dc818d0f261f2c5c984b102ff0a241008261243606cc0bf44b19c721cac1178237137206341448709140a080420084810a46350437580cf22020a243958051045e08dc71c89b9031a1c24502820108021e4c10a84b10f72159430b895b0f7a00dc2ab8cfb1ada12cc0f08d3d06060b3c02b8c8c89672294527889c896338e41178237137206341448709140a10043c987b90aca0cdc6964427851208bc11b8709140a38e42008201137206343c987cb0f721bac2b280cf02ce12c442c8d2c845f08bc14484ef0e02037c02887091c72100400188e309b2245472c895b115a1e0c167893308223cb430b88fd0412093c87a87930f9644a43018201137225f40bf836d102e09944608655096612c42228426845f037c028822f1159228647386ea8f0713bc38080df00a2000c71c89150c2e23f4104824f21ea22b4301931702ba17ec2ff86971df208bc4be468f8ea23ffc34746b98ea21ae4856869b206916263a886912159014606f887f0e561d4427782370f0640b40288b230b1221f2347c751215a07c44af4589851239643848a05040238e4200878f13721bac067877b0aae21e2028c72b05120804277868f046e085401b89b9000624348d98e390e1239642008a050b121e3c52788bd0dd6033c028877a8f070a24100872b09de1a3c11b8215006e26e400181a90f06243446f91b31c721c2472c8401140a16243c98a4f0f9622f40bf86eb04ca033c4739101001a0cdc67d839e8f071cac3a88ffe8e4f234430b88ca8d1f000c277828917262384288c2891c72144438444ef8e560a243558e390e12180c20084ef11b6176430a8c0b13d61a3c502875b00362084393820118da1baa393c61508021e0a347c74d041208ac11a90c903ee16f47f186df0d1e00bc1718eb68a23100414482010e4e1baa277c9eb09de0a243848e3908021aac100823115261bac50286c91e16033c3c78c6d1e1913be14487091c721004301872b0e9a000c10088a10dd628dc39388a90bf6057428884ef04bd144610082890e5638e43018a370e12100400188a10dd61c9c45487011476144428992810a4d1c9e2ae86150e4d28de3408687115231dc453406f8e9a1cec037903493d7037c43f48db8e56037c10088db13d6243c47c83b9108a43c42d88fe51d5d27ae39589cd8e9a1a04856498189a6232a46dc72b0e9a037c14482091302038459988db046e243a4c0c72b0e9a260417182e1005e40b4037cfe308c201ba4c0c72b0e9a2604235873b0d1a00bc2be874d01722efa4c0ccc50e561d34288902d0d1e2e0423485330b021cac00183491df217e44818e711179236e34085fb1032207e2de8f428fff10cc77c85808e4f327c2f187268e571cac5e94727a20209920a4c289040208c478586ea81bf1c9c06f8e3918161ffc05f8603103e052430b88e91a96236a473c18d21ce159240fc0bf0e8e207a0b7c7ff02de0a244c088e71d0a235a4c0c7ff0e0202fc51b481f94961a0439b82cd014a4c5c28d815d086617f206fc0df0fff000c393c16f1105037e06f8872897f173c39340df851205bc06f84bf017e1cae57586f7899a21d225fc70111ce12fc24f82338ffe235a0a4cd8711dd037e06f86fd045638e44dc860301c215f206fc0df02de0a2438082010b72170444181491c721c2405f840104661cac5c98e590dee085480789eb11451bde38487010f56) (ReplayFast.packedGroup 6 0x13741d9837b1f4d0e9e37c85b302b2220c380848100ee1fc45a281410e4219542cd859d074e325a37cc5b310ea2b5c2d9815910ea1c0424084dd02821be476c80dd060a21dc3858e3d10e51be6441848109ba2fcc1828873172a0dec1d9ccb10ce505664b79043131621d4441848112fa0c1443984f912de08243aa85cb048e27ac156826b0df21bf416e872120a219542cd838d076601b40ac8272855b21d426e82ac93171d54380898b254e27ae43a8883090225f4182887309f2172c26e81f70ec231cc642498ba08625ba4bec86b10ea34744b7c755090221d44b7804d13062d14427496f8eaa21d4439896f25fe1f6443e496f8b961c044278ac30eda220c439875509022d144be88788eab172c57344b389662bf41b589b08e67178c116451582e230a48f38732818b024c062442991021d544b785150852262a4c9cb5112d5262e42780bf0eaa41a40d8894511060bcc361451592de14544408755085221ac4c580bf03a221cc6a6888293172cf443845159102264c28a496f9102264c4f585158a2a180c69d896f1bce262a4f5c88110da27ac0da8876933b27c42d389ed133927ae03488731dbe06c44a2886b10f621f42a7860513d52996764886093d717942f383cf07a22c7a4edc6eb0bca179c10283d1079a057c4a64993910206c443e89db1dbe21ec25189930b96276c41984a3132616fc43b84a30a3a2d3a4edc75509461bec4c985cb0b7e06c41249069128a21f443d88770c0a329a4a1c06d04e524561ad84d1090923c674c893291c7398454648d99426250a460c4a11c291fc62df88c10fe208644f548c18ec63b0a3aec4a118d908b600186910b3a166c1c7838d15aa07160e2822c8e73335c39e433f867e15ea2fac86b0e3a09522f4c5a70d2242146378b07175e418c2fc90bd0251173653288ee887b0db425083c48777181c5f484af0e090c6e166825e83fb04242da89db03fa15fc5dc83bb02ad0aee39c873505ce1a345e34285a0162c547f38f6680733bec76f8039050a18c449e8637008e3eac7b5428580720ae438d40399df63b7c3218d5308ea00e44788915120e2c3447140398c863b7c6a98039055211d44968efb22aa35bc301843d0636236201cc75d1aa6004c77d8edf0c860bcc01c8d6f17321c6c03c8603050a23c448a88c11b02241a142c2bb050a357443142bb910e22544468d8111210a161008285117e23bc48288fb1fa208dc7fd900b20fe1dd41ab8a8c850b08dc62580d5050a32bc45b88e911d61ad435b91a508962562142cc4b13fe1dd43e782850d6e1afc32f844f11750a1614281e2807330cc4968efb1dbe00e404b82bb227d0c6e3218edf1866354c77d8d5d0b9a004c49685f505760c6c03c8b988637361c17985e9189635f215dc2bb06360c5c7ca4d87916e2c3445d4d7da0462bfc35a872111d223ac2258ef1234a256a6aec85b10aa345c54e45e9895a42cc6ae865f15d62bdc35a8fc11f86112c2f44d5da16623ac45d8a9d13ce29763338a468beb08dc2fa88eb117623dc421844f01de003452e86be8beb12b457b8fc115c217d26a9c92d11052b660db8a468ebb24b4441892d1dbe190c56c459785721d7204bc6310af60dbc64140498e22025c0d280230b2e102c2a0809f0a4e43847dc804894d3125c01b858114d21c6a61ec6e9040630f42b74cff846a33fa6a6c2d11d4d352e1c7845f078d34e614a8fa50e0d34c60f58c8a9a5b05b477748df8e9602fc4f4931511be444a693ce3f165f312c5974d25a27a11842338d9d005d2cd65ba85268c9f199449943c5a67215ec1e483c514e6193a1e2c57b07920f143198d3882af2cd40098156993316fc2508c989a27206480d41578212170412281fd02ad33ee2d38ced964612fc7654cd7805a00a428d43f987f20dbc4924ccf848e39f2653c83315a221b264cc36d1bfd0a867b282a098eb18144524c6d86da16fc6ff83bf00212e1605f8b850e7e06c45e38ffd22613196057920898bb2c543ba4c5b805a1a348364c3b8b02335c2bf4c2982e2382260fc6930c01307643a886d10fa050470f4bed8eae09225ebc2b91c752f1e28d802f243a1ce2545cb530a4d0c261b78a8a833f067c1844b5382462d4a0c4c01d0312066c4d64bbfa57a01225dcc1091e5e091457e849504492e3e85a8526970f47742c04b5f9e020c0a599c23d01623c04180827f06052c7e0b08163126906ae0d5865f1ede1c820d5c1ab1266197c5f486830e0e1c14045818107e6256a0d5c65f0d6e06ac5594aeb8cbe30c435b4a4f928a293a545c63d0b052a1607d8fcc94cf022c6a04a619eb621ea527cf99121d28ee3318e34946f18543098a8c940b307c43f49eb905a01da4e7cb87119915262a488a293733e3c43949ab9b4a21f24bec8771a3e140c5bb8e990f42200424d854d0a06134c1c38fb307aa12da48ec2a31f590e261c4870491c31cdc13c88df814610ea46dc87714f621ba3fcc60108662b52135c5b704d5064e0de819287171fe41c548d3890e23520bbc00902ed018e031809882b7090425982410b7a04240fb815b136218f485f85828db31d7c36c91850dba118477c85f891430d2469741c18b5e299c0e089ee90b32d7c42d43df82ea05b4036806507be008a40bc02905dd1f6671e88768f93134c3c1c78311011b363008f710bf5056618d815902b6))) (q (q (ReplayFast.packedGroup 6 0x4f601a88708223140c2a6849b26d64dec25b8387184501de36d84fa80eb077c711404b96323bf201ac481009604f412180350ec601d47bf814280eb21dc03b811100ea21cc26990530c2e25d445f4075827a044402580350902055c3b1804d13e60c1412180750442112405d8f6d249d01d64d882b707c2264c03a802923360ad20abc04b00ee090c08891b304f621ec437854f1ded04f60ab813d0e0205bc3e4887282df1204182886b02ae04f47de887682af044443e413d822221f403b804b02de169c240811102ae4274643878701c204f20b7c481028701344398111006a02fc4b48882827b21bc4198a4910d9044e59b8ea68223012c2408035017e220c089804d10e604447e985b90d86195436c8503260d04b62a688788223120402580350226013443984d300ee019206ec5fb204a1b8a025c03500961d8c06e80bf0e02044409689f3254d04b6088803501ba120405f8883027a372c4358305025904f6431885d090200d405f888315d2134c43983051a4e21aa088c0dd009601dc01a81111549012e03b8481006a012c09e875f034621cc02685ad18ae19fc6588249028611ec869413d909e0374240887d027a0c1443b86171e4d04f60d18872809703742408035017e220c0d18873009a0c14025886b109e09246e58e7f17a104ae3af81fe81bb03744398077090200d405f888302562f3428192ca825700d44f881a281bb01dc240804d179a00d44f88481009a01dc05f888301ba1d7c62b812b0caa1b0a095c5a7220631bc09e878681bb1204182803513e21eec4358077063e1204380816f1fb101de3808481006a02fc44184a3025620ac4de80770fe20374439804d0d86195458c910302e204f435d40dd8e0200d425180bf02561fc44de848101ba068e427856710d904ae01a812b0e02120401a80bf094603744278701090200d405f84a301ba072c0d187bb10d6089401a80bf110629bc45286170e0d089601a80bf110629bc45541a38e02120401a80bf094603740e5876318be068c0fecaf310d5072e01a8481060a04ac09641a3817e3b4c814412d90e6239443e40dd94160372095c75f1da90316095812d0396073460b406da286400201ac03510ea01b41bf4035876600d47c684c310ea000c43982ab10fa120425285bf0fb101b60fe8879006a000c43988751d7e21bc1d9814110ea1374036915b0b7e121c24280370692031426e83a6818b0044795906e80db01b415583b3006a000c43a84dd09022bd406292e7090e121401b834904463bbc1138f2b004205b40d185fd200a418c90590fc818b120401a800307662bd403688df03fa21d42df8345175e4b9c13185f900460cfc7eb8033001600ac93a406d806a07f400188750902089457a86990d2e00bc17380c50b7e0d14973857b04e60d0403640c5806a089434c8697005e0b9c240800307662bd446f887525ce2eb41388d2d018a0b22112c2ab076600d446f8141000621cc43a84dd090e00dc15d8245044a042429580b105590aee01a800310e6120443a84dd0766121c01b848506920aac38081fd0282004415d872f22222bd45ac90cc874f14a421f8ac709350aee771903d178e26a4217843507860f042df86f50c923fdc11142ab876607f401a87471dca0e9c2e280110986105415d8b41076a2eb40528f3905561cdc470846525c61a040bc840d00123d6220ac3b3006a0e9c2e284c317fd0ed63a38b4105761714897843b08be43a21d3c03509024a5c0fe83a71672302c46d43a7806a1d1c43a84dd14961a0439b80a5225e445c52584330d0217e21cbc873185e21d20fec3b503fa0e5c01a8733074d0ed61cb81fd006a21d424084a51652260a1cbc1fd10ea137438085ad0f0621f20fec1fd006a000c24085a7076a1a4467d85e90e620e5a1dac5a707660eb443a84dd17121c0426e84150e090ece43a848109ba25420fec481006a000c1d98ccf03fa21b45c8884e83fb0eb40fe43b3806a178c1d3cc0b000621d42408e06872f000c39c859d15ea04a2156c8ab1c7a22920acc559152900d624082ad10e60c14435804d110600d45a2825525fe42c201ac141090200d40ac82ad10e6459418fc04d060a1452156c875110613e40ac84dd055a12141a492f1230a4c1a156c87502b2220c27c87210caa31bc1bd8fa71105017e03e805e843b2b6c4374159806a21d426e806590ee25d4437403590ea220c24082ad009a21cc27c806517e221ac24082ad009a21cc43a88831d0a09ec01a84dd0ce6019427c9043109e1c9482882cd12ae09cc0b691431ddd019624082ad009a146443a8159074e1714441887309f213744e2876104aa21ac39087250caa0b3464281f503de1c14742860304f61b74032846508be0c7c64d802e80cb1c1430186dd08ca117c011802f00ca029a01ac87502b20ab41d385c51106120402688730e0200d43f8876109f21c8432a821d0c062df210ec3b50db900d643a8159055a0e9c2e288830902013443984f92086213c01a8bf30e421c949838655059a46141cb8263145e30440b981f8806b1204441804d10e613e44158bf30e4a4c1c82882cd230a31ec1b1821d006a09ca1d3c4810e02150a156c3a70b6605644418701090205041d982ad01ba17d418286f9071e0e3439090510caa167456a817302511be6639859a87670e9c2d988751106) (ReplayFast.packedGroup 6 0x21c474b849f10fa08e405c8a110ec63a442a2884f133a028c05281fd10ee185c383827b1756064c13a4069828202dc35580690006037c436821911021cfc0a288710f3230720a2c8751f362b4a06fc069000602dc43a80df10e200d47cd8881028a41d44a8414590ea02dc03480df0e960194217886e81bf1aac3a5807705c62b8c765879910de037c44092351539037e3a587990e023ee41234069816e037c44081450d5605040328871048601a47cd89510a3a0c84252424390e249cc0cc8305072e213a0a2c0df1102220c05b8141028a0664121907517e5090e3558875183a1d5c619881a828b220405b86ab00ca04bc1238c1c825f222c5f6879881bf02dc43a80df006a21c405b86ab0432220c43a85a7156e21ec097851717c904be03280b710ea220c3558701006a21c44168ab710f6169c10c8077005209545ea886b192e04a416e836f21322dd205bc875028221f40d8888112da00d443880b7110611d4439812f18e60512097c87d03622204266896d016e220c01a88710b0a04bc2ec841e816f01dc03287471d561a1c788824880ef01dc43880350852220405b8243109e41d4252851c848701dc4388035085202dc4408069072d01de05b807700ca004441982451d22222c3cc8243062e0c2c3ab874b109e13dc44081fd10ee2cd48e7887a848b02dc03b887d10de0914427824704d621dc30b870705320a6c1448357151a149c0638e28851301944198617197909ae03b887d10de091405b899d10ea113c2d38065106600345ea8c9706920e8a123c84f10fa0194419886f110210a43ab8c3310ea21ec4a28cc110ee169c5ea8c9706de2a744ef8d8c848b02dc03b887d156221d412288810eae30cc43d8fb9156e220a122c07710fa02dc5588875089e090c0328833001a09142d38f37189a319a122c07710fa02dc5588875082a21da05bc077016e08e6214803510e202fc0e8c88310fa2d8c5b440b7816e01dc4368c1d00ee16cc0e88a5b005a1a541368169162e0d947f586010bf60e348658f7083a321f40328833128a2fec56840b780ee0864440887510da21f403285a70512074411c88711f362c4c43780b70aae1cfc34d8bc68473019443e80111902169c4368065106608e4437421990ea019443e801110661c0401a88710432169c21e886f001a113c64986550751086643a887d01bf10b443b407780ca06c42d6868b110200d44388145025e36cc65881c512da0864124888b00ee3f5406f42198b5a36cc0e28cb11b2201dc4d041458362220401a88710b5a01941d68b1d20ae123c64b40df8362213c188888080cb037c43a814100ca21f40d892ff110221b401a80b110e204ae5bf852a80cb037c03285b50d5604ac440821910de09144608a4109421cfc441847510e6091c135802b028a0dec5ca4145a23205142d042478256220410c886f048a290439f888301be1aac97b424581be21d4032812b11020b2c4368245109e15cc0cc873f10d6314c441424590e201940958881059621b406f8a871f360c1491f886a8433037c43a806502562204165886d0162050451a412b8d5601942da803510e204ac545803510e21c0406f88c11482091c1da876c825700d4438812b077e21ba095c03510e201942da83991515037e03285b5085200d443889ed093e3cbc427886d1d2e21f406f893910ed037e03285b5085200d443889ed093e3cbc427886d18c601fa032c06501be21d421480bf093e3b3c38092a704322724095884e81bf148c06f81410899037e0328245148236543ae884f058a22041da80de858b21e40d8873f110611d44d58872848b148c0a0886d016221bc12281b1146a21f2122c87910de004c291814110da112444084cd09c221cc001888320ca21f42e3845f048a266c162887688bf21e44408003110621b4058884f07b2395c7d28936858b28741698a310589112629180650892091c97f88c110fa21bc0a08ada889b019412388c12595112629181411e510196438804d006a10a47cd8f2310e20134439803508523e6c224806510ea22040d88ac303321cfc41e888280cb17042e58064889321c401a84291102091c4ee8eed1d4110be4388035110206c443e842910ea113c565887303a210bc834884e887707142fd442f80060c14441821110d510b601a8871082b38f45b443b5817e21d40018873006a21c41da88768783000c43980bf10ea00d443883b5a18638f443e43b396ba14a438287091aaa0fec84043a79a521c121bfc2e705ca00bc346862b130a10cc2fe82690e290d16343913109d62c420dfc5a5198a1a1c0df433f9f0616343c780c91cf1075623084670eca48944d889e5013a02ec50c81d4863f0a5c94842c98d5a10648b58706858f08fc66c42bba06612a215ac019085a330c30c844d09961afc29881af01621e5a156c5bb06da127423483bf0d090aae2398908844b25946b741cb90862ddc42240df910604ac01a88710a4e334c06f81cb10d507fe75d88748397414498341a389c2386a0b8ce99148e1c9209ece99148d04ae4368171027a127c104812a82e302fc917813d02e2068c2e0898d00fd068e09e86ff10fa44a443d4171827a11d443c80bf027a1bfc4418dcb10d60824380887d1066197c8ca8ad110f6180c2938175058e17ec5e08a5482df14143ba41579d62384a0a1cf8f1165)) (q (ReplayFast.packedGroup 6 0x1dc440874100d21bac2a78c7110ed01de43a800310e60504029c4cd096e0f34029405d809a21ec38e886f01be148c05586ab0e9a017432a80b700ee06a480a40779a12009c413867b070a01dc2c740b78caa1d342a7855510ee21e42d2859b06f639bc24d40778dd6034c6868f4880bb037c055874d000621bc026887b10e602dc08a807700f228fc43c8687063a21ac02e8881141e3ba202ec05d09b20a3425d84b907a20f3c279873b059a0984133820502c224d208ac00310e60f3418e886b022a220426b8613096e17ac2f2850102c605844c741159dd23394301831310ed02de001886f10e628fc43c8687063a21ac0af80b711023d8c0348ea504f60c6a05bc15f0c2a0a2c2f385eb0dd2153c1328877096a250409940778f022034055800301be148c4378873009a21ec2408a3f10f20c74435807716223a943808f6300d213cc16684f104f629da03bc0ab009a21ec43780df147e21e4343874d215a22043a6868713de0c7403b8735014a0ba43838533167502ae06f886f009a21ec43e80ab25a622045c9800310e629f426c84d7016e01dc3a8853510da11fc39e8da10d9e0b9c4ad802f08223c043878932816f181c32a869b0d3a1ad48c9802f088a07c4780886c815721bc06f804d10f63ba47b1860304f61d0c05581b5145a2ef4847887681571d0c01a887f10da431c5e4887915ca076405b86b51aea10fc2228f0100f202ac70582ff0a8e0b34851902c816f1d0c32a8d090e6a1cdc35184f3059a21ac6348b1f23d224d2034d0fb211a490a029c4cd16fa17844d1404d806a014c2558053022a21e402688330282000c43a8873006a21fc52289bf015a0e1c034892d10da431c0588d6b016e21dc095871b157609ec5af887c82571534301862b136a21f454f9216816f02dc73b406990ea29140a08399110201a45be88770c0639da08ac05310ea0134419800310e61a4408a85b70b360dec522411580a6037e01a84aa80a7013424e868f1066014c43c80df0b562a2a06fc1370e8622040268833025621f4348886d10ee037c7fc85fb022a21aa09bc04d106633b47658b230b5640b406f919e825716c43a68cec822b05d429340df8d2221b400180df063a1a8c3a1853526162dec1738d83000a149a06fc60310d6037c86d87431e3d037e43586910006213c02888810e86391423b8ecb205a071c3fc405380a622047748743029a18c483491b880a7127443783850b0a0134347886d000620cc43990c1259626fc279806f10ee037c42789370c06123c029858081bf00d443f886d218e1274437804d1066037c43e8109022a37b42c08349092a0e741cf814b00aa09ec3598706822b180c70280f98e0e011c70040df8d0203e2037c54d144206e47a4406589ae3832026c0350262019443b80df0d0218a42fd8b01038a21bc82b8879070a12ac006874d0742013421f84f300de442a06fc06510ee04c40018873006a21fc43e80df10de045430186311c0a220403c870516fa135c43a8c0d001a04ac2c4886d19e62b446cf82c8825700d443f886f001a04c443c8385137e35b41d083491876038486b8c09188a1ac47f74115800621cc032887710fa037c43780350262045409588790baa0e142bd83491ad904ae437887d0262000c2c48691159a21b42fd8a49038a03842d1858106de418a08ac00310e6019443b887d01be21d40988141000621cc52292cb06f61a4421d85a281bf00d443f813106da127460688750282291405680b7184e160443c80e1137e0e1c6228135026e075c0ee8055250902de301863116fa2202032c131000621cc01a887f00ca21f405b892d10da24a406f849d049a21d40a0881d0162364c056827b0a5e09fc5cc886b0e36007c301850d15a2213c0dd8cdf1825037e01a806510fa04c405b8561000621cc43785d701be21e408a86031dd23afc43a4115925a21b40f08ab515c221d4427874320d1037e0018691179e071436640b780ca21f401a887f0ac204c4001887311022ba430b84cd10ea1274606886f001a2abc05b88790b121a444368115179d02de1c289bf162a430449a4077a15a1a8c23f4065800621cc0328399093a21d40a08c4100d2190c87d8741029a21b4427882f10d501a643a8881099a2df425b8621186a268a032c86f0d5600d400188730956148c3a6804d09e6140459188790a9a0e140dc8d0c809b1d34965849b0b123b2c18e8b2306f602943f48f5c806b02dc441800310e602fc43a8035110201dc034887910ee0f0475f886e806b02dc441873f006a013425086fb036221f403b887700d2019441980df125a14745a7887a81bf1cfc124819920d21fa45c2404d836221f405b8883017e21d4034887900ca013441940b780d202dc44081b110fa10a443a871d01be2f2c43940df88ea00d205bc0b700d221e403b8701254a1d7c76a886f006a11d44dc40b780ee00d403488790e024a9443a80b710de364443680b1028204aa05bc87500d221e4051c385180e126a03bc06500d200d42bc886f10f20e1403b887d0dfe050424d407780d200d403b888310f236945b44077806a01a4032801100ee32644374077817e21d4001887300d23afc43c404d964a21ba01ac871006a10a4034804d028201dc0a2886c80ef01a44388035110210a40268f9b23b62542034c07700ca01a421480bf006a) (ReplayFast.packedGroup 6 0x170c40c43fb899e3c020bfc26f02fd07a635b83fb0d79078e0f181e880bb16c402e404980923ba2258c4fd1659120e374848281bf16ac06f43ad9f8a0eb20d5c607035512b62568520800b12b40024007895a001a255c4ad15e90fa625683e887db12b41f644a9a37e21ca033c06710e501ae035887280e301c443944a7898a21ca252c50f10e5128e285887287cb0f9443943e787ce21ca1f0c3e110e512864b58872893f134c6c4405d84820172024c0491ec512563a68c00892300b45a440b78b9202da247c28b22e508c61188cde88f7377c04c44798b7a1b2a23ac23f14bd11ce19787f488df3eb440b446b8b5e352a232c7511f51117e3448eea889b12745bc44498b5219b2222c49d17bd10f63439056887706342b242638c6a098a217c00311050f067d783c0885b43141eb433d867a411215dc4c710e5043e0118043136625e40874035806a0aea135c03504d510a601a8f6a884f00d478d441d806a31aa20dc0352115105601a9154849b00d41264411806a1da21fec03510910fce01a88ac87c700d43b743df806a129a1ebc035121d092e01a824a87a300d43b543cf806a246a1e6c03510c90f1601a85d4878300d448343bd806a23f21d3c0350bad0d0e01a85d286333a643ba409f870e027c7f741ff83fe213a180c8eb121213349cd42ff9b6a060a134cf7316fa223210cc6f70e09000e2968002838f2df4019c6211345000e0198875006622040a08681000621cc266800310e60e9c44041918e9e00cc34081911e123c4428d409f837219e2019c68100661d3439b4033863a00cc340874d139a262443c809380062c8c052902d1432071c0c183bd06862b52019c0330e9a27341668479130e3e4c10c800310e62834049849d14ad024e01a84690e9a152c2a08de3013e43848168093167e43b4126860310ee46e459882288433000c4398219048f00d4863887e843321dc436847f10d621bc17f83852582015451089270a0201bc5578c44818700d42544099806a21fa019c68100661d3485680330e9a1a0431483c1221611842fc800308ce3f5a019c3c500660f0434086291f8a17e410c800305be1d3c40f89e9063249c43ff40338d0218a41e28fc50a4e1a0431485f9078a0f047e2821902e6000c180873d05ce09a401780c307c60f6c0198099048d0c061e2830100061eac34086290bf20f2c43984f3096d0f1634086290bf2000c1e083c50b7616942ba43c58c5215f44b98d2e878318a491d439798160e5a1dacb390bce211447c8e2d10c10eb62fd82190bf1058e01a8ecb02c62dea1d4c4ff1b550e8e71588be835b036c0d643a1906e4344454439f9e7214321cbcb7d0e0e216c14988a286ff2e9401143658a0a23c21abc2311c6d0cfe32e8e34865703bc7168cff0426021c44b43238a521a9c68c8a8c864307847fa8303015e304c698431b81622a7a171c293046229fc38384e309c21854695895b05a60b8a18bc6290bf62c042fc90312215034608e80d100022a6a189cbaf0b7a0caa188cb1b126509fe0f08d93103a09ec13f8aab0d7d0c167f3835c86031a043a0837f0e6d0bb6473833e85c71e3427f8932830b1d1478b8184822b3a6408a42e18546089c1118241021d0b2e30a8d9a859308c400a829119ba00fc10d82030912121c1ac834b010a254c18187b303c203d2162d2c3007e15a480f429b9cda1222144cf3906de2e3a13cc65f1c7e0e1498e427587fa331a135c22704460424126426784063d22132c52708ee048c2ce85a3076e42aa130d05b13f5092623485bb0dc9091e9ad8c1a848b07dc213424388d216ec36e42398f1215549bd8a471d6508660b9816d07be00bc1ed9061096107f62f385eb0ab60fcc20e878a83e31d942308467005e26c423582e103de47e20a5c14b0165075e0fb8241064906c6310895a8333090425941698a9a4dec6874163a05a1dc20afc7cf03c9052e3be87b0828b139424283ff1dcd04be68487c2824f3efc7d4895e81b328046b987cc817f05a40bc40a186da028424b849d0b520db42bf83bf028a402406c85a106f611d46208874814316a451583bf06da40242bf814501b2413c24880a106da1b1434240a1877e0db42d4857f028a206407080bf025e305450280a104f2490c4278037042d02fe24883bf0b520db405f8011078902fe24885a9028a0efc09380bf0fe21bc2093c36d20120efc2d4857f028a03648278e4b05da149c51586030142052c0af86331c0a3fac09380931026092c8ef83231885057e2d481450a4e2efc515414b8b5228ac1168bbe814312441df836d201216a42bf814501b2413c1768a2b097e2c5c342809d0142195440c8603087e29cc362846f024e151413b83d705d638ec8ef86b5238905161b68527020615fa09bc24120e504ae33f86e0822b33ac52340df978a431a05bc1f70806249202ec1f7064a27947a1809d0d150136026805d093a01de0a0887510f601dc43e800310e621ec05b88b5110102de43e803510fe000c4398a45073221ec38e80b70e8a21b486380b115a6133c2658b550a5e3c045998301060609ec38d860305b219740d98683083617aa05bc87d000621cc522837b073221ec24080b70dd6037c43b8bfb0b2a2a841978fe7050a1fd206fd0911806490a05bc87b0a9e155443b887906da300c2d4857f267216841df80d880ef))))) (q (q (q (ReplayFast.packedGroup 6 0x213c43a886d0006059c43e42b588620fa20b3c6eb0aa236641ab85d917a61dfc3e5886b04fa32fc0b382b5220112f60558285060b490c1828876868b1d041a24305a06e21ea142c09910ee179c0248bd30bb602ac29386490092179c31a8923097a42344278bd310fa21b41cc8481046221d427a88790a9a26fc182838719860a1430186370e36257413d8ff4897b05d45e9869120e2269c15983cb2002016c43a84f50979192602485e700ee18d2227cbd309ea113a1d3c1830d22048c1d3859a870313d41c046378c063da2182c49b070e0c12148c291112d18d604c886d099f18d405580491246179c43a908d10fa113e437838197a602bc5228a83064502be05784cf14a10c8e5e98c9d146a0c8c1c0844f1e0918d602481408bcf220c2f380491385179e4418049049e334c5b48527018e280474c8b951266144c54a45e183761c7c5ca8a010f361fdc2898f330b0a2fbc2d9cd991bf9144e19a8c24892b02ac427444d809221d2034cc6900d10da62d98071210509e613c83fa83a301ac4fa41138bd6220a034cd991269012604c811300923d7c844886b015633947b1806904f6213c43b8cbf0dd62ce42a784951089012608987431dd235147b18bd303a212742938049092e00241b683691bf21fa4011864d07d202542a2851312c241320e8c1131dd202ac7b181d1012618c44b38dc083a3044c7748f630e8607444fa8645012a01344b841d182261d0c7748d450c9a2d842f04113822612740e8875908d2378c2a580951b9d103e293850320a1044e0899089081d044e2f38b690c6a220c08989651d4e21f41a083ef049e176477e81bb089a165231ac5e716d2220c7538b371d4e0b3459a45e9966e10a4441416582ca26922f0c40b009a378a231d28d0ecd11363ed8df687f724641688894868342cc46282c18702140424d40bd9d4e2462055c34104f6091c2268bd321f602ac436887510fa02c4181814115a62d541fd40ab889a43ec1a08dfb05821d0c7749069081602f40558de2889b0d04157840f966e17d45b440bd9bf60b041b4849d08c6149c5b48de300121c4420783ed086600ac05e844c84ff229c48288eb112209fc42145c587d218021a0c5c50681176e52288748aaf178429343418aae3d8c03b83408aaf0d042f486350aae149c2ed909a8c6b12746018527092e42a41b48997157d17fe7538503059a12e402d82728aaf17fc2ab46078ece3a9c97685488bd317a402385d5125d17fe507871a8bab17543ef45fd85ce001a2facea71105178e025888286830d042e2c5e30a4d11ce32a8d34868317d41a0871b21f6300c7b18bd30c06120443e886b10ee171443a812f09ea29149658fe71ae216142398d4710d917162e28be309ea2b022fac3410e3643ec6018f630c062f4c43b824f0412149c063887509ea2b042a78be30dd6340410345ed911a2a8c57d45eb8bd622a476388aa8bd7140c7538ca524c63b1c44a4341868217a64cb85e79106012c5b4442990fa372443d434198061c6c38b83e3141e011c21483411dfd178e5cc80470bc3089c2edc22301f609322ebcacd0d222eca2eac717141e0f8a2e9c8ab158a22922e5caf106de46222e3c8250b01171647688e9154223ba1e9c46117fa269c3f284330a8d0d9e0048bfd134e007c1f4419f808e095c2d58afd06de0d9c01191c70246067a186c0bb061a3e220a9c5ed0bce19bc1e9415182a2054c2e480128b8742ec8e345c187c217fa2dfc3ad127516e615185691d9a4d5c017807104e516ce03585b317fa12a22dacf350bf116ce1f385f881fb03f42d6c1231ca9169e1f285a19e7a12822cac6670c9d15a634985688b1f17e41f080228a531c8456785288aff15ac2b8855303164b122bcc4d30a3115d60c387068ae72a3c250456987ca17e228fcb5309410af615e851e8acb0144435455d9dfa3a647998d091381155e1f187168a87213c11b80988a6b231c48c453388422ae2296ce990ba114ae061854088730f1c21c8f4a8a4302e434544358eca118421a8cd525a909163b282448a3b169475741c983de0724371451b8eca129405c84268a33118425185468a2f092c19343a58ab60e9228ad18d005d10ae2de876503ee02e45148f3e80cf019c15d43a58aba253a0e6c34915dd05563b285bd03ee207c0098bb5039a0552136ceb50b3d04ce12b85a5198a10f4343857b020643fc0948133085609b437083a519290c3e37585db0e41046e2de8bb50dbe073c0e48270801702846ee85a50a1a4264662800b05ba0b6c3458eb507ba434c5ad830f0db9002e2d28cc5172e14346898273001627e2068c55515664dec08d80d08a1f0574726416583660592286c3670af5142e2d58b8a89f74df4759431994020c6227bc46d238d0ece27c83b284430884111914309e309dc55681ac88df00a40d6846e89d722ac63a88a888571a6c215813289971d347df442b886e10ac87284ca89c71d0c1ba44e197062342265c2570b4a4b7c62d44c789a61c0c8f844c5838a060a049c6910e8643cc0498eca8987071409485fb0c02002431b843307d10fee26583fa889f182c30480af18ca256c6734323889e1a9c5e98c9d0e3a29141c08f0524fe19f40dd8f60860b198c33081eb0eea1fb4182900b0c361ab419144bb8aaa3a3488743838aaa19ac1c144b5852a256a259c57b0b02) (q (ReplayFast.packedGroup 6 0x36da130cda5114d08ee0978946815f1f7c0248b61055e08ec489891912022b1407080af1d0d08ee024823b08520b347a0931304c109e6401838084772d841578049015e3a1c07d804b094102ae055809881b710c41d184a50946344419b802f056601ac55640ab910602ac11d889d04f2036c59b80ab0476227413c82cf1dfa093c45586670989036e318804901b61c8a13cc049113e22ac2918701114a09e415088850592312c1ac8e3f090a3bf449992c30eea1f7427688971a650b26455871f0b2a0ac6634892715290a86452827905621c8427982a08563093c455866514b90a8677e8af90862229a13cc049113e0d644558e3f25861c8c33382b10b2908ee05582a105920b4c168887d0092133c68288871c7e1e6c3df823b0b0a09e409883c4847722442d58835047607848f144cf85a60b441678efd098b0b3c2ec86650b2a1f6c6b7896507de37da150c2c910fa0b4c02482a1098a11b21d1c6950d26113c1d144c590de21dc1ac8e3f258612f63ba8495912e1492236c04910e1113e252802e854319942ca8775054221c2226c9151bed0a8643b886f06b24b0c15042c98156012416487230c62036e32a85fb0bf2479c6b280db1d4e1282219cdc50d7910c61d18d1106350e8e34a8693005e01c415d83e10be2424a1c0c89706f3114478086be8593012443e82c910e10d1659380f2859321dc164886e866f24f42c7431b86360f844b28023064712840359000864305d44a1431b934e1282167c6310e3616841f08964815702ac43d42c986b2281c66492c312660ac63ba82a1912e30dc53d40ab910602ac995887c851f23442f58d032281096e5c188cb10ae09462a7856d01e203a40b2416791a2243447d854f02cd02ae04c8883009602aa073cfef0bb502ae43d80ab2122012443e8dc9059a09fc38d896507de09ec32c80e710e238fc12d8855113a248c1288cc91266256c961803f0692171a12dc04910fa02ac8488dc9059a09fc38d896507de039c4388e3f109e21b432c825a84ff27d4388806b04e5039e44180ab01ce494c1578fcf059a09cc77e81d183a21f7a073c0ab0096039a108c34b1269039e02482af0fbe191c4fa806b259a13c4883841a8157093c29180490e0202ac04c8a6512460b0c13f821101ce059c374854f122a140c50088a911e20d5c66e895a82cf059c37583a3136e083c67e421194ca248c108854f06f109fe04c8a650586229447c88b911f6232c5a38d751402096e66482c904a21f32108c16709d60e8c27089b706b206348a08401058a203a0b3c56d01e203a40b38165117a29ec46741659592372432c8f6f02c9059e67c88d081cf233c76388d0815f096c8a18dee815721dc585804910ee0abc38d86030ad615b40a380e100963a1c4bd804904b61282026c9870d361a8a024c09910da02ac073884f0e3a01244918167009a02bc1b680a119ca08443188d651cee12cc07085fb0caa2a4c448888d112a20d40f08ad1191604d4223811905b20a82108c1670156012449180e7109e01340578ce5051e08441df80a10ac221ac100827d15262f6c64f827f0cae25542aa82511d1e0c82147c0a1121a225485089048423028497240af809a02ac073884f12461134057828f059e2f4c158827d050a084445d8a4525d61baa167c84f17a60804158425f8d2217ec56685d71b6a16ac262415d88624422057c44d02ce0b3c31880e700060134055884f12462254100827d042603846b2846d06de02bc5e98691159a17ec1f4815d08661cac12f4313937e156449a40af815e22fa167c0ab01ce0124026828f25ca23745e9428f889a02ac0738923089e039c0268049068a21f2108c38117a5013605580e7109e248c0b384cf06da0844318804c8423039c267804900ed02be5e980af17a613d475f8a4506462412026c04d14d107962d58b5281cf039c02488b103ca228c19b8b6883cb039c024816721220f8c18d88a70c76228c45880ab16d22bfc4f38ec50caa0b344548c170e3625941b7831281cf059c167863b16020a3c25e8167059e1aac24a80ab0092248c5b4821111ea231444d91d1223e242c13e81310b7a3fcc54980e1242a244c25d83830f36009c3bd87d50162039c0f28302842302ac0248167042238cc158cdf3112108464918ca9111a09f410885bd0426181c0709214851f059c167863b16022da425e82cf092a02ac49181670abe18ec27a828f0bda179c31d87251dfa1c6c82882cd0caa0ac44b282b3180a2ebc2de8d128bdb0a3c27a890b20a2149a147c4f5051e4ccc76285e79d7e2312147c4f51216240c45d8efd0cde32740578c691d321f343cd828f0bb6084c07090948bb7080c3bd455f96d2125402488f511d63e3c45b44bd8092059c16780ab0c76216c24a8b69097a2c0442a44bd9d7e217a24ac04902ce0b3c6bc80e1092a0c6c5b48a931136223419bc4f917e50c6e0b3863b1bba424a167c04902ce220c1f18c7d21220b3c1688aa70bd90b3e4468893112a196457f8b68850b0b3c590416781320a1405585e7109e0124491833702ce2294474888f11ee12f400188fb152630e418d8a9317a6033c4748a450ee637f41678d3c86432a544a9832121b90cde0558049050a179c4278bd30b0a12f42ec8167114a23a444782010dd62a4c0678a45066e157a0b3c4bd01560a142f392430092) (ReplayFast.packedGroup 6 0x21c413f887905a6213c7e8879b10ee338c2a68d9919ea1bac07881d90bb509fe31587230caa09fa04ac261015e013c2ec86ab0b0a0a4459b80948523013c057862b0cfe09fe7e284a084c302bc027826117e6005c94442618c561f7a12dc4db1c31089626484f906ca1ea402f4197914647b4453404f9106005c0278141260d013e23680af009e18ec577834922d2065c057863b09fa1f7c5f9420f8d42153c6cc86eb1c1e1224107914883d3153c3088224809f013c441405f890e017c25c41d986a615ba027c1d9114a22a42a780171146012444f81e9015e1aac39287210cde3a6424d86eb185a24cc523820505623a8c46c804f0a5d076643b81e9032e0764236422581da15b20ecc0af0d5621ec783854f1d3230b40ec8a7b0162236429741e9802e0502057c099015e005c1f18c7d03d1082e31885fb0bf220648f38d6483d321b40f4819708da21f443b80171106082c27f844717b1082e0a087291e0e0b4c25e41e990fa11b443b88830cce19940cb81e90c361864356859512ba32b429841e9802e220c05783e320d20a6c42741af9afe25da0cbc01710e902be057809882cf2bb46f040af815e005c1d540af802e0f8c84881af002e0f8c441804902ce1f7c38c827b2266248c87c88830d4a02bc7908ce3032d076627e861103a30c645464167835e005c44180490c062d840e881e8815f220c352824f015e04c40b383990f0a07620f4c24f109e21b443b816703b2206c10541679e4a29340b38c2d19c63c1458141d1802e0abc2ea41af802e220c024914e833b080413e8d511525065e01e8499043505964ad8e8a823b135467040ab97d63bf2048c6550486067200bc0911ebe005a04ad2f5140e21b42a18a79035e0bf4427827d10d5024600b8ddb1106024400b80ab0129036e467854f1195025623487590e2e1c4c5078095261e151a055d089002d0246024809110f6213c437887710e233f41ac854f0ade083c3754091932e005a040ce431b89005e44180ab05d62cdc00b808125ea2fcc32a84f31d4e18c42fd85f90e360f841f281970046128404a8091014e4a02055c8830102047400b82cf0156098445540ab8102005c167824f01560e6406d887c823b005c31880ab0c7e0dac11240db8a062bdc24d8a0119920a82040c86d0bd2220c00b80db023a012c040411da4a621e443e93071fde141c664887b109e1e6c2ed8c7681030abc0e887df04e62ab40408dee81b7012c055801701b621f4848887b1b920b3413f40db8e3614f431f40818c8a28248bf800907d60aea00bc8830132005c97a887710da005c024887d0cca199c3ba80810412248c438825b0535020611e887d08da02ac1cc85230cce19943ba88030b2a1ed459b80811ec20de41ad8e430ae215ac2a980f2803307a421940178132093c00c8017114a047477e80db114e15347d0937b02b32b64391411d9156093c4fe86650cce036c01fca471d4d005e00c887d02ca00fc00b885d1dfa036c47b8fef14023324499879b0bb605643754017807e11b40b2887d003202ac1cc85231dfa036c5008cc9004e1dd43cd87c11006125400b92c308a20d4c35a8c8b0ac61bac06985db143e217a069c0d3023900fe0b280191a6a00fa118c77506563d2441482911d1d059643e824f003202ac1cc865f0cca199c0b2846d046223dc06d850309360a863d08513071508c633386650cbe08c468b83c105361dd412dc2c5112d08c63338665049e176406d85950fb611320b2c87710fa11b400c803f01560e6429187df0c0624f403c86670cca1dd413c835b09a215c429c848a807f0abc3ef803f173217cc0358276807f1f7c31c831a803300fc055852300920064441816507e6293c937416582ca22945a38afb111d05961cc8165046222a4275825a846308c446788611126498c491827d0e4a140c147c42515f508c60b286050541059648690a710c5006600c888281e71afc59381df01e5006601f801902ca012427084eb140233243ba8231056623e2118c605112e498c216808082cb006402484e109d600fc2918701121a23ec1fd86110c1e243447d854f112a1c943758507040a2bec0b2828e803300fc0558523009208c410482a11152233c47c889324c628044938c4b126610b43da808122ea00641ad8e43068a15c2150c2a1056749a46e442a18732096e32c872115421ad420b83f708a2200c18a85eb0ff60fc2118c03f009222ac48688d111f622541fd854f0e4a1bac28382050ad62bec0b2c3530ea502be8ac80af07e60f5c1de8f9707f902be610825b015e22a447c8861108a46ac1188e2d01de36e41a986e90aa6253c10b40af8cb244dc35b83a103be46746cc8164807f02ac2918049015e076401f891312321814480403f815e1c0402485230156076404c8d2312461384275839905420acc47c8b470c1618245008cc90f9a24cc3ba8e4119ba00fc3da88030436080c2288c8b01e90ace30d8619058a280468542a1921a23ec308860f1b3238441628a8d101e08ee281852c83b3093c04c88830416076445488a510a640dc2e9820301e205920ecc20b073221dc150825b0d6e1ad40ec8e430475096e12d88ce85432bb468a829b8462199c3328d990b2a1e6c14d803f06a1082e455890d11a223ec8ac88630a9e04c449186eb152e00f41a9901f1d82176c105894b0fa6))) (q (q (ReplayFast.packedGroup 6 0x1f543e08937023d04d63118b9f0c421e4c3ea878f0fde1f0408fc0ef1ba6079c09a811f0002154c604835d0add013e2d78469009d086e044808b0435096e05d804c84430034110425195d2185c383808b216636fc71e84d704a2342c14e4251831607742b886bf02760e6c627423b847606ea11ac08b0ada34645dd42258b5e127494380110d1611ac6e88b6a8443256c3c787af0f4602cc02041bb9d4e3bf473981bb14f1087623485af0db9082e49985951426357a02fc09900be21c20efce211c59076639181b725b900960128c310031017e427823700be21da040ca010102318406c405f909e017c04941b595722acc75981b71bf901be6fe806e835f36ec5cf8d0e833b3ec49bd8dbb1b3237f4687806f01de08d475c406b80d62ea41b44185846e177c1aa8a87152e1bac1a582030bb6254c3c7829910121c1a0c1c355070a177c11b8a970696254c49a8a8d0d9206e202fcdbb1b32060c374805f1c61060e6dd85df0dd6383c56f856e823b1d9481981f71b5a180c5d48655210602d428840ad9ae628049bf886c809b0a9c02640978eca19fc2d7846916d63d141d881ef004602ec66a8519089d017e01e84890906017a049c017110101f6059847480bf1bac87582031c1d00e627f866f0e41005e01c8643002d01369ab83288073005c01c8fb9007201349098016809f12741e4404d809a013c59c8039002e45b46ad404d8072213c02682bf002e061478b874517a61a4489884c3076e00ba026c04d10f9013e01c892d002d0136026804f0072017c03e884f01262f4a02fc03910ea005c4278bd322da490c617819c809f013401c884f17a6013c43b805f10e1013e00b81851e2e1d143488ced22da44c42db802f086e0e9c5fc404d8072005c496804d22da1dda026c039002e1ae449680770072005c35c8875030a2744301886f153a19541324039910621f402692f7002e00e415c8d6f009d00e601c881b015900e608e804d04aa00e40ec886a8073013c3188039023a013412a809709f21c8432a820b1af62f2a04bc04d082a223201cc04f180606d408e804f002e18c404b803906da12cc2fd86551dfa2da204bc04f002e025c2d48b690c623bf432a81718bf617e40e28db50b4504760da804d009e48cc08e8631002e16ac285817103b2341415e8d6e82e3005c77e8655175e320a08ec631002e39dc2e58038815b013443a405f823a21ea027c87d10ee0134027886b10ea312c4ff87750f3624cc3fb805f10e2050424d84df15ee0ac47998897035d017e0268875009e21ac4ff8c4b12661dd40a08b69015a225c49389351a0233c2027c87d009e017c00b887710f601a66e48659059a143c4d2404f90fa013c5b6805f80be140c0ec405f83b221f400b824f05e642cc0b8404f8306013497b8069009a077c1cc804f10ea21f44358c4b251627fc32f879b0fee13f4438884f152e3404799404f8bb201a4026824f10e2076443a84c909f2013c02f87210f5216520efc18303bd083e447888914f6221a0f6c21d10e9077e034887110ee213c6de886e83b3005c1548323173106d602692f680d32da40c181b500d20e64026924310fa3bf4753865f0e3e21d443b855d0aa21baa0dac0170b2e01a40da8b69009a093c1cc8efd1d4e1a942f08aa280d3060c43e8b691dfa3a9c1a081bb0e3e21dc427806910dd06d62078b688307165c00b404d802e06d4026414d836e0b1a0a5c5031dfa3a9c24d81bb084629e2026c04d00fb3b7c00b404d90fa0134441887710f62fec427854f18720942026cbd7002d01260a58474802f01f400b884f00922f4c617846c809321d400b8743009a424403e871704f6490c42780490ffa21c208ec11d041d02be7f98e9d0dd50136024804d10e2005c5e980af10e90136026807d002e060c0a68dc0833b273c375414d8e8605320c1c04d167201f400b884f17a6012404990891ab5024e438811d10ee2fec9bb8878809b005c049804d00fa0c12026c743009a138a079c24d044102be26480ae81e31a4456682570bf607140c1904f1b6901f6436801700fa419c0ce80f101e5067600b807d20ce21d2078c01700fa419c07840af88ba121a03ec07d015e21b443a80f382822b4a078cbd300923df443840af88da005c03e8f7d17a501f600b874320d221dc436801717a611b44cb80af10d63ba4301852301e203cc4ba848710fa249c242891509720d4c03e910112a6077c13c86bf08321ada079c01717a611b44cb80af10d63ba4301852304121354268887d10f6153c4ed865b1b622a841a980f281e3005c5e9846d132e02bc4358ee90c06148c10484f301e225d4242891506a621f47b7887b01e7249c2a78ac51b161ecc401845101e503c600b8bd308da265c3a180af10d63ba410484d509a24e0c38b840b04f6151c0548247124e0c0c43e887b03c2077c9628ac4815f1d0c0f640958992013e27c841f04b6121425b8e990a0a0cc46114017910621b40278095015e17643558017009221c443a84f90992107c7198224812b02bc027862b012a03c40ce801710d609542de8b4309410676315906905aa2f841f087e6812b025404c40f1815e013c31580f1009e278405740f187c2168204ac883009e1764130809501e22cdc43692f5140e21e433a893310d61f1c0ce884e81e321b402780af012a012400b826110ea) (ReplayFast.packedGroup 6 0x28c4523438b90f608e4419411589f2133408a89e686ff13e431489e70e420c5e82882cd0caa0dcc1d6810d180a0a9c139405f8602017c133837f10d2216c5488655062e412a1bfc05f06fe071c47a838191622dfc53f437f8126017c180887500fe065c171887a86f3370c2318655062d0dae0ef82c716ee0a1a0cbc19711510da616581a312b5017e0fb83010b7a017c0e381df058e2ddc39082870caa18a469786e116020d2421f81b106820e7203fc5bd0c5201fa02fc30103ee16f4441887500be2da21b2ceb315b22aca1abc37306fd018624e846900c24a1c78e80bb002212b421b8ba917ba0d5a1aecea71a3e3ec452343578eca127478e846900c24a1c5fa80bb2106004422292d486a31334519430180ae026200bc0170601058e00b8162868b005c9854341802e4d7219bc01711a50cbe00b8a808657005c34f4323802e3f1a18dc01712550c6600b847e862b005c65d4305802e4ca2181c017108d0bf600b8d3685d7005c95342d5802e4af2167c0171ba90b2600b9292858f005c89542c5802e470215ec01725d10abe00b92b88557005c933429f802e380a14cc01708210a1e00b891084cf005c1e8425d802e0f3a118c017115d08be00b88668437005c46a41df802e24220e8c01711e5071e00b891e8363005c46141af802e194a0afc017109504d600b8898823f188c0d8405780ae21da08bc01711fe2df4474401594fe24dc20080511a3e417c49987db0fba1f8431280151bee13a2074c7210e0a12bc2f2406f8eca03a202fc4f90531015e00b82a100ae017c5e9806f121223ac2668ae9120a000c60582aa80df005c440805700de017c4278117023e23ba08bcbd30a9a071a077c9a316f901be02b805f17a6213c001809318162df432088ec80bf024c02f806f026a220a043c6eb138e027c2ed406f80ae21a402f809310b61534221885916ba05a202fc09300ae0a8442f890b11d643bc5ae93471b76074202bc09300ae0a844278879023e21f202bc2a100ae21e400180931816213c2a689b51d7a1baa02bc0170542017c02b806f010e40a4077811f022e246208fc6171de5045e09a80ef8902148c6dd8131120a242c49c861715d21c1c04580ef046a446c35f81e31c4a1f3a077c905055e242a043c06f00be021c0778883022e2da208ec54d088615349bd8fb102d2009c14b87d508a61c2208bc54d26f63ec472d844302de06bc42940ef854221e2043c883010e01bc09a884e81d344f4692846702e61b5a069c0d1051a29b2068c79f02d1021e02f8b6900de0a84485808700ae1764355811d037622ea043c06f18160a8459c852300be12040438705136a3464383818b14ce03444348641122503469bd81af0155021e03782a110be1904481406f802e0a84484854d123e219c02b813100be3ec49bd80d101a622bc0378917143e099c118406f802e22bc2ec88670d56021c2a6937b1f6201ba043c54d040603a476b8357042626d42b7808726e9034e00b81311212153448f8fb101a2034c48b85b3144d034e00b85d9121215349bd8fb102621aac06a8a230f421e6c41087bf1e92034c07488290ade0ffc83f862681ab12746d692872105034600b8909123e4704488822f0e4233443ed937b0f361efc77e80d11bf9015e427811700ae0a8402f811f121621342ec848116d203bc501854d1dc239746dd8b9f0dd62a3406a8823137e19e208fc2a100ae213c08f81351b762414421861715d203bc72e821b03bd047e150805f023e21e42a6937b1f621aac6dd815f01de3ae40b4415f9b7620dc53f8d0f0eea057c18f419d8eca420c36e86df08c2374208fc11f026b15340ce411f85e61aac240884316d204d408f416f82de2a34129c29714d9076e82e802282770e14686411780ae0a8409d811682af2a3453a87c504b904ee6058b391c5a1904422411798160a84434885f10c220c48258fa10e420ed408c811710161c1c4cf872304a6333206ac54d127e3fbc61e4057802e0a84484854d123e3484425886700be3dd44ea8fb126f60af402b891701aa1d2451289d9143e0cbc7098231148d015e00b85d91212212c69089d507fe15349bd8fb110ce1aac0ab88af0f42208431381db1f4a3b0402b813a82af005c433884b121234844ea83ff0bb21aac14382f3053e005c484854d26f6212c4ea82c502ae230a162c481073230f41978b9516d10a1e1438cab19450af600b8909123e3ec48e08e93045d0a8643b82a1109e2f4c15e8093127238f43208875058a162443642c58d7222a215fc20113c50af615e809305420afc43e42bd81260a8442780510c820af443e42bf97a6000c605839716fa3eec7a842bd80060c7444942b98d0e1d3c5d84287850e32fa150c2a111050ace8fe91270e090a8602f82a116d10abe02890b312720aba150c2a101260ac44278e59173e140c0e842b18c3a3e12157c503055304f475341f98ad21f5a0ded28d17e503763018c0b0cfe17ec2fc81bd0b5e40c465b80dc837b17ec1d886df037a07e20e1c67f0bf616bc234821d0dc2070c81242a180be2da443b88830126213c6dd8b9f05421c1426b829111c63bf2150c60d05210a6e0dd886e85332df426686030a510a462c2814a84ff16c43018c0b0cfe412213cc5030bba107a132c23b151909862e88e6118f1047e38284d909ae36ec3c787ef0f26)) (q (ReplayFast.packedGroup 6 0x71a0a4cd1f070e0c42054c03d015205240d9c86910be05667c78854829305240ac81b183be06367c781b082b30144055c8911f1e221a054c05f0602158435582ad01560564434822f10a2214c3dd80a882b302ac02f8301055a00f40a483a505563a9a0a4c2f7038d02ae02f8301055a16ec01e820d009a02ac434404d809a071c053c89b1a9e235a026c04d040201440ef8c77050d013619c8efc807b0c0401e805f009a05240ac8301014e01c425285a5057612841a390e30e5a18a407e81c2829305240acc5a509422da453881588307049492241498b4a117c0a441598ae631fa0a4c4710941029e0a480b9094a0b7403880a682931d942d2868b029202ec0ac41498eca1694345814902b3192c36e86df08ce3f6a0a4c765054e146428a411b8292071a026c04d109d02a6168822f10ae35cc3838f9101523d9478640a9845e0b2c42b8d73140243ac06c8c59196501362b28092807b026408d8b6900be148c180803d1216235c0e38869009a22c4149814514fe1c1c27380a9122615543ad8a3718ee20442ed83870936271c28440a98c06158435585d90b4e168492f8f0d07c200bc0be8f6500460b3440984a0809b242c2918561051e244c0268555109a31dc1018789138e02a44628815150502a60e388d70a460e645828a9709ca30fc40a8d00807b213c08d824f16d2017c180803d015205640ef8903114e23341498d730e0e1854500937d1bd105660ac82870aaa063437541598ac21aac0d981590bbe24dc53f84010306365c5bb853309f505664548d730aaa19a468f86eb0406177c6cb8159151a454c2c941b38a46227c4678293126e29fc6cb84011a82022410a818d840606d20c1c18d1e19057e44e88a907060d92054c03d023601ac05481df114e37a4166827c8153017c180811b007a2da429186ab015208c410d8d1f20be1e84403815f03620d0486089cb08aa08441ce415f860218a42dd8f4f055d02a631485a724be00bc25285d90ac21aac0d981cb0bbe030c0c1815f14fe24dc2728f0d213e02a469c415f82be22720e5c5610bb206cc2dd81828367148c3558015113d060e4508a96807b046c5b4805f0a460c042b082f3051e013401e81df1206210c4668d731402177c6cb895b151a006c06c87af1cc21fcc05987230366060c20288ba83070e6454b89af06be156c2f7403d8602017c08d828f009a2da401e837f049e0bcc163921f047222f40afc385140243040c1403d96d2046c12782f30602017c147804d058e15841cc81cb02be0b1401e8337055e35a47f7925c83970c0402f811b051e01340088b690b7611a41cc824f05e60b1c3b28561007a072c6b48d73152e0d241e1837b187e126c7f784f30122335432541cb858e072c64488450a0e1c8c2448555148e26bc0d985ee858f20ec11c88ce851f18a403585a726ae09f69a584a08237220c5b4805f04fa024c29183010d56046c42b885f10a221547fd8d73070a347c49987a12182201c22a839d06962a5208dc5230d560b1c1c085bd023509f65b4805f07420e941178231043604d4155827d051e32921d2c7bb074a215c42f885310a20b447c887071ff63d9406c43a580a21eec4428891111235cc68f870707474dfc0c6c18d0da50e8618083a1045e077c09a839b21420a1a1cdc7650b7611a41cd43a18eca0c042dd84690aca215c42f885121d63fec06c82cb10c20e6e10680b9094a151a1cbcf651d663c321c0c629173a34ba1bfc1df03620b1451f828686f3129484142f780a2226a09dcd1f0275046e0288891110e20d468f8385001a343433a8d490e4501360fb82450eca426408d864b0176146402642c780a24c92106c6290339017e43a82c7041a017c0e388691d7622c202fc09300be0b1c2c286ab099a09e45be42c7841a2da417b82c7038d0bde5b4820d01260de442b82f710a50de643884dd260a02b2191cd97062f08ec18aca371f0a2a3212ace951191083643a80930602017c18b837904aa0c8c46b831510d2244c24387090e0a184c106818f074a1baa191c32306fe12c4467437f980e1e3212ac3170602017c12a8b6916fa180c00542558602017c18b837904aa47448e68893251a1e321bcc3b91032332a18bc31706d7025444143238962215a18bc30100be16940508a8a85c7159442742c7862a21a453f88b0812b12c4438405f80be0c042b080951216235c0e388f5062a21a42ef83230e12063c5e182c718ee244a163c6ab0bb23c341ff848483a3086c0288888812b21d402f81d110e20b1c35585d9012a024c03584dd0e1209ec80084a0858f12c41b541d180be074417182c710ae12c411742c7840201440ef82c709361c842c386ea85c72224258813483a3216c0e880511119017e02f8098814718a439083170e49017e1bf805f038e23d41c0886880bf0dfc133805f04aa120418085610d560de405188eb10b60744451883f20be00543348e931571028e1cb819706d60b8c1cd91ed01450e6e1b685bb07350b8e42f82e312050e6e8f6886114a624da1cbc52719a641421bcc37906010dfe44182f300be09541808397073607441bf836a8737017c12a839b10ea0c04179839706fe2af41d090ef0f1a240a1d0c3a10472028e05188bc874347b4422437f86fe2da21cdc30106da16ec697805f04aa0bcc1c58878872f4a3444887251d32) (ReplayFast.packedGroup 6 0x256c2ca41258c3e0774383818b181102a630e844b04ea1c12028cc49093d00f60498025024a2f4c42782a10ac2014409a803d10e901461508bd300160284028887d015209520a4cb7d0e0a134c464403d9cb22f4c5cf8051099a00f209ac00b173e23bc45f85cd08822df464e80151e1902a65cf84cd015104960058883004a0a8409a885b10c621645ae8e990962215c0508855024a187c3838187156904d601288750542220c1b580a100f639644ff814110de3a646bb412593fe0aca07ad0b305621f32012c093109e08dc01240ef8c3e15d435b4025909e21e403d8e59004a0ac45cf878f01de009403d8b9f056239644ad81ea81df3fbc2ed80ae804b2f4c441812500f60b8c02b80ef13b2197c12785610a460bcc5b480f50cbe00945cd86e91a3e3fbc62340259cb200944ad861d1a3e2bac52340258cbe1f8c16b81b725ba009207ace591076177c2608fef01e904965e9807b05c603bc092888281eb1e4c3c787b90bb61bac2ac894f01ea085a092c9d90cbe1c840988e59049e148c1798b6910e204043e887e303c60b5c28381d921d60062080ce590982177c4ad40ef812621d4053884f17a6133403d8051174202a672c803d807a2df2053c88310ea01ec832887880f7002c43e403d8c3a2a343d38a3300f62942005c543001500ae6d481688017002c180802b007a16943a6868700ff0dd425f873480bf3a1402f403d807a00ae015800b17a6024c0ff886c805700ac00586b900fd02962aa89c710de20cc051c385014501fe015803d8016000c43d831d197221e2015c0930016213c0018bd3007a3eec015403d8d560c042b0800b17a6000c427803d00fe0054475407f90ea014e2aa81a301dd00f647684cd09ea2df45ae8441096e0fd4786402b80a22234449801589ea014a005c883002a093c005803d012621c4269913b0a0628041544015801600542c2803d0d5600ac92185030296017c18790530125017e0e888568057071c053886880170c0400a85a50b0a00f402f86ab1bba0284005802b014a01fc03c89ad00460b240548195102d02a634580a11bba169432589ad00461434080819b03122d6c23090031a2502961808015014237742c2803d0d5611e403c807f9106213c049886f06460a6a015c00b166e17d401e400b802a0c046ee805f0eca002c05c802b08560b740c6402b8602017c01e8015001601fc125809308e602e4014802b0eca37742d280870152180c383827b065a0c9c36a80a519a902a605085a50a1a33141c9826c810f192c0ed407f8126017c00a8765007a34d432a8bb10c06104a005c05f0eca0c0400a8ddd0b4a01fc04390990016192c05d918d02b200bc36a85cf19a9021e03f824b002a017c18087650b4a024c75786030c961c1c05d827b064e2964196407f8602005402f803d0d161d942d281f70dca1184017812507ba0dec5ca888280df309432a8d1a806b155438285e5095e2dda00ac03d00be148c18085610d5600d409a81b5036601fc0378a7f09a602a400a88d680ff1584355807f121622c44628293070a1c2438384d709b226fc0a4879b1266009c3ba895b104e28dc364808682930a4c25d81b90d923c3203fc6ab02920a4c03f88bb14fe1c1c26c814b047628da03fc149090201fa0a4c8a71f1e227209ac035007a017c180856107320ab409a8869045e217c429885709a6140c6b98ea7090a126c1698148826b0ab409a81c71162159c46b4135826a077c11885031d4e347c24d872105a60e1c2c3879b0bb61baa09ac2ad00de04d42b388cc826b0ab4037856700ff148c2b086ab002b3bf4334801480df3a5444f404d87fe0a547864035806a00f402f852306021aac026890b10d201fc215884d00de04364628385137e028a03fc1c7121601bc4df8233121623141c285230d5601fc42680a39a1a003408c8d9f0b2101be0e382ad0465013601a803d00be0c04037822f10be3e3c42a810d009901be01a803d00be04d40d8806f014602a47c78e951165028e0d8830108562e7c179824f0d56055421580b90eca028c0e58a8880df00f409a81b113a600f409a81b1006a017c180807f06020bcc12786ab173e01bc0aac10711760c8c4814107a43e08e4281933280df18a484180a300de17e427983db086901fe3b2824500fe07dc08380bb091a0802083c2450c96008c0838154840307dc2de82450eca00bc23c8461176e33520e5c2dd01721d94233818da132145a037d0830eca00bc9ab81ef04b6192c037415984960cb209ac09300be0c041568035007a0134054810d80be0b74180842b017216ec3b2824f02363a14829827b0c060ca412181f513322dd44a1810d06c6160a08dc2ad0eca0bcc16385030c5231cc12140a99d2a2332026c5bb041a0ab41cc876510e2414c30180911df900d601a886b04ba01441e64035823600d401e886b009a08bc0ef8231055608047f98a93057e3fec28280cb126901364358035007a0c042b086ab0aca217c42982d113ee3e4426b8397185500d608d803d00be00d4117885f10a2013442b84d31ae63a9c68f848f0e11013642f8301055a056201ac0a900be00f4180813500a2077c0c681cb00a21d9405c84690b76086c7878547009a18a454b8035069200441e185831fd247720e5c2ad00a206c209ac13503963a5444441cb86020ab405541b58362)))) (q (q (ReplayFast.packedGroup 6 0x2c00a80a110d60bcc3558585110621d443b81410f3e4a2c9a38da91d321f344ad866f142a1ef43e8887b03ce02dc02a8c8d10650056049800b002a00745e980a9002e0064056801d002a029400b8bd302d60ac444f88cd111222cc7b98da101ce27da00cc4d3090a1c141a486030b02021c2bd4017802a029405480ad003a2f4c0b5801709a6121c2428e85098217dc9cd870500760d24301818f0f021e3c5c387ad015e0f2c6b38259207d005e0568015014a00745e9816b0732005c291889f119a22241418da11ee627dc15889bf010a1364780801882d72254455904711a1057676c84d3063622244658ff911a102b600a801d17a60294056887d056221e44358da310de21b44fb8f7301cf0a0c0428285127e3fbc18940ad8152029400b801d17a602b4435800b06da2e3c3018f73114e002c24e836d092e2e3c02386031c0a1c147b988a909b2195c2aa89da815b002c054836d002a029444a88ab1ee6180c5c740a9803a2f4c00a80a51db2136426b80a901ce368c54680ad17a605744528283137e0a143ba415d8c2e2e3462e40e79122223c442900d0a9a2e3451d84430f9902a600a801d11f6241444a80a90a9a19da056c8f71ff2229a054cbd31db2136426b871d11f6241444a88ab0a9a110c1418aa901ae2a3441389bf01cd029600e80170d1e00545e9887d10d621e4029c87b246a195c5c98555051a276a00bc09310ea00745e984cd002a2df44eb818f10d621f430e84f5148a28cc4d184b710f20cd42ac9100802b024c00a801d00062f4c00b887910d621ec437886d070627dc14184bb0596285a00bc01d0006005400b815d17a60ab4435887109a6457a00bc01d17a6005c052805304d227dc14184cd09b223b451b84bb0151014e4548053114502964428893111a09a40d185551345005643c800b02ba056c00e80030d56005429180ad014a21ea056c00b003a00540ae815b00062f4c156886b10f6155463b8205138e21c441984d3090e1e2401d8775069e28dc0564015803a000c43a801d17a6005443d41639ee60c6a0aec01d0006302c039801d0006302c5e98705099a393c43a4155801e223c221829c803b007404940bd951a02a64df8774803b220c43c801d166e02a40aa886b0ac202f20aac86d003b024c441886b003a04f40aa415980160dbc3198b8e82ab21ac00e8b69028b21c45008b2f10f9024643e8879035621ea043c1090789007643580a90ac21aac00e8091010e34d443884d31b4e414c742848505160ffc786866f0289021e00580a91a6a195404382b7026b011c08acf7b0a4d021e0058765022a0dbc0438577092626ca08ac00b0c962e3a048c2f3003f015c43a401d801602a4435811501222da44388da7140205540ac8629003e007409a90b509410566005864b0942002485a91e706e210242fc8379083905566b9887b029a0b2c33880d8812321ac08a876501520e64156839b08d221c46d38d731402053432a80910492180c32581ef0e0a02ec66a8579089d05363918c59059621ea08ac00b01524a2c32a88790cd2045443d86290bf217ec1f084a116d242d40b58134822b002c43c80a910d616ec08a86290afa040c250414585162a34786848f1ac104f66df887c826b479c0bb8370822b3fec43a8da91fa224cc1b4887a80af003c02b410187f2002a075c65f01dd039e04f8952817b27644fb80bd1ee63acc7b284011e1902f61688f90815302a404940ad85161c32054c877110621e4054854d08864dec4358d0f1b4e21c2054c87916d2034c43540a381462312053c00b0eca07dc0ea8e2f00e901ee0078e85191e3a0a03ac6031816420c371402b90ee1e7c43a802b10f1017e007890111d2015e26683b2807b226c08a888c801f0824005c099109e024c00580a700f602b403a8293001e248c02b803d0e1224dc8948603017a2f4c269805f119e1a445668ecd015102f6056888280eb01d43ca40ad80f602f400789231cb202b4438407b80f600f4007892300ae0284053800b126e180c12f923480f7220c03d8b69014e0a4c38484d91cb2033e66480f4817b029c149800f1246002c46881450e0e28041d140a982c63f140ae8986807b0264049887900f600f442780a70526003c1ec80570ac22f4c158870909b2396449b878f010a039c7f9821301d60bb2053c00f10d901d62b388d0807b220c007886d00f6024c42780a70a4621e4149800f07b2197c03a89d9007a1c8438482d309ca139c3c7895b1a8624dc3db8ef10b16322c21d8de4807b0a4c00783d900ea1c2401e861d126d021635781eb010a256a01eccc90cbe05bc01e8d4103c20c7a01ec16f1a822e6c37482030b1a4dec7a44025854a2e9a007c099001e00f435c80248107135c4a6400f8126150c441800f109d0206092800d0152020c3848085011211d2007c081001e002c6e582f3026a02ce05e8503140204f2040c03d0a46003c5b4807b1cb202cc0678081015243ac43840b39cb20e6405940a99c7e02a44ad81008103020445940cf907220ec0c28a971ae6177c374833315ba033c4a641018b2a24cc3918c31029902ce41988710103177c040400f909e220c005800f026a21f2007c025054216ac0078b690ae5003e012803d054201ec098852305e60e640508e5910e2040426085df0f5e003c05991e0826b0ac472c8b9f1a6a) (q (ReplayFast.packedGroup 6 0x479c00c80678b4a15ec0bb87650a3a129405c806719d2008a09ac00b0b4a04da094c129005212440f88a1a8107002c00a80830071037600580839bba26c42d28177026a008a01cc00f0106302c01c8bd3027a05148d9870501162d2c26b8147026203747b9828b114a174c49392c481bb003c0418c0b027a05147298147026200e45e9870509ae46cc5a5808b110a223c06e8da10a9e4b140a6c0cd0dd505160a28147802e04f401c8bd30106302c38284d909ae1c1c5a5814d1ee60a2c44e88a5106e1e3c7ad8be301ca051a0a6c083027a302c00b8707169600e45e9870509ae13644428887111e20d406e829517c6039465a4147869a1dea0a2c145027a020c00b814c828b00542d88017151504f601c80150d7200e45e9808318160862024d26b106621bc43b834d1eb6039402440ad8016303c15c40398106302c00b803923661c1404580ad057a2d2c0a68e5305021964564848105fa03bc54e86b5095e446a056c039010602b400b82c305e6051409e40398106005c01c8147029b302c3838b4b029a0a0c44e88a50ca2227a0a6c88f0a9e083a0a3cb6900721aac0418c0b002e00542c2870509b21c1c5a581471ee60a2c44e83171161051e44d888504c20a5418a4039815a0bcc35580831816005c00a85850ce604f4383828d0516051c01c84d309ae09944594039815a005c041814705e604f4605870705160a3443d80391c4e28040a64147828e2f9a056c15505e6020c605870509b2135c09e870705162a3444180ad10f505560418c0b09020bcc383813d110600e60418c0b0e0a21ec43b828b0116153c11a8d19007205365468e61029904f660586730e0e022c449888f0a9e34640aa40dd91263d6c4474083810604f44358fc910ed020e09e800301ba005c0ae889b1162240446289f71ee6188c49380830aa20d341be8c69095e0cea041c4d90105057606e86ab0bb2050209ec01502ba037409e8589031104f60ae813d01b9057600a81910d5603742ec888302830a4400a40ed916e06ec47a40dd97a603745b480ec81bb050400b815d02c6180c38386ab16d2005406e8523175201e40b288871112223c107883506aa33bc2a88edc82cb0a0c145889d114a227c41b835906aa05920b1c01502ba005c0b140dd97a6099c06e838882bb005400b85b10a3d05065e985d916d205040b88ba91106005c06186ab02ba13cc00c876514d505c600b80150282058e33f817082bb005c00a85850e423a6443788331ab229e20a0c00b002e005412085b103ee100c095862f002644348108c5513420f9c087412b8cfe16d2057c00b0cfe303c2da4017802a005c0bf80af014204ac5e981410bee134c18d88cf111249ec468414180162f4c2d4869104c62ebc827859b18aa0e3c1c685c481ff0c6423d40af815e005c0bf8319236502be0578bd302fe005c0ae800b015e0054348801702fe050443b85271cd61c1c13d841b262603fc2fd8601080e06ba057c0af02fe01ca057c017201a02bc0b18b6882ff002c0c68015002e04ac05085a9033208b45e992350e0e1c1426c84d309ae222446888cf10760a2c18a895b02fd063600a801702562f4c35c818990fa37c410c41418b6e1a440a0404f91ae013c444418590d636fc441412b8256058e00b813d910604f4435412b96d2005c076c86b015f0514441409d9c7e2cbc43840638016128407d8f0280ab052c48c403d910600f46df805711dd013e6df88d0802f005400b846900c6013c343874d038240b42658f1d05d20274213404f80c61bb400a812b009e018c00b81c3049a02bc02a8aef069203b48d04055981601540b19256815f002c0318015009e04ac1268017038616bc0578f37094105de96f800a815f302c0574161805a00a425640af8e0e2d2c38280af16c904ae095860300c601ca095c00b009e018c00a82570256302c3838b4b24ae05840b5c31b09a646420b0c063009e02bc441412b802e11a400a85af025607cc33f85fb18aa36ca027c00b002a005c031816102d602846058011009e124c3bc855682d72da40e1867f08d216bc24e83610c5a36cc22f83e9219d058600a8b691a6a19542d781419612149a076c31b09a6235c6a6888880cf129403340e7a246226a057c707011602bc7b9828b113e036474c867102c207f2057c8851112223c9ac80879402358a031c017002a1ae40058015002e01dc23480870332004422480630c061c143f580a5801616bc96f90e3004602ec3b280770a361464345802f03de0922031c00b0b5e4b7c8718023136211f405d8eaf198a040c10f8062810f005400b8077010e0bcc60586730e0e022c13d80970022029414580a90a36134c26b88cf151a235c056ce611a6902a62d7868b1d5e2dac14f81ef03ea008c017840d08ad02960078889112620d44478d731eb603b414e4097801636b42909264810f1d9403b867f012e087430180858fd61c1203bc00b044a303c81940558016224c7cf888e802f002c00a801717a6000c02a81490c0604cc6054055802e000c03b401d84d22df44514017802a16bc00b80550712180c00e8aef069242c48ae401d8712180c00e8b3704ce005454c867f0dbe10bc0e98bf31832152202ac017166e0054050801d00aa302c7b988b10a921c9202ac017166e3284217401d837a226a00bc0170033220c04a8874802f) (ReplayFast.packedGroup 6 0x2b6151800a8157042c00540a78206002a04ec1090015025e07d800a812b0904005408f8016031480c8526810f23344818a011ac61854923407f801618a492f826320d901f6269831b09ae20ec46588cd1aae4dac0b74075810e21ea035c01300d60054339406b801e004c127801510ee302c59c88711a321c1c22184e7053a21e4035887a80e72ce445288f711f20a54035d37b09f5014e00a8012809f232c06d8234802b1284005806b02ea400479c862d0b81004e00a8013048d007e27b800a8027007c005801317a60054115804f012621c4269897e809f002c00a804f01be04040ad809310fa21ac43c801300a62f4a027c013009e02b443e88770d7201ca027c04f10f2024c43e88770a9a185c00a80930456010a039c09300262f4c71e8874809f004c00a822b00062ce404988771816010e0058f9d0e0d004e0098247002900ae11f883a8027004c00fcc0d0029004e17980130262007c291802b0086220c049887110d621f40948877009e185c57483990e0e139c272828b189625644ad86b70d7e20143328450809f003c43e8871012621dc30b8ae90e0e139c2728b4d0afd010e00580150126004c43e802b01be21dc30b822b00161c1c13d85271c9200242e1402b82620bcc009802b0126220c43c887125f621ac6d38ffb10fa197c07584c112b6256477886bc805704c4009888310f20bac1df810124a63f7c7a39254803f220c0498875012a024c44182f3003e2da2009c015048e0054606800b005616c40fb80430eca024c027801303aa1b94373868b00ea303c05c80c31bad013e09a827f0ef2025a021c02b026a010c0498875009e21c426e86730e0a180c095404f8b622a2a021c02b026a0054115804f07be01cc33f804280e721d4049915110e1010e2d8807300860e346584043801607dc2d88403136200e45fb8db3075e04fc370822900862ea2039c00b03ee16c420189b1026a44340c1810508d631540178023016a2794039838d0bf60ddc36883c880e70f1c36886f2809f00e4293403d8d12116c37040398016048c7c0402b802a091c0498015181a002c015815b007a220c43c887700e640cc0278603007101ce06980aa809f07dc3b284691b5a172424e80d509de15040b086a8807b002c0ad81f700561d9400a822b1106013c03984690b9200f203ac00b136248949329207039e40ba039c00b0056056c0278015110607dc3b2822b00260754383827b24ca075c05c920705e228640e78151061a038459c856d22f5013e00581f70eca180c819801303aa029c2528074807b1c1c13d86e51f160c9201cc70520a6136444488cb01a22332015c015181a002c0ad886b0056220a00ec00b04ae303c04e40158126005401e8072802f09bc56840158016007400a804f0072005c30182570175007600a8039009e01e434385a5003a1d3403f401d809e2f4c01e801c80f3002c301825702661d340df404f807a01e403e808f009e3a145b2800b002a00e403c807d011e013c2698705007a180c12b80e31d0a063c078408f802e00e403c807d007a0a6407a8e5301f21c1438380e7011609ec0478b4b02ce19648c980ef18620362047c00b25ea2fcc32a84f301fe17e415d8e05011e3dec25040ffa2fa14aa07ac00b00720054301825700fa00f407a407d80f200f403e80ff02d61c1207fc015007201e403e803d0c062bbc1a487eb234103e601e838880fb002c01c801700f200542d2909d094101e601e8b6900f201f4089409d8016095c57e82d5081a004c011819f034a09aa03ec03d0bb2027403c8015007203e47298b6900fa36fc89140f9801616ac08480f917c903d659b80fe813b002c03c8039002a180c12b8b69007a0274381818f01c62d94078c03d1b7e221441a8cc903c237ac07a409d8016005c03c8039002a180c12b8b69007a1614384840109b2015403e861f1b7e1e3c42688c511621efc00681e1050a323203cc00b007200542d281771bba008c023807900161c1c13d811480f3005401c8ddd0b4a05dc011807916d21aac44181411a6a1854730831481070204422403d81e200f40418015013a2f4c2c49235010904a600585ab026d0276041887d007a21ac04e888281e300f40418015007204a45e981490c0648d4078800a825300f469f8083007a220c43e92b50e0621ac00b8c4b03da0ea443a403d802a00f435c808316d2178c01e801501062da42c285d90b12061402a407d802e226c44a8887010220d201ec00b002e00e400a899105e62da401e860300f900f60058b69002e00e400a899105e600f403ec70516fa1c1c26c84d7107e223445b827b05161e043d88115006e01f201ec00b007a005c0418039002a264405dd235159a1a442fd81c505fd00f65b4808305e600f2033c00b00ce192c05d8765056e146c28c802f03de0ca4166842709e61c940a240838016005401c80170b4a020c84e81290279051600585a5213a04a444140678b4a15ec8f380668253002c09a85a50e9e04a421e413d801e020c00a8039026a005c179813d028a1c143838b7d09b2134c26b88b3111220ec1458220828b005401c813d0b4a020c35585850c0615ec1a487eb090a09e446b413d8072005c00a8083027a1c14383827b060a1d94061851b0a3a192c05d85450a9613cc36a8c51065104f60418015002e00e42d286030af6))) (q (q (ReplayFast.packedGroup 6 0x1749ab8765018609ca017c013015a1aac01285850bb219fc0788373005e00ec301862d175203fc02380b9027e2da475a8b7506ce2df483e830b07a603b201dc37302a23f149ab813f008e0d5a017c0b7015d0096028803b004a302c59c91b304f600bc07180e10ada4452017c061004b00ec0178bd30bb200fc01280430e0a1c1c26b84d909a60c6c46888cb119a0a545c6817a8087006c3934025802602b408982df228600945ba813e807f00ec0178bd300a2120401f80430e0a1c1c26b84d904f6038c07088770026093c03582950f1e1fbc4da8b670732298a035c837114e355c07b404380a200fc494803b005e2f4c021884111ee229447d919d1b420ac44df8deb0f9a1e3c8d181190f6e02ec377404380a200bc01f89290bb200ec0098bd30e3a093c30b83030c462414455854d01ae209c4df86eb013e048c6c780e519ee19e201fc0510076004c0178bd3049e0bcc056811305be03c45ba8025027e07ec490804702120fbc003846510fa37c43828707031213640c580f6807700bc0018c0b00a22ce401f82f3049a010a017c0510026093c0178c0b167200ec0c291b30e0a022c221856b1a32256c07b8a8d0ff601ac92992991f9e043c1f882d3133e082c486406b909a242c48c922d122500ee035802f1672302c0288013049e02f4074803b0e0a1c1c2b684d709b20a54546810f109a242c48980e50f12055a087c16904c2240a05ec06b05e600bc59c8c0b0026093c383867309ae1364096406b805e2ce4605805116d202f401d87050e0e0a54045806b11ae2134485891309ca1e244e387cc80d72da403540bd80a200bc5b482f3030201f6009824f11ae0b1c466403b80762292030c2f3007f21dc01dcb391816004c12787050e0e110c68c8033811603da017c2eb0bb2014401780530076006c01f88cb119a20ec1798e5b0066044201dc05111ae2134480890b1292134c24284870a9a0d6c1a9803b1dba15b477089bf023e24ca01fc013049e006c46b88cb139e23349bd803e806701f47aa402f8d56004c2ec8051002200bc4948b69026a051c0198523049a018426b810f017a18b407f410f821a417c0b793591f1e22e2086c10d109902f624e84690a4e3f1484186c7087100ce0288013017a1c14384827b0bfe240447a854d006502f626684d911d220fc47a8d5702d1018602880130e0a1c24301827b1e620bbc98980e2805f01440098477017a420c01787050c060592017c01301e211dc05e802f21062da426688750eca01841a1819d07a63d14317810e817b02b408a82dd064101ce4268057107d014605e807300a22f4c59c8131023b302c339817f130101460398bd30bb2047400dc4d30026093c0638709090a0a5c14a870507fe006c3c088010f5a40fc1988050823b02f4039800317a6234439388cb139e23341588ae909b22c542218b8d0f9901ce05e813102e606346058b3900e61aac0b18185032246cc382856d052e0a54272814c80e7063459c8c0b02e602f409887070ce6060c045818109a6139414a801b10020654039811d0ad60d4c2b6842d02a6032c07d4195832a240208ec173031a302c05e87070262060c0c0867309ca01cc08e8086832b05342b6418d831a0baa0c8c32b116106360b980bd0bb204c400986ab03060054009824f026a134c74281471f0e0a54242870507fe14fc00d87810002430440087ad093e10840c64183913e235c4658183119906361ea903e83032ce46058013049e1c1c33984e709ca04b20b9c0bd00c721c404a82f300c6031e26980c70e0904b607b8443030223dc48088f917de1a0a078c2db02e604ca063c4d30026093c3848485031e0ffc03d40bd818e2f4c0788131017a2ce4382817f10ed02f60638bd3031a03c409880030e0a135c26c812d11f623dc4528da1147602f2096c12d17a61c140bfc4d909ae15b4221814d829a03ea063c0f1026205fc59c87050e0e022c43b8d19088615b407d80c70a4d05fe17585d9031a04c43558b69026a091c0bf81468087010c43b418d802601160568095008906265be8117136a23aa0c2c8fb11ee24040d588f881d32ce448088f917de03a2078cdf1181603c4001887c81e304c4009824f16d203c448288fb262202cc0c1c23d023903c65b4818301e208f409a418396d2302c2ec813101e2051c09a817f9106047443b41478296242a09ac013049e22c4452835d114d00fe7d8803e81e3302c00980f1026a051c09f40c396e2030a0b8c00f107505ae0a0813c82cf1a440b2cfc50a4d058e46688d70356233a034c60303f22fea007c00f04a1002e034800a81e703cc0054045808a002a0b0d0b500150576521800a82b72e3c00541558b72002a0a8c5bf0015043e087800a828f258c0054145947a002a0a0c289001502de05b800a827f0b84005405d80ba002a09ec26b001504de0f8800a826b2a1400541339c9a002a095cf7b0015048e0078206822b2474005411393d2002a085cbe5001504268e3800a8083003c0204105981e002a081c25700150406492800a81ff0e7c00540fb801e4b1207cd019001503de007829c81eb3e7c00540f1a36a002a075d1110015039e900800a81c7106c00540df9fda002a06ccf390015035679d800a81a7003c3ce40d196e6002a061ca390015011e023800a8177003c07b40b9844e002a05ac2230015) (ReplayFast.packedGroup 6 0x22f2015ca4d10fa00ac040883e80572adc04140179106000400a85d90b0a004c00b802b007200f402a83b90b4a051433f81c51a5e01fc19e859e807b004c12782b10076009444f403b84a600ea01cc001002a005c015886d04a600e443e803b9b42033a01cc0130b4a18a4085804702d500ae0098b690056093406f84a0805703f4250401780020054009824f05e6005c015887d056200e4012887080730054015801320aa02b459a402b8072004a00bc12907721694314867f038a34bc0aa85f90b3e2ebc49882b4802b005400b8091002e0054009824f1216476448989190a6a1c1438389550d062fa40778d84802f220c00a8001002625a400b40259d0a414c0c7807a802f128407c8175018a048400b80d101b20bba00dc4d31d0a414c0268484802f18cc2e04015802e006c00a8883090221b4043887b00163e1c2aa937b004d005600d80170002004c00a8e85004a3a0a013c775126628dc382870709ca12d2012c27b006e04f200dc8710026000401a801b002e1aac01f8b69004a148c156803b04a600ac42189031176002c160800d004d00ae82f921f007a19a40154025832e3bf401286c0807f004c00080350036005c355890b109a244c45889bb007e23d415680a2807f26ec3c48013049e02c40d18d3905b2336a013c0270f221dd43e087a5191a00fc7c88041146e0bec383403f85ea0be438480590112010201ec13b1179008601080ab01a900ee009824f02be229a01ac09d0b7a0574184864b005f011c073402ba0be068401a4025899a2d5a00dc0170002004c0a2808f0c52004c46688d7113e417c68f80150026093c77e850300dd005e44182f30002004c068801710f2004c127838a802f005c00982f3018e005200bc0010026034417986ab002e01f45b4801b10ea0ab4012810d12150096009824f020e21e200dc0571105005e000801301a2093c00b88cd11ae006c464828f0236050a00dc2f30026015c00a40178002004c068808e80170b4c6594001812600045e9800b002e302c042401780160004007cbd30bb200ea005c01300020094005801717a6006c8d9827b005604c412680e3016a4c4c278804704e2003c293402b80022f4c00980250016005c605801b0e0a135c8d9808b005623e447d88a5025e0a5419f87cc8057004c01280010016005c605870517a62c2c0bf401b80260004012800b002e302c5e986b90431005e5e981670d22149c1a28c171b06003e1738004801700045e980250026000c18e8fbb18161c14266811711da03d42a7824d026205fa000c00f003600bc8d9827b0002004c07980130036003c01782f3002e235c46588cf0016234200bc02f003619cc8d9808b0026093c00b401b800200bc00785d9007a006c01588d7119605c4468403d8002003c009803d049a00fc383827b094201b405a403f805e0094009806900e2180c2d084a107c20364800403d8026009401cc0ad094205d48008b75094e307c9ab4001801e04c401e86730002047426980da8003003c017803d236619cc01c8c0b02620004291804f1106014c436403d807200bc00785d9007a010c43e886d00361c1c1298295019e235a01ec013004a128404b85ac8073003c031401789ca03dc0c3818b14c223e45a3919311f5003e0178013049e120401c8c0b16d200fc00b82f3001e1c148d989011226136426b854f088603da00bc03f16d200e4605802f004a1614009824f0e0a46cc26c84d7007a0a544ad8a8d008a21344898017123101160678048807f2da401c8c0b005e04c4382804b10ee244c2a7817e807312045b480391106003e017887d10ee3034007883280732da400985d9005e00e4022870509b21c1c43e886d052a033c4414039805e00942c28df100a900be0178039181601443838673011600fc26b831b09a60a5446b88cf04c22a3201fc03918160144339870700ba148c02784e50116004c127802f007e00f414a8a8d00a6240448990371eb60334069405d8072302c02887070ce6022c167832f225a00042a78be303d2346454687fb1cc2280472885e4807f00e4028867318161c1c09880010a46013c272808b007e0a5402989011226153c0ca405398161c1c14a80748003022c60582cf065e44b47ad854f0316346454680fb0ff600040658152807b20dc452803d1151014601c8c0b005e1aac012858516d21c1c33984d909ae21b414a8a8d11060126130814a807f00bc436403980721764029803b803621c201ccb69004a17643558585029610ba017c013049e0bcc017803b181619cc383808b007200fc06384d71196233c01e883a807f00bc01d80390022009460587070ce6022c1798013049e00fc291851b009e139407b8187031602a46838841181222e201fc02f00764c9c3394039804a302c38386730116004c05682f3049e16c404a88710072031c27280f702fa4b3403884a90d16166c05f859d07222864099403b804a00bc35585850026176400a801b0296235a017c013015a0bcc012824f005e302c01d803f0a4601dc383867301162da426b80f702fa012401b80b9016a04fc9898765015a13c423781330d16001416d8307053e3492024cc0b0e0e19cc045804910f500fe012802f0076302c1798013049e1c1c339808b16d22df426b807300be23b401ec1e901ed00ee00980ad0b6204040fb8105007a)) (q (ReplayFast.packedGroup 5 0x24002839516de09dc011836f08b205842a389952495001e023801f0212001c6f740178022000c00b80130016000400d8019077e2f4c8a28253013a04f4023827104e6488c02d92cb10fa01942808da112b624cc0d4801d0182008c1b781610c0628ec19f8902803b2e8c00f401b84f61c1c3018140801b002c0088003002e2f4c436887d001a13d447583bb11d9005e0098001006a005c00cc0130002002c126802117a604f40718047014e006427885fd006100665e9827104e605e40188029000d005e000801301b20dbc31e815a8023000c0008013002204f402381590216381401180ab02da00840d3814f01c500460ac80d8801b002c2cc8bd28007004c0058bd3000202b408982df01a204cc0088003032600548a1812b017203ac00b81ad16b200b4014800d0ea2096c194873b000e008c279853b0a6e0fb46488f4b2595005e00080150026034400582df0266000c0c980ad01e2005c3a88126802f002c5e982f30006009c1588013049e052430f807b10e10056000801301a2002c16f81330006064c08980ad17a600343a88465065202340028526801b004c005811300b62f4c1a888748007004c00582df0266044c056800100061d3c0069143025602e40758b59035a1cec01681ef231a335c29d825b0c962e02006c00b0e9e000c00982df0266044c5e98001001a023404d8b710c9600140038137039205e408480ea801b02b4194918d03ea06b405c80471809002e049800b0002091c00980d11819002e00b800b001a005400c891311ae3d5c48c40198076009200ac00d0032002c00b8001002a1584355801d04a6006c46b84d30e0a121430181cc803700e400d88ce803b031c44f400d8032002c00b8001002a1584050802b003a00cc129803b109a246446281e114920ac46d0800d027203243c787b7017500ee129803b00722432019c013049e22a441b889d006622aa01cc261062a28dc9234025804e0ac4009824f004a2e4c53e8659011600f2013c0c711a10096009824f121a233c158802480330064179800b018e21c200cc0150026000409482f30016005c12780a1004e244c42688c500322464019c2b1172629f40928032804f000400a80a1002604a4179800b002e093c00c80b31d8e00e200cc013015a16946ee81770046011c09585268017220c00c801716d221b443d800b10e23e1c50080268057004c2d280351bba05dc12680d90046011c05a40199106004c1798017049e00ac00c887d10e21304875887b1726196401ec0ef01ed0066015801500020064052806680330064015c015000204a400b848101420374015852310fa447401cc8450102) (ReplayFast.packedGroup 3 0x990126002c000801300062f4c0038009001a12ac007800504f604f407991431bde040a007c0130016001c0018bd3000201e418e8148801b0024003800b0002004c00180ad02260b7c35c8271228604ac0758b0f02f10026003800f0015001e00580010026000c050852703ca001c00a801b0031001e29380a702ce18cc0178e048007000c04940058e12131c3834003800a000c0058bd30002001c09e80371d0621c2003c00b000a2f4c13d8b2a800b0034009800b0022000c5e98001003604f400c8047013a0efc00b82e705ca261c82c902d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h105 h110 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u41 := (R u105 Z2064 105)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 Z1223 57),(R u6 Z1925 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),(R (R Z4075 u27 27) u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1484,Z2117,Z2834⟩,⟨⟨Z878,Z4152,Z878,Z878⟩,(R (R Z1612 u64 64) u160 160),(R u43 Z2393 43),Z3158⟩,⟨(R u6 Z1065 6),(R u43 Z1751 43),(R (R Z2592 u113 113) u122 122),Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2263,Z2854⟩,⟨Z925,Z1632,(R Z2434 u107 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z1100 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2644 u113 113) u123 123),Z3390⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z4041,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1412,Z2013,Z2793⟩,⟨⟨(R Z789 u72 72),Z4110,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1526,(R u105 Z2315 105),Z2886⟩,⟨Z981,(R u105 (R u65 Z1675 65) 105),(R Z2482 u110 110),Z3292⟩,⟨(R u71 Z1144 71),Z1847,Z2688,Z3505⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4058,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R (R Z1451 u61 61) u157 157),Z2045,Z2812⟩,⟨⟨Z845,Z4136,Z845,Z845⟩,Z1569,Z2343,Z2908⟩,⟨Z1019,Z1721,Z2541,Z3308⟩,⟨Z1181,Z1886,Z2706,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3742,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1269,(R u70 Z1944 70),Z2756⟩,⟨⟨(R u6 Z651 6),Z4079,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2838⟩,⟨⟨Z886,Z4156,Z886,Z886⟩,Z1619,(R Z2406 u15 15),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z1073 6),(R u43 Z1763 43),Z2613,Z3359⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3825,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2780⟩,⟨⟨Z739,Z4097,Z739,Z739⟩,Z1511,(R (R Z2273 u76 76) u107 107),Z2858⟩,⟨(R (R Z945 u67 67) u91 91),Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1110,Z1828,Z2676,Z3443⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4045,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R (R Z1422 u76 76) u91 91),Z2022,Z2800⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,Z2330,Z2891⟩,⟨Z990,Z1693,Z2486,Z3296⟩,⟨(R u71 Z1152 71),Z1851,Z2692,Z3521⟩⟩,⟨⟨⟨Z612,Z4062,Z612,Z612⟩,Z1456,Z2054,Z2817⟩,⟨⟨Z854,Z4140,Z854,Z854⟩,(R Z1581 u91 91),Z2351,(R u57 Z2927 57)⟩,⟨Z1035,Z1730,Z2560,Z3312⟩,⟨(R Z1189 u8 8),(R Z1900 u69 69),(R Z2723 u181 181),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3750,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1286,Z1958,Z2760⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,(R u105 Z2147 105),Z2843⟩,⟨⟨(R Z896 u66 66),Z4160,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1623,Z2416,Z3199⟩,⟨(R Z1079 u150 150),Z1784,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3376⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4032,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u12 Z758 12),Z4101,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1516,Z2280,Z2869⟩,⟨Z951,(R u1 Z1647 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3247⟩,⟨(R u7 Z1122 7),Z1833,Z2680,Z3472⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4049,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1429,(R Z2033 u8 8),Z2804⟩,⟨⟨(R u1 Z804 1),Z4119,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,Z2334,Z2899⟩,⟨Z998,Z1699,(R u57 Z2496 57),Z3300⟩,⟨Z1158,Z1869,Z2696,Z3546⟩⟩,⟨⟨⟨Z622,(R (R Z4066 u27 27) u91 91),Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),(R Z2062 u72 72),Z2821⟩,⟨⟨Z863,Z4144,Z863,Z863⟩,(R Z1586 u91 91),Z2355,Z3096⟩,⟨Z1043,(R Z1741 u66 66),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3316⟩,⟨Z1200,(R u6 Z1912 6),Z2729,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3774,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),Z2765⟩,⟨⟨(R Z682 u110 110),Z4088,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1499,(R u43 (R u11 Z2188 11) 43),Z2847⟩,⟨⟨Z905,Z4164,Z905,Z905⟩,Z1627,(R Z2429 u107 107),(R (R Z3208 u110 110) u125 125)⟩,⟨(R u70 Z1093 70),Z1799,Z2639,Z3384⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4036,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u12 Z1392 12),(R u71 Z2003 71),Z2788⟩,⟨⟨Z775,Z4106,Z775,Z775⟩,Z1520,(R (R (R Z2299 u41 41) u61 61) u173 173),(R (R Z2882 u52 52) u184 184)⟩,⟨(R (R Z976 u52 52) u148 148),(R u1 Z1659 1),Z2469,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z1129 7),Z1839,Z2684,Z3495⟩⟩,⟨⟨⟨(R (R (R u12 Z553 12) u44 44) u140 140),Z4054,(R (R (R u12 Z553 12) u44 44) u140 140),(R (R (R u12 Z553 12) u44 44) u140 140)⟩,Z1434,Z2039,Z2808⟩,⟨⟨(R u65 Z821 65),Z4132,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1560 u15 15) u27 27),Z2339,Z2903⟩,⟨Z1002,Z1707,(R u57 Z2503 57),Z3304⟩,⟨Z1172,Z1880,Z2700,Z3555⟩⟩,⟨⟨⟨Z633,(R (R Z4071 u27 27) u91 91),Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),(R u121 (R u105 Z2100 105) 121),Z2830⟩,⟨⟨Z872,Z4148,Z872,Z872⟩,Z1595,Z2385,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z1053 u69 69),(R Z1745 u66 66),Z2586,Z3320⟩,⟨(R Z1210 u72 72),(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3689,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2753⟩,⟨⟨(R u6 Z647 6),(R (R Z4076 u27 27) u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,Z2135,Z2835⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R (R Z1613 u64 64) u160 160),(R u43 Z2394 43),Z3178⟩,⟨(R u6 Z1067 6),Z1752,(R Z2593 u122 122),Z3328⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3818,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2266,Z2855⟩,⟨Z928,Z1634,Z2435,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z1102 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2646 u113 113) u123 123),Z3415⟩⟩,⟨⟨⟨Z453,Z4042,Z453,Z453⟩,Z1414,Z2016,Z2794⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4111,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1528,Z2317,Z2887⟩,⟨Z982,(R u65 Z1679 65),(R Z2483 u110 110),Z3293⟩,⟨(R u71 Z1146 71),Z1848,Z2689,Z3506⟩⟩,⟨⟨⟨Z607,Z4059,Z607,Z607⟩,(R (R Z1452 u61 61) u157 157),Z2048,Z2813⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,Z1570,Z2345,Z2909⟩,⟨Z1022,Z1722,Z2547,Z3309⟩,⟨(R Z1184 u8 8),Z1890,Z2707,Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3743,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1274,(R u70 Z1947 70),Z2757⟩,⟨⟨(R u6 Z653 6),Z4081,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2839⟩,⟨⟨Z889,Z4157,Z889,Z889⟩,Z1620,Z2410,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u6 Z1074 6),(R Z1769 u3 3),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,(R u71 Z1991 71),Z2781⟩,⟨⟨(R u12 Z751 12),Z4098,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1512,(R (R Z2274 u76 76) u107 107),Z2859⟩,⟨(R (R Z948 u67 67) u91 91),Z1638,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u7 Z1116 7),Z1829,Z2677,Z3445⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4046,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R (R Z1425 u76 76) u91 91),Z2023,Z2801⟩,⟨⟨(R u1 Z798 1),Z4116,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,Z2331,Z2892⟩,⟨Z992,Z1695,(R Z2487 u110 110),Z3297⟩,⟨(R u71 Z1153 71),Z1852,Z2693,Z3524⟩⟩,⟨⟨⟨Z616,(R (R Z4063 u27 27) u91 91),Z616,Z616⟩,Z1457,(R Z2059 u72 72),Z2818⟩,⟨⟨Z856,Z4141,Z856,Z856⟩,(R Z1582 u91 91),Z2352,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z1037,Z1731,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3313⟩,⟨Z1193,(R Z1901 u69 69),(R (R Z2724 u61 61) u181 181),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3756,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2761⟩,⟨⟨(R u70 Z670 70),Z4085,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,(R u105 Z2152 105),Z2844⟩,⟨⟨(R Z897 u66 66),Z4161,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1624,Z2418,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u70 Z1086 70),(R (R Z1794 u67 67) u107 107),(R (R Z2620 u59 59) u179 179),Z3378⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z4033 u27 27) u91 91),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u12 Z1389 12),(R u71 Z1999 71),Z2785⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z4102,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1517,Z2285,Z2875⟩,⟨Z952,(R u1 Z1650 1),Z2466,Z3257⟩,⟨(R u7 Z1124 7),Z1834,Z2681,Z3488⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z4050,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1430,(R Z2034 u8 8),Z2805⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1543,Z2335,Z2900⟩,⟨Z999,Z1701,(R u57 Z2497 57),Z3301⟩,⟨Z1163,(R Z1874 u5 5),Z2697,Z3547⟩⟩,⟨⟨⟨Z625,(R (R Z4068 u27 27) u91 91),Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),(R Z2063 u72 72),Z2823⟩,⟨⟨(R Z866 u2 2),Z4145,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1587,Z2382,Z3097⟩,⟨Z1045,(R Z1742 u66 66),Z2579,Z3317⟩,⟨Z1202,(R u6 Z1914 6),Z2730,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3810,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),Z2766⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z2849⟩,⟨⟨Z911,Z4165,Z911,Z911⟩,Z1628,(R Z2430 u107 107),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u70 Z1095 70),Z1812,(R (R Z2641 u113 113) u123 123),Z3385⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4037,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1393,(R u71 Z2004 71),Z2790⟩,⟨⟨Z781,Z4107,Z781,Z781⟩,Z1522,(R (R (R Z2301 u41 41) u61 61) u173 173),(R (R Z2883 u64 64) u184 184)⟩,⟨(R (R Z977 u52 52) u148 148),(R (R Z1661 u41 41) u161 161),Z2470,(R Z3261 u125 125)⟩,⟨(R u7 Z1130 7),Z1840,Z2685,Z3498⟩⟩,⟨⟨⟨Z580,Z4055,Z580,Z580⟩,Z1439,Z2040,Z2809⟩,⟨⟨(R u65 Z824 65),Z4133,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2340,Z2904⟩,⟨Z1003,Z1710,(R u57 Z2505 57),Z3305⟩,⟨Z1174,Z1881,Z2701,Z3559⟩⟩,⟨⟨⟨(R u6 Z635 6),(R (R Z4072 u27 27) u91 91),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,(R u121 (R u105 Z2107 105) 121),Z2831⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,Z1601,(R u43 Z2387 43),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z1054 u69 69),Z1746,(R (R Z2588 u113 113) u122 122),Z3321⟩,⟨(R Z1212 u72 72),(R u6 Z1921 6),(R (R Z2748 u113 113) u125 125),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1234 57),(R u70 Z1938 70),Z2754⟩,⟨⟨(R u6 Z648 6),Z4077,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2836⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,Z1614,Z2396,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z1069 6),(R u43 Z1754 43),Z2594,Z3352⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3823,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),Z2776⟩,⟨⟨(R u71 Z732 71),Z4095,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,(R (R Z2271 u76 76) u107 107),Z2856⟩,⟨Z931,Z1635,Z2437,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z1103 70),Z1826,Z2674,Z3417⟩⟩,⟨⟨⟨Z457,Z4043,Z457,Z457⟩,Z1416,Z2017,Z2796⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4112,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1529,(R u105 Z2320 105),Z2888⟩,⟨Z985,(R u105 (R u65 Z1681 65) 105),(R Z2484 u110 110),Z3294⟩,⟨(R u71 Z1148 71),Z1849,Z2690,Z3517⟩⟩,⟨⟨⟨Z609,Z4060,Z609,Z609⟩,(R (R Z1453 u61 61) u157 157),Z2049,Z2814⟩,⟨⟨Z849,Z4138,Z849,Z849⟩,Z1575,Z2346,Z2910⟩,⟨(R Z1025 u5 5),Z1725,Z2548,Z3310⟩,⟨(R Z1186 u8 8),Z1892,(R (R Z2721 u61 61) u181 181),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3746,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1275,(R u70 Z1950 70),Z2758⟩,⟨⟨(R u70 Z661 70),Z4082,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2840⟩,⟨⟨(R Z892 u66 66),Z4158,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1621,Z2411,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u6 Z1076 6),Z1775,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1386,(R u71 Z1993 71),Z2782⟩,⟨⟨(R u12 Z752 12),Z4099,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1513,Z2276,Z2862⟩,⟨(R (R Z949 u67 67) u91 91),Z1639,(R (R Z2459 u64 64) u176 176),Z3245⟩,⟨(R u7 Z1118 7),Z1830,Z2678,Z3446⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4047,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R (R Z1426 u76 76) u91 91),Z2025,Z2802⟩,⟨⟨(R u1 Z800 1),Z4117,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2332,Z2896⟩,⟨Z994,Z1696,(R u57 Z2490 57),Z3298⟩,⟨(R u71 Z1155 71),Z1860,Z2694,Z3525⟩⟩,⟨⟨⟨Z618,(R (R Z4064 u27 27) u91 91),Z618,Z618⟩,Z1462,(R Z2060 u72 72),Z2819⟩,⟨⟨Z858,Z4142,Z858,Z858⟩,(R Z1583 u91 91),Z2353,Z3052⟩,⟨Z1039,Z1733,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3314⟩,⟨Z1196,(R Z1904 u69 69),(R (R Z2725 u61 61) u181 181),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3757,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2762⟩,⟨⟨(R u70 Z673 70),Z4086,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,Z2158,Z2845⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,Z1625,Z2422,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z1089 70),(R (R Z1796 u67 67) u107 107),Z2627,Z3380⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4034,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1390,(R u71 Z2000 71),Z2786⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,Z1518,Z2291,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R Z973 u52 52) u148 148),(R u1 Z1653 1),Z2467,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z1126 7),Z1836,Z2682,Z3489⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z4051,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1431,(R Z2035 u8 8),Z2806⟩,⟨⟨(R u1 Z808 1),Z4121,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,Z2336,Z2901⟩,⟨Z1000,Z1704,(R u57 Z2499 57),Z3302⟩,⟨Z1168,(R Z1875 u5 5),Z2698,Z3550⟩⟩,⟨⟨⟨(R Z627 u69 69),(R (R Z4069 u27 27) u91 91),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R u121 (R u105 Z2096 105) 121),Z2824⟩,⟨⟨(R Z868 u2 2),Z4146,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1589,(R u43 Z2383 43),Z3098⟩,⟨Z1048,(R Z1743 u66 66),Z2580,Z3318⟩,⟨Z1204,(R u6 Z1915 6),Z2736,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3811,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1306,(R u7 Z1973 7),Z2767⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1502,Z2260,Z2850⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4166,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1629,(R Z2431 u107 107),Z3211⟩,⟨(R u70 Z1097 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2642 u113 113) u123 123),Z3386⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4039,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u12 Z1394 12),Z2005,Z2791⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4108,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1523,(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z979,(R u65 Z1670 65),Z2479,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z1139 71),Z1842,Z2686,Z3500⟩⟩,⟨⟨⟨Z590,Z4056,Z590,Z590⟩,(R Z1449 u157 157),Z2042,Z2810⟩,⟨⟨(R u65 Z830 65),Z4134,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2341,Z2906⟩,⟨Z1004,(R Z1715 u2 2),(R u57 Z2506 57),Z3306⟩,⟨Z1176,Z1883,Z2703,Z3560⟩⟩,⟨⟨⟨(R u6 Z638 6),(R (R Z4073 u27 27) u91 91),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1482,(R u121 (R u105 Z2109 105) 121),Z2832⟩,⟨⟨Z875,Z4150,Z875,Z875⟩,(R (R Z1609 u64 64) u160 160),(R u43 Z2388 43),(R (R Z3102 u122 122) u123 123)⟩,⟨Z1057,(R u43 Z1748 43),(R (R Z2589 u113 113) u122 122),Z3323⟩,⟨(R Z1213 u72 72),(R u6 Z1923 6),(R Z2750 u125 125),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1237 u9 9) u27 27),(R u70 Z1941 70),Z2755⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2837⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,Z1618,(R u43 Z2399 43),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z1071 6),(R u43 Z1760 43),Z2606,Z3353⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3824,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R (R Z1320 u89 89) u122 122),(R Z1979 u167 167),Z2777⟩,⟨⟨(R Z735 u75 75),Z4096,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1510,(R (R Z2272 u76 76) u107 107),Z2857⟩,⟨Z937,Z1636,Z2450,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z1105,Z1827,Z2675,Z3441⟩⟩,⟨⟨⟨Z466,Z4044,Z466,Z466⟩,Z1419,Z2019,Z2797⟩,⟨⟨Z792,Z4114,Z792,Z792⟩,Z1530,(R (R Z2326 u110 110) u125 125),Z2890⟩,⟨Z986,(R u105 (R u65 Z1684 65) 105),(R Z2485 u110 110),Z3295⟩,⟨(R u71 Z1150 71),Z1850,Z2691,Z3519⟩⟩,⟨⟨⟨Z610,Z4061,Z610,Z610⟩,(R (R Z1454 u61 61) u157 157),Z2051,Z2815⟩,⟨⟨Z850,Z4139,Z850,Z850⟩,Z1576,Z2348,Z2911⟩,⟨(R Z1027 u5 5),Z1727,Z2551,Z3311⟩,⟨(R Z1187 u8 8),Z1895,(R (R Z2722 u61 61) u181 181),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3749,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1277,(R Z1952 u110 110),Z2759⟩,⟨⟨(R u70 Z664 70),Z4083,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,(R u105 Z2145 105),Z2841⟩,⟨⟨(R Z894 u66 66),Z4159,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1622,Z2412,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u6 Z1077 6),Z1778,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3375⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3868,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u12 Z1387 12),(R u71 Z1994 71),Z2783⟩,⟨⟨Z755,Z4100,Z755,Z755⟩,Z1514,Z2278,Z2863⟩,⟨(R (R Z950 u67 67) u91 91),(R u1 Z1644 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3246⟩,⟨(R u7 Z1120 7),Z1832,Z2679,Z3470⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),(R (R Z4048 u27 27) u91 91),(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1428,Z2028,Z2803⟩,⟨⟨(R u1 Z802 1),Z4118,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1536,Z2333,Z2897⟩,⟨Z995,Z1698,(R u57 Z2493 57),Z3299⟩,⟨(R u71 Z1156 71),Z1866,Z2695,Z3545⟩⟩,⟨⟨⟨Z619,(R (R Z4065 u27 27) u91 91),Z619,Z619⟩,Z1468,(R Z2061 u72 72),Z2820⟩,⟨⟨Z860,Z4143,Z860,Z860⟩,(R Z1585 u91 91),Z2354,Z3095⟩,⟨Z1041,Z1736,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3315⟩,⟨Z1198,Z1905,(R (R Z2726 u61 61) u181 181),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3773,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),Z2764⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,(R (R Z2169 u110 110) u122 122),Z2846⟩,⟨⟨Z902,Z4163,Z902,Z902⟩,Z1626,Z2424,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u70 Z1091 70),(R (R Z1798 u67 67) u107 107),Z2630,Z3382⟩⟩,⟨⟨⟨Z421,Z4035,Z421,Z421⟩,(R u12 Z1391 12),(R u71 Z2002 71),Z2787⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,Z1519,(R (R (R Z2297 u41 41) u61 61) u173 173),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z975 u52 52) u148 148),(R u1 Z1656 1),Z2468,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z1127 7),Z1837,Z2683,Z3491⟩⟩,⟨⟨⟨(R u12 Z538 12),Z4052,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1433,Z2038,Z2807⟩,⟨⟨(R u1 Z811 1),Z4122,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1555 u15 15) u27 27),Z2337,Z2902⟩,⟨Z1001,Z1705,(R u57 Z2502 57),Z3303⟩,⟨Z1170,(R Z1876 u5 5),Z2699,Z3553⟩⟩,⟨⟨⟨(R Z628 u69 69),(R (R Z4070 u27 27) u91 91),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u121 (R u105 Z2098 105) 121),Z2829⟩,⟨⟨(R Z870 u2 2),Z4147,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1590,Z2384,(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z1051 u69 69),(R Z1744 u66 66),Z2583,Z3319⟩,⟨Z1207,(R u6 Z1918 6),Z2742,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3816,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1309,(R u7 Z1974 7),Z2768⟩,⟨⟨(R u71 Z721 71),Z4091,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1505,Z2261,Z2853⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4167,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1630,(R Z2433 u107 107),Z3231⟩,⟨(R u70 Z1099 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2643 u113 113),Z3388⟩⟩,⟨⟨⟨Z440,Z4040,Z440,Z440⟩,(R u12 Z1395 12),Z2011,Z2792⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4109,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1525,(R u105 Z2313 105),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z980,(R u65 Z1673 65),Z2481,Z3291⟩,⟨(R u71 Z1142 71),Z1846,Z2687,Z3501⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4057,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R (R Z1450 u61 61) u157 157),Z2043,Z2811⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4135,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1564,Z2342,Z2907⟩,⟨Z1013,(R Z1716 u2 2),Z2511,Z3307⟩,⟨Z1178,Z1884,Z2704,Z3602⟩⟩,⟨⟨⟨(R u6 Z642 6),(R (R Z4074 u27 27) u91 91),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1483,(R (R u105 Z2112 105) u107 107),Z2833⟩,⟨⟨Z876,Z4151,Z876,Z876⟩,(R (R Z1610 u64 64) u160 160),Z2390,(R Z3104 u122 122)⟩,⟨(R u6 Z1063 6),Z1749,(R (R Z2591 u113 113) u122 122),Z3325⟩,⟨(R Z1215 u72 72),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
