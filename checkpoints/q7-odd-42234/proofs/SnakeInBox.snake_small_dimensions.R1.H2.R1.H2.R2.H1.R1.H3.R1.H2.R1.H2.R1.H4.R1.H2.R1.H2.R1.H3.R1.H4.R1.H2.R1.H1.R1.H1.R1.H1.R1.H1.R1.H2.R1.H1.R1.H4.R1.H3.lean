import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2476229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358887647) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 6107521091) (lf 1859683)) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (lf 846777897163571364) (lf 16175079633) (lf 7449894955)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 15101272217) (lf 132507192107217))) (node (node (node (lf 1597587) (lf 141304358904033) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 14228267092) (lf 15503581351) (lf 15503581351)) (lf 15235375299) (lf 69825364451407)) (node (node (lf 663569) (lf 3457315) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1876069)) (node (node (lf 101715094446217) (lf 3490139) (lf 101715094446217) (lf 101715094446217)) (lf 104465551376534) (lf 14698569923) (lf 8389500973)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091061) (lf 51133398278171) (lf 2056419))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 17046839422) (lf 32438613270563) (lf 32438613270563)) (lf 15369609413) (lf 140202699612319)) (node (node (lf 14161240211) (lf 3473717) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 125909249589412)) (node (node (lf 102815008792731) (lf 3424615) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 121510330785989) (lf 1135039063399170220)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 1564831) (lf 9224362949183415074970) (lf 16980599003))) (node (node (node (lf 1286289) (lf 3326217) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 119858042454056) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 123710025212121)) (node (node (lf 117108257235091) (lf 3457347) (lf 117108257235091) (lf 117108257235091)) (lf 31339638579221) (lf 16040714443) (lf 6913040425)) (node (node (lf 4093878293) (lf 3539315) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 122060287918278) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 11275395112) (lf 29139809902627) (lf 29139809902627)) (lf 17248542897) (lf 68725987057693) (lf 141304224653533)))) (node (node (node (node (lf 548871) (lf 1153061709118554334) (lf 548871) (lf 548871)) (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 9298167940976811344076)) (node (node (lf 1695889) (lf 3424537) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 6778806307)) (node (node (lf 10671546515) (lf 3227987) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 5704933443) (lf 1630363545496010794)) (node (node (lf 6375596055) (lf 3408255) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 15101272277) (lf 141303419347121))) (node (node (node (lf 73733) (lf 141304224751841) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 15033573472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 100344827939109294114947140) (lf 59930162520133)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 48933972369429) (lf 68726792429645)) (node (node (lf 10625473221738958618640) (lf 11275378728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100905971869) (lf 12765570287955625000986) (lf 1859763))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833058) (lf 116558433779736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 1843297)) (node (node (lf 46730922074131) (lf 3211577) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482931) (lf 139653278580836) (lf 1482931) (lf 1482931)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 8117540287063797563540) (lf 8523751535)) (node (node (lf 87650737709102135901454371) (lf 16107217008) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325103) (lf 53332555817037) (lf 16846119099))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 14027382921) (lf 123710025179345)) (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (lf 31339638464533) (lf 8781650092566125297862) (lf 8121098341)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 122059885166742) (lf 140203907735759)) (node (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (lf 17248526521) (lf 123709890978005) (lf 1153060609606910140)))) (node (node (node (node (lf 9518817198302440767492) (lf 1148555359906676926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 10201735192) (lf 11342766243) (lf 11342766243)) (lf 97322144410151951708749891) (lf 9298154428528259072156)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 119860459299010) (lf 811075)) (node (node (lf 31338296188949) (lf 3391829) (lf 31338296188949) (lf 31338296188949)) (lf 12819259559) (lf 12470404363979179180050) (lf 7584194661)) (node (node (lf 12819112095) (lf 3539327) (lf 12819112095) (lf 12819112095)) (lf 16980091067) (lf 136903762026649) (lf 1085498367919390896))) (node (node (node (lf 1122437) (lf 17249050849) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953940565910645915652) (lf 17114603743)) (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849705) (lf 138553095848026) (lf 132503030849705) (lf 132503030849705)) (lf 15906480331) (lf 7315693605)) (node (node (lf 50029859676187) (lf 3490145) (lf 50029859676187) (lf 50029859676187)) (lf 12416622761) (lf 51133264076821) (lf 132507057823917)) (node (node (lf 123705863954585) (lf 12483338298) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 138003676373211) (lf 8120901689))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95669055742114) (lf 126454038577176) (lf 95669055742114) (lf 95669055742114)) (lf 1630403) (lf 53332690018385)) (node (node (lf 29139004497941) (lf 3440955) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 139653412798566) (lf 1532083) (lf 1532083)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 990910679573102740) (lf 69826572574799)) (node (node (lf 15235063971) (lf 16912523388) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 68725718605909) (lf 208915598770268))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 114362498449544) (lf 123709890961569)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363446580124630417428) (lf 12396716465226540220432) (lf 1621361844068073572)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 9224227824150620029082) (lf 66526426865689) (lf 1144046262788341966)) (node (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 17248493729) (lf 121510733455565) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 17249067261) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 12080783412) (lf 15503532199) (lf 15503532199)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 1187857) (lf 3211553) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 15369789603)) (node (node (lf 84628054252200188107210760) (lf 3539285) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465954128038) (lf 14295916691) (lf 8389501029)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 16711884953) (lf 811091))) (node (node (node (lf 73735) (lf 17248952545) (lf 73735) (lf 73735)) (node (lf 828759099802173576) (lf 16644186232) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747289283) (lf 14967070927)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 131956428636256) (lf 16174686377) (lf 16174686377)) (lf 14832738501) (lf 130307497681093)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 1515673) (lf 12544200349672429731860) (lf 139104127590573)) (node (node (lf 15100813465) (lf 14630821978) (lf 15100813465) (lf 15100813465)) (lf 12819325103) (lf 9224371956933029675210) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3383707) (lf 237573) (lf 237573)) (node (lf 4094009387) (lf 139648178307096) (lf 4094009387) (lf 4094009387)) (lf 1892551) (lf 12986944728738600517664)) (node (node (lf 83417800140907063963435012) (lf 3277119) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3391859) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 14967054487) (lf 7449927727)) (node (node (lf 12013887651) (lf 1187975) (lf 12013887651) (lf 12013887651)) (lf 17248542909) (lf 53332555767885) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 132506252353743) (lf 7449976875)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 16711885013) (lf 1144045712428351662)) (node (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 1153025970829394080) (lf 139103053766813) (lf 210015244501054))))) (node (node (node (node (node (lf 286725) (lf 141304358887615) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468971) (lf 139650057355316) (lf 7449468971) (lf 7449468971)) (lf 12175256455500821782594) (lf 6913040483)) (node (node (lf 10671562903) (lf 3244369) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 6644391979)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 2040025) (lf 132507192107185))) (node (node (node (lf 1597603) (lf 17249067249) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 14630469649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 1187977) (lf 3522851) (lf 1187977) (lf 1187977)) (node (lf 26941189365801) (lf 138552693194836) (lf 26941189365801) (lf 26941189365801)) (lf 6241755205) (lf 7315693667)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 14698569875) (lf 68727060930661)) (node (node (lf 1318945) (lf 10200743941) (lf 1318945) (lf 1318945)) (lf 16980091053) (lf 52232909905995) (lf 2056403))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 92369177608216) (lf 3959791659) (lf 3959791659)) (lf 15369674949) (lf 17114587343)) (node (node (lf 7748434236364146507923) (lf 3506485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 1062975421309026468)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (lf 12416622761) (lf 121510599237829) (lf 1135037413527748780)) (node (node (lf 6644080675) (lf 15435874309) (lf 6644080675) (lf 6644080675)) (lf 2089151) (lf 9224371956382669815962) (lf 16980598971))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 90673421238059478307651620) (lf 123156577386536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027382981) (lf 123710025212113)) (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834789) (lf 14966972615) (lf 8121098343)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 122060287918230) (lf 140203907735783)) (node (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 17248542881) (lf 68725718556749) (lf 141304224522429)))) (node (node (node (node (lf 286739) (lf 1153061709118554302) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 17046683655) (lf 56628003266595) (lf 56628003266595)) (lf 5570617411) (lf 8265136760400524181660)) (node (node (lf 1302663) (lf 3490073) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 843875)) (node (node (lf 1237139) (lf 3277139) (lf 1237139) (lf 1237139)) (lf 12416606359) (lf 5704933395) (lf 1630362445313294378)) (node (node (lf 6375858207) (lf 3441023) (lf 6375858207) (lf 6375858207)) (lf 12685107381) (lf 123709622493337) (lf 132507057660081))) (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 15301640209) (lf 97318121824421) (lf 97318121824421)) (lf 55531042086981) (lf 140202833862875)) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 126458467762266) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027432139) (lf 59930162520101)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 51132995625029) (lf 68726792429613)) (node (node (lf 10625756950164884652048) (lf 12080021509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298010295745849426076) (lf 12765570287955624935450) (lf 1728691))) (node (node (node (lf 9739988966106397196292) (lf 3326211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 1468216364241534982) (lf 53332690051161)) (node (node (lf 29139004465171) (lf 3277113) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 131956831289446) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 131407143526599)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 990910679573217428) (lf 7584211023)) (node (node (lf 11208532131) (lf 16643981317) (lf 11208532131) (lf 11208532131)) (lf 12819325087) (lf 68725987057755) (lf 1144052860663316666))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 14564335813) (lf 123710025179297)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 1712209) (lf 7584129065)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 1777753) (lf 140203907735727)) (node (node (lf 88255274378863047984037892) (lf 14227767303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685025441) (lf 123709890977997) (lf 1153060609606779068)))) (node (node (node (node (lf 1204357) (lf 141304359002361) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 811043)) (node (node (lf 84628054144109948558278664) (lf 3424597) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819259543) (lf 1745107) (lf 8389533805)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 16711950553) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 141303956250849) (lf 1220741) (lf 1220741)) (node (lf 828759099802173604) (lf 16107044881) (lf 828759099802173604) (lf 828759099802173604)) (lf 13758931139) (lf 15101321375)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 139652607492186) (lf 16174686383) (lf 16174686383)) (lf 14027432133) (lf 6778560549)) (node (node (lf 50029725442067) (lf 3514795) (lf 50029725442067) (lf 50029725442067)) (lf 12416622745) (lf 48933972254741) (lf 139104396091597)) (node (node (lf 15100813471) (lf 14227767301) (lf 15100813471) (lf 15100813471)) (lf 1432179320012783646) (lf 122610379350171) (lf 206716306915384))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (node (lf 102266125508770) (lf 131951596797976) (lf 102266125508770) (lf 102266125508770)) (lf 15503777987) (lf 53332690018337)) (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (lf 100949364644900102929465414) (lf 130857387704518)) (node (node (lf 981886983952629915) (lf 3457393) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 14564352199) (lf 69826572574767)) (node (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 51133398294557) (lf 208915598770236))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 118760544960648) (lf 123709890896033)) (node (node (lf 7822122132367603810436) (lf 3162443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 123709085573325) (lf 1621361844068057128)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 9224227824150619963546) (lf 66526963769369) (lf 1144046262788341934)) (node (node (lf 125905692565667) (lf 15033171975) (lf 125905692565667) (lf 125905692565667)) (lf 855787295642878112) (lf 139103053766869) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 12482723857) (lf 11745419427) (lf 11745419427)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 139273) (lf 3244321) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 15504007363)) (node (node (lf 84628054252200188107194376) (lf 3359067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104465954128022) (lf 1794259) (lf 7315693645)) (node (node (lf 12819095703) (lf 139269) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 1794139) (lf 811059))) (node (node (node (lf 188423) (lf 9482770506747171700960) (lf 188423) (lf 188423)) (node (lf 828759099802157192) (lf 16912449553) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840311491) (lf 17114587355)) (node (node (lf 12013707411) (lf 3375413) (lf 12013707411) (lf 12013707411)) (node (lf 8855234388183685070992) (lf 136354475212896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 2039993) (lf 12544182333624451366932) (lf 1135039063399366860)) (node (node (lf 8264866511433774596240) (lf 15033171973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819325087) (lf 8191345281055680184474) (lf 16711876792))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 13893165251) (lf 12986944728738600452128)) (node (node (lf 83418980732527781374738436) (lf 3309887) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 34638576115755) (lf 14564253847) (lf 8523735119)) (node (node (lf 15235113123) (lf 10200743943) (lf 15235113123) (lf 15235113123)) (lf 12819308721) (lf 68725987057749) (lf 141304224768237))) (node (node (node (lf 253959) (lf 3227925) (lf 253959) (lf 253959)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 5167996995) (lf 9445746397716005126304)) (node (node (lf 1252017190627065862) (lf 3457357) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 101716973625493) (lf 15101206733) (lf 7315677259)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 14564368537) (lf 1974385)) (node (node (lf 125906229469349) (lf 15435874311) (lf 125906229469349) (lf 125906229469349)) (lf 1153025970560958624) (lf 123709890928845) (lf 1720444884026638398))))) (node (node (node (node (node (lf 155655) (lf 141304358756543) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 827491)) (node (node (lf 1253527) (lf 3342673) (lf 1253527) (lf 1253527)) (lf 828761849185206420) (lf 1728595) (lf 1630363545496207434)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 1777817) (lf 141303419363505))) (node (node (node (lf 873787397950718084) (lf 17249067233) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 12913288357932668928030)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 62125695688749) (lf 139652204838996) (lf 62125695688749) (lf 62125695688749)) (lf 7315497029) (lf 6778806341)) (node (node (lf 7969714099905612644488) (lf 3342685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 1744981) (lf 68727060930637)) (node (node (lf 53328528793625) (lf 10201636888) (lf 53328528793625) (lf 53328528793625)) (lf 16980091037) (lf 52232909840411) (lf 2056371))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 98966247473176) (lf 3959808043) (lf 3959808043)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 1220629) (lf 3522869) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 129757741613220)) (node (node (lf 120409073885339) (lf 3228009) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 121510330671253) (lf 1957999)) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (lf 17114325167) (lf 1810525) (lf 17114816731))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 14564253893) (lf 141302345490653)) (node (node (lf 117108525670547) (lf 3195205) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 16040714439) (lf 7584145449)) (node (node (lf 85837127663781805736280084) (lf 3375481) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584825526706189451290) (lf 118761350283414) (lf 132507192058063)) (node (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 12685090993) (lf 68725718556701) (lf 139104127525053)))) (node (node (node (node (lf 548883) (lf 1153061709118423230) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 17046757502) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570650179) (lf 9298167940976811344028)) (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 113263389532354) (lf 6913024067)) (node (node (lf 1302679) (lf 3342675) (lf 1302679) (lf 1302679)) (lf 12819308711) (lf 6107586627) (lf 1630363544824922154)) (node (node (lf 10805829787) (lf 3473791) (lf 10805829787) (lf 10805829787)) (lf 12685107373) (lf 16711885013) (lf 1153054011731837136))) (node (node (node (lf 303109) (lf 141304224686305) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 15302008932) (lf 92919941079177) (lf 92919941079177)) (lf 11953868503918561476612) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 131956025983066) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 55531981545509)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1405189058262794264) (lf 51132995624981) (lf 139104396091621)) (node (node (lf 10805829789) (lf 12080685108) (lf 10805829789) (lf 10805829789)) (lf 1564735) (lf 12765561280206010400794) (lf 137454121795762))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 1468229558381068294) (lf 53332690051153)) (node (node (lf 46731190509587) (lf 3359035) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (lf 6375989323) (lf 131407143526567)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 972894631594852500) (lf 7584210991)) (node (node (lf 11476967587) (lf 16644087928) (lf 11476967587) (lf 11476967587)) (lf 17114325179) (lf 53332555816989) (lf 2072701))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 118761216065732) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782372) (lf 62128917192783) (lf 8120999977)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 7010609527555859234970) (lf 66526963769429) (lf 140203773452495)) (node (node (lf 99517145063587) (lf 14228185172) (lf 99517145063587) (lf 99517145063587)) (lf 17248526513) (lf 139103322218715) (lf 1139548160517701820)))) (node (node (node (node (lf 1335429) (lf 141304359002353) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 11275477032) (lf 11745435815) (lf 11745435815)) (lf 13624713411) (lf 1826911)) (node (node (lf 1695919) (lf 3522845) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 15504023779)) (node (node (lf 84628054252200188107210772) (lf 3473749) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12013854871) (lf 14698586323) (lf 7584194637)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 15101272217) (lf 1153054011731607728))) (node (node (node (lf 1351813) (lf 17249018097) (lf 1351813) (lf 1351813)) (node (lf 792726454291169416) (lf 16107315312) (lf 792726454291169416) (lf 792726454291169416)) (lf 14295802051) (lf 140202833862863)) (node (node (lf 5570256915) (lf 3457325) (lf 5570256915) (lf 5570256915)) (node (lf 11879686313) (lf 125359358771296) (lf 11879686313) (lf 11879686313)) (lf 14832771277) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 51132995510293) (lf 139104396091565)) (node (node (lf 10805813401) (lf 14228168788) (lf 10805813401) (lf 10805813401)) (lf 1432213954964602910) (lf 121510733439131) (lf 17181909208))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 1695943) (lf 53332555800657)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 138554572243056) (lf 1466515) (lf 1466515)) (lf 14027448523) (lf 130857387704486)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 14564352151) (lf 8523735143)) (node (node (lf 12013854883) (lf 17046741118) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 68725718605901) (lf 208915598639164))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 118761216065672) (lf 9445746397716005191888)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 15101206735) (lf 7449976931)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 9224218816401005428890) (lf 15101272277) (lf 1080995317645164718)) (node (node (lf 125906229436579) (lf 15033491552) (lf 125906229436579) (lf 125906229436579)) (lf 1153025970829459632) (lf 121510733455517) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 12483436602) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 270353) (lf 3277089) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 15504007331)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (lf 101167016493206) (lf 1728707) (lf 7315693613)) (node (node (lf 14966579351) (lf 1187845) (lf 14966579351) (lf 14966579351)) (lf 12685058221) (lf 52233044189211) (lf 679987))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 16912621692) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 14967070879)) (node (node (lf 14161191059) (lf 3391797) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 129757741859012)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 12544200348022960848916) (lf 1135039063399366828)) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 9224371956933029675162) (lf 140754200232120))) (node (node (node (lf 630813) (lf 3211529) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 12986944728738332016672)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286643) (lf 139654889193596) (lf 33538930286643) (lf 33538930286643)) (lf 13893198023) (lf 7584145509)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 14967005335) (lf 8523735087)) (node (node (lf 8338730055520019054755) (lf 10201653272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308705) (lf 53332555767837) (lf 139105067180221))) (node (node (node (lf 385031) (lf 3277077) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 6107537483) (lf 9445746397715736690848)) (node (node (lf 10268893331) (lf 3490127) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 16174948557) (lf 7315677227)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 1843417) (lf 13577312605488510795824)) (node (node (lf 125906229502117) (lf 15436144742) (lf 125906229502117) (lf 125906229502117)) (lf 1153024871049330848) (lf 139103322218709) (lf 141304358985967))))) (node (node (node (node (node (lf 286727) (lf 140203773386943) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 1433745) (lf 3408153) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 10671546515) (lf 3162451) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 6107603027) (lf 1630363545496207402)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 16711884953) (lf 132507191877809))) (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 15033171985) (lf 3825541157) (lf 3825541157)) (lf 46734412128323) (lf 15101321435)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 62125695672361) (lf 123159932829786) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 6778806309)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 48933972369477) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 11274616837) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 12765570287955625001034) (lf 1859795))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 102264782405656) (lf 3959775267) (lf 3959775267)) (lf 8412670172895966150788) (lf 9371954918371161129118)) (node (node (lf 29138736029715) (lf 3178809) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 1892455)) (node (node (lf 102815008776339) (lf 3309929) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 990910679573217476) (lf 7584211047)) (node (node (lf 6644097059) (lf 16107044869) (lf 6644097059) (lf 6644097059)) (lf 17114325151) (lf 53332555817045) (lf 17114816699))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 14564335815) (lf 123710025212065)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 16040845519) (lf 8121016361)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 122060287819926) (lf 132507192058031)) (node (node (lf 55528894308389) (lf 12482723847) (lf 55528894308389) (lf 55528894308389)) (lf 12685090977) (lf 105180088500219139439820828) (lf 1153060609606910172)))) (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 10200743953) (lf 96218610196643) (lf 96218610196643)) (lf 6644392003) (lf 9298167940976811278492)) (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 119860593524939) (lf 6913024035)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 6107586579) (lf 1941613)) (node (node (lf 10805829783) (lf 3506559) (lf 10805829783) (lf 10805829783)) (lf 12685107357) (lf 14564368537) (lf 1153054011731837104))) (node (node (node (lf 565253) (lf 17249050865) (lf 565253) (lf 565253)) (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 11953940561512599404548) (lf 15101321423)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 11879702697) (lf 136354072559706) (lf 11879702697) (lf 11879702697)) (lf 14832738507) (lf 7315693637)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (lf 1515701) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 10805829785) (lf 12482723845) (lf 10805829785) (lf 10805829785)) (lf 69823216705583) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 11342651529) (lf 3416479) (lf 11342651529) (lf 11342651529)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 13893165251) (lf 53332690051105)) (node (node (lf 46732801122323) (lf 3391803) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 127008828350631)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 990909030104334484) (lf 69826572574823)) (node (node (lf 12013838499) (lf 16912449541) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 51133398294605) (lf 68726792364093))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 139649252048936) (lf 12685025453) (lf 12685025453)) (lf 972891882010476680) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782356) (lf 62128917192781) (lf 8121098281)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 9224227824150620029098) (lf 53332287332377) (lf 140203773452463)) (node (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 17248526497) (lf 123709890977949) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 12080021521) (lf 127005338443943) (lf 127005338443943)) (lf 14161584323) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 3178785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 15369789635)) (node (node (lf 84628054252196339615170568) (lf 3490133) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819161239) (lf 14295916739) (lf 7584194605)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 136904298930329) (lf 1153054011597390000))) (node (node (node (lf 1613957) (lf 17249018081) (lf 1613957) (lf 1613957)) (node (lf 828755251310133384) (lf 16643981329) (lf 828755251310133384) (lf 828755251310133384)) (lf 15369543875) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 126458870415456) (lf 16174686381) (lf 16174686381)) (lf 15906513101) (lf 13134568224772871192612)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (lf 1515689) (lf 12544200349672429731908) (lf 139104127590605)) (node (node (lf 15100813469) (lf 14630469637) (lf 15100813469) (lf 15100813469)) (lf 1564859) (lf 121510733373595) (lf 17181909176))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 15503843527) (lf 12986944728738600517712)) (node (node (lf 46732801187861) (lf 3244351) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 127008761233574)) (node (node (lf 2214830107) (lf 3359091) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 14967054535) (lf 7449927759)) (node (node (lf 15235080355) (lf 1187847) (lf 15235080355) (lf 15235080355)) (lf 12819341489) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 118761216049288) (lf 8302034753247350751392)) (node (node (lf 7822230220957885309060) (lf 3244363) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447603) (lf 16174948559) (lf 7449976907)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 9224227823600260169882) (lf 1777877) (lf 1144046262788145326)) (node (node (lf 99517413531813) (lf 15301640199) (lf 99517413531813) (lf 99517413531813)) (lf 1153025970829459616) (lf 139103053766861) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 14227767313) (lf 15503515811) (lf 15503515811)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 401425) (lf 3359011) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1035953273856082082)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (lf 104465954029718) (lf 1728659) (lf 8389501005)) (node (node (lf 14966841503) (lf 1089553) (lf 14966841503) (lf 14966841503)) (lf 12685058205) (lf 51133398278219) (lf 203416228479026))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 17046683665) (lf 3154485291) (lf 3154485291)) (lf 14295867589) (lf 140202699612367)) (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (lf 8707854109071898132676) (lf 129757741858980)) (node (node (lf 87421711769747) (lf 3408231) (lf 87421711769747) (lf 87421711769747)) (lf 16711622825) (lf 12544200349672429617172) (lf 1080994217999302828)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 1564847) (lf 9224371956933029609626) (lf 17114833147))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 15503777987) (lf 12986944727638820388896)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 31339638579237) (lf 14966972619) (lf 8121016421)) (node (node (lf 4093911069) (lf 3506547) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 14966907031) (lf 69826438291535)) (node (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 12819243169) (lf 68725987057741) (lf 139105067049149))) (node (node (node (lf 647199) (lf 3162391) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 6107553867) (lf 9445746396616225063072)) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (lf 6936804533563976614036) (lf 132506252353741) (lf 7449894987)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 16711950553) (lf 141303419363565)) (node (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1597507) (lf 123709890928797) (lf 141304358985919))))))
set_option maxRecDepth 524288 in
private def p2476229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a63b38794977f02940548bbf1451318662e87370e723182633c9c51382319634a86c098c7317439a873318c32c540398c5f874a1faa62ec7e70fd20e8c58a4c5b8f7e1f0456d8c598c322aba62bc51b0b8616e42b480bf0bf2053a233c56308ce15a262ac18f03360fe258ac5f91629252627084d50f29168e3ec897710b225244ab87050b461e7a629c3c30f7e2032628c5950cf9313e1d08302989b115c3694c4b8f4e15325d2c57b17493126317867497c705cc25e8be2988f0ae41fa4c45886e1b02621c79705221e32620c211063930fe3d5831a987b0b241824c338c5e304622a8566979b1d943694b8b809e04aa5bbc4430aa1266e38c89be932b09cc039499390b226143fd493b87860c6a488c7d1117b2de44bb488b962e1fd243fc5990f7121e604183b310ea254446c485583f61afa0c4c7130fa5000607c893b183e272c0008329171600bc016802b117a24445b282f1135e1e745e1853b066e26cc61989a680b3116c21d8bcc8003307c4e580f913562e7c4ce899507820efc04b82c9065e0c74000832b134e08644e18c1107b22dda000cc1f139603e44d58b9f0786274c1d6893b00b2266c01580290002264c3d9896512ce25bc42c884f10aa2614488888b0ff2046c0c4887901f606ac43f8973112d30ce3738c3297d7131c5f54c3b86862f1261cc7c5101930de22c847497270d0c5c94c3588b215a2619cb5f138530c615783f2977700bc0158bba985f0b2c1c58300985b0d0c15c83f290f300bc01586150c9e186429f89b71366146c2bb8562909b020c426887898570dfc1b04c2990b22614613c7490fe92f9628d8be4984b160c19187ba98471e7429d4851917e0d8442888d0983f160c60e493b983e24ec4e54c218e5e01ca49dcc2101f215cc4dd8571136615ac49d4be787421faa49dc99d132a144c2b18b5109c618cc04b84591386009c5f389c70a020acc36f8797137e1cbc398893b036e01ca610c0f90ae626ec2b889b310722f9c4e34c1f8ad6307619d87ba98371d7c3fa4c19867e1eea60bc72d182b110c35e4c138e661e5a608c99d004e1b8c36f8b77138e26fc1ce839f07ae13dc0398c0f8e5e1e5a606c1b718171ccc5f14c0987862e7a57dcafb117d301e57d8912980b1c6435b4bc3876e2f0a601c8710eba020a600c2190da92f5616883cd17a92ffe3b6880897fb1a545fdc4590da52dde36f8b7697f31fd45fbcb7912552fd6016802b0052046c17a8bf397d2221a5f8c299012d2fbe428892e962f2c5c4c24bed8c3a19745f5c4c90fe92fa64bd88bc97cf2d4422c86e313852f963138562926f25ec49b4be38e6a01ca5f0c96f17bf24cc4454bdd8eaa1b225edc43f0a8d2f664288968911b25cc4464bd788b215925eac7c706e12f4e3ad87f697a3020c09e8871111f25d44474bcf85a20e441b84bc7978e22ea5e6c48508452f2e1f4837097931d543fa4bc790b226143fc4bc585720fea5e1c2d106352f0619a85930f712efe2c9867c915b1114039485390a622b25dec73900e52eee2ed853e977322ec5dbc859130a1fd25dac1cd04a12ece30a87f4976318143f34baf92ce2eb64bd8978975715fc5d4c8370f692e9e2bc87b8974b144c2b24ba38f8216f25d0c6190ff12e7e164832f06352e76280867c9737144c2ba86310ac52e662be8562972f18f42b44b9583f60c025c9c2b907f923162298b0890af215c4624b91857208e25c7cb8b12212e3645e8b8b909e2e264b387b2970f0e8c039493b933a2654013857d0a0220e43ca867d0cfe1e5c31786330e5e1cc404b8073053a05e41fc491790aa245a48ac53b1276255448a4b8585e22e0e48b893311852e064bd891096ff160c3dd4b7d963623025bdc96516f3261c4c24b77937e265401381fb06021ea416782cd0d8210dc0124b758c7615a25b9c5cb0fa92dc64c2885912ca1eca5b7c995004e2db616a82d300492dae19d87b696d30d7c466c85911992d9e40c87e696cb0afc5b1c02d00560bc25b0c33b0f712d7e22c8b5096bb110c23b4b5b8b1a1ed25acc96b13150d1e1a38b57906a1eda5aac4590dad23be4b188ee96a71d543fb4b4d865e2d325a8c5130aee15925a7c7630f292ca659488bc969b0e841fe4b4b8f7e20645a4c3a10fd12d1e15f837f05d924f64c3893c965b12bc5964b458a2615e42b14b438806125c241842f168323cc4b988e2967f1b0435f84bb0e6201ca599c4e516652cf63b784e5012d2cee34287110e0d2ce634287190e092cde4bb8b35930e2522599c29d012d2cc634e8024965f12c41358072965b12c43f34b2b8d321eb2594c97b12cd2c9e52680d514ed250e4aa894296032c040084b25818a14e2591c2ed1643077c3614b1f87a219144084b1d829a16f258dc85312752c662b58560962f21644874b158bee01ca589c5850ac92c46438884380be210c432483d907a0042587c01100be20f44b98862961b21bc4b988fe96170b2c1c5837096131ea45784b0788b21582582c44f1607122c2114b01810621044ba887095ff21c40414afd8fa22bee428897c95f3147428f802495ef084c36b4af5820a1592579c45915e3086436b4aef81da1532576ca7b0dc629f2575ca9d0dc62a7a574c4430a8d2b9e5708ae5958a2b3436e8ad295c32b845608ae38dc62b0a570c6df0dd22b2a56fc033017205a40a7808500e5) (ReplayFast.packedGroup 6 0x1eb269fcd3f1a81350e19b83fc9a831b8c5184b6d934227645b64d3f97de34fc3e0851b0cc2029c05284590ad2042c5988d410fc61eb4189830b07e535063308bef0a3634fc22c856902162cc43e0877b010e02243d6831506261b6c40687769a7f34c403080650afa184a69ec6951a770b243d64d359342276465887ac9a470d341f94bef8cc202a4052806100ca348c5f7860b0c2220c433e4bef9a4619846998bee9a5b2dec3fa4bef9a6a28e45188d2d17dd34d669a8d2316c134e604380890ef2341a42cc0a7014a0eb442c4b598f3e1fd45ac895a9a6b20ac69a4d37906e28e269ac6610152348c052806100ca183c33e8d2d1a6e34d451c4d37945a20cc51a86dd19f934d60548d231a5a28b4694c0a30dbe34a2696cd231a5a01840328d2b0c2134ce2898b069a5f1d243fb4d2d9a5e20c46964d318152028c3718d289a5b348c03080651a5934be69186610152029403080650cfa34b6695860a92a725544a94d2b88863452694cc371461349e28985609a4715f46914d258d2a07ec360487390e6020a691c06100ca15dc3054cdf8152029c66f4d2197ee196268fc92f0cbd333e1958ccf1429314e40c8c52926324cc4984d1d85a21eb268bcb370e0d344e22984229a1300840a68cc6930b15ac3da48d9903e029c05283c310b30cec1fd484f8b1e04b2424c37f0fa9204e4bc87d08fcb1eec41a834f146a28543728cfc8ccb02a405186ed08ee110c51646618fca29044098a3d0cc2144c30a85c50152029c0528089010e02146898a351a120c8c68e86651a2e28a432385b110921f543e883790e1e0fcc3c883b7143a0dfc50c82c906061eb40738b310ef121264eb80a9014e029404c89d900ca018c03089a112ee25e442c884f130a24b43fa87f90cae19643a28289075a2fac0c0879107e6020c43a884911b20ecc1a983ab05922e7c3d683190216075c01286970e85347605380a507f60ff41d683790ff2342e45e87d49a1334246898a350fca204c51e8d0b1472290430a85c50152029c3d98d170f2e1e5438787451a371f4468cc8bd0fe9345e2b58d0b147219945148cf50ae62842684cd13146a1f944098a3d148218542e280a9014e0294044808512ca259c42c884f130a25e43fa87f90faa1f443a283ad06f21c3c3c986650c8e0fcc2d985b1065e28641bf8d089a2b02a405184769a271f944098a3d148218542e28d11984e343e4c2885912ee343638987d09a17198460ec57918392b8605280a3020a0d0409548138cc2022404285f30bfa191a3f2c6310fca198403080650c76183c4098a390152028c2bb847708ea110c22c8ae0902715e44098b609a030b441b74ce981ce0c1a668c10517491f96032863b00c218c430788150f7e326c31d806100ca18c430788150152029c052880707f21f943cb466180ca018433086310c76182a330cce9144218543308a291a02334451a4d09943a0b441b84cd1948233443fa87451a0f02a405387950fc21e42668c98510b225946688a39104e2daa668c0a7014615b43d983231a0e33445164d078152029c3968d05905e1e5a680c089010e1dec6808a391a0a1ddc3718bfd146134166808a391a071ba45164d018b0633ec51887bb19ff0cfc3728a1499fb28c467dc0a9014633be22c858308e933b606a82f08cc319843328ced0f6a28e24a0c96b128133b63138a251442141c3308cef143217146768cf5142233e62b880d519ef2e3c29c4cf5814a028c679c105067204aa676c0a501460c8c1948cec99e31bfc3fa4cef8cca2d346744ced942233ae082812a969b029c0528b4c99d3019403086130c4e1842673c2c906e1339603189a1039e07fa671c2c91431255e42c89570f3d338600f80210d3d2cc64ec89a10d362cc266fc7950f2e1d8c3968cdd94622fbe36f8a2c92d32fbc4b44cdb875a1fe266cc3790fa9335e1a087b899ab1d143c84c83814e028c19f8c8299a7309c51a4cd18dda1b7c50a8c831461333e05380a30646320a666c21f0db5332e10f86d6999315dc5104cc7891a170a662c7bf102a1fa2661c69f0f59245648a86b69983301c3ec4cbf8f8e202a652c0a70146329265ec32f07f932ee19187b299730de46564cb7945232d62ed87d0996714242858b0e99630b341678024995f01844d0830106120b3c0794cad8e321f4a655c7c306dd21064ba8840995302a4051845908e1329e0d3811496232c440414b4f8152029c03280630ec62d3c3a18790994b0cfc11d4ca38e1a1c1c24d848286970d2c11d4ca18e1e1e5a64fc0d105dd2d3e05480a7102a2d3a64ec6150b79218e431805e99370f0c4054c85942a32145184c99876e0fca64bc7d5175e1eca57ecafd12d1325606a8538907f0ca43d9483d907e20f2649c7190fa132463748a34991f0f0c1fd4c8d81aa0bba645c243048e16a42d381350272120423e8b0e99131e8c589c105162523ce4b988f2990f14542de4bb1905e321c5c387331761321e3f587e90c0e302a607c4ff181d321619b8c83843208e25c3c3a5170d320625b84b30d7931fe10e86d698fb1d9c10e86d498f70cdc18c4c798ef611645734c7398e631de30087370fcd31ce5de8c7298eb06dc301867898e71f9c3f48603170d31c6372845915992f362308bcc98df12f403986030e8531b628e845f0da615a43b38765021a025a635c4b9088d)) (q (ReplayFast.packedGroup 6 0x25a012ca01004925664f6802492ab2824012495193ea00924a2ca05004924ce506802492532794012492193ba009248ec9fd0049246e4fc8024921b2784012490b93d20092484c9f1004923764ec8024811b0234012408b81160092023c04700490116022802480830104012408f811e0092021c0430049017e46e805e80232374008486191ba2182041c929010521a64a8886890972544425484792a2211a44ac963112921164b18844920f258c4a248a792c6229a441c963110521ee4b1887a90bf258c42f48f592ea23d2458c975116122864b988a0915f25cc45748b592d622d247ec97b12b123ee4bd891c919f25ec467486d930e21b246fc9871235098e46f826290eb237c43a416591be0592469c8df11a5134e49984d291c324cc49044a992aa12a2208c955082121de4aa8876839325540e4479f92c21e7a45bc95f0f3d22d64ad879e914725743cf451192161442450c9070a21227e4868510912b242428844d391fa134a254c8fb09511046470841084c722dc1314877916a098a0e4c8a1039121d645181c890db227c0e44165912a0592041c877010521a643a808280bf21b402f486790ce017a425c86900bd00464258010908f211c0084845908a0042636c01d18d9315e3e08c569b471efc3d64be3814a2f8a684c5231a11318e4178c6297bb1a2c5ee4d798f861faa6b2c2d31af131fe19c8d6498fb1a7463e4c758d3a31fa638c6ef18e12f3e4188c74967b1f0c5e742ab808e2cf204fc09f055506a604e81a8835702740d540db8056036a154c09f055107ae01681ea81f700ec07d420d807a0832225c03f0895113601f844c885f00bc2174b43805e2d0a216c02f085910c60178430809700a402544f1814213c2026c0290099036601580d89ac7099c6d14ae18b0e2b82635c03718d52c7e3e38b1e8a0702a428140f1806603c2079c03301e503d601980f48577029c15d4051808201420ddc0a503752cce0238b3281ef00cc07b4223808a088a223c037088d080e01a8202840300d410041ff806a07fa4a4c0a5129135262568d489ac3358c6b04dd985a235ea6ebc4610db5375627384d90f29374e3c784db0f2d37463e18da490270edc4094dcf809e11d26e6c4e50eed253e4aa894e9b9708b42384dc98afa15826dbc04f0259252e63286bf08821d0245fc96b117d21c64bd894a82cf059c1fb48659b761d6c041887112ea21946db87210e3e017a6e3c4370845371622086c492f31ecc4bc89669b8706641b84dc1818e04525f1c7e917c61faa437c86f010536fe13582509b7b18c44064dbb8bc236e61c387d49b6f1f4c3e88387070a177c02f4db58c3e1fe26d9c0d1070e0bba6d8c16305dd21ae02f892910d536be0bb86769b5b172c54b4dab836e0fe2420c841002136a654e87551549239e4b188e69b4f031417748e592ea23926d2c3910fd1368e0e682029b43068c1f94d9f84ce09426cec1d503a60dba6cdc5cb0fa1366602784769b2f1c4c6138d95917a1f4a4bcc97b12f21f4a6c9c29306ed36466138a9e9b1f1e8c2b04d8d8f46158a6c5c4b10e81362630c8bc8961b13c458680829b0f15cc08c4d85886e1af26c1c4510ac12be631d8810929306340b381ba90270cdc4098b7f1541204e19b82d10632084410a8bc3102615ac4f68a21136a2be4082810d0216292404b80250ae6116c54c862f0ac1204e4f68a21066e0b4418c82151786043404b89b50422042c012845b020a292457c8219153a2bac36f82b909ee2a6c6bf8697086e29cc211846d107e13844a4848b0afa259c3c8882f152e2a644bd870f1546172c4094d81907214043ca4d7f866e0b441c58b949afb01cc610c4410d791cf63988c208e771cec038873c91d725cc4754d7b84320c626bcc21f064135de037806d0e7d35d628a85f30fd6321c6b9c5b904ee05ac59680729ae3115c36b415f92fa24bc2f087d502be1962665c69d199535be14b82509adb181c30280729ad7180430180729ad30fa41ec83189acf0c14180817501e535961e081010635358e3e287c91529358655987c7150d357e01b86c09abb206c5b5495992b21e7a6adc1ef0d7d2fc60228bf09ab31dac1e7880a9aaf0ac43b587949aab00cc01b854c9aa70f544064bf397e60bba6a8c5131a9f15e42a54d4d940a025a6a5c19b0ad121be4b9886e9a9310542464d41806600dc2a74b4f8ec62d3a69fc2bf05d934e638787d09a570b441904cb1934227646584b618b1a34aa49cc7d1180e14da489c96b12251f964b5893886230c4451c8583062228e45b08311147220ac3f2488992d622225dfc81f0f711f961888a390cc21f943248837177d1f961888a3900c20194309857906761f943dc43118cc2018403283111a72184c6a28a311a6715dc6994d398cc202a40528d471a7e341e41c8a3496db039c181431197de1f0469f8a350a36198418885691a92117c5b687ad0d96341a188c3111a7e28d40858d4b1a722fbc3e0851b1662117c6a04d4b82162fbc3e0851b1a922cc436b83150f5935261888d3f1a7228d2188cd3f146a0c4466fc81519bd0c461888d3f146a198405480a51042351e2be867c8623018403283110c252d3e4118808862334fc51a8d4514622d3c34a83109a8b1b7c51685771a550c465f787c50a361eb4330876310220c4436a4d3f9a6215dc69f4d4196da) (q (ReplayFast.packedGroup 6 0x1bb455487450eaa3a3e5fe8aaa9bfb1fd447d82bf0a0e37f2720c4c3064e2a8c741896516f21fd47208e878dda2a6a720c745184e1d547208a9c9d071ecc37686e70dde15cc54d8a9d153e292434a84590e5a1b5c35e86bf086e072c4ac851f05aa32243d6499193223a0c30c8e869d1b0ebc3ae87f69d1707840f28cb29d131a945254e839d063a1e5b58aae9d0b2e0c29f4e838ff20eb45b58aa1139a335c52a810506720c6c18f87ab05a60b5402285851d0315942b1845f08b6191c048822299af171c28382bf064a035464a890f1232237c42b85a906ae0bba5c2c32501aa2e1464a4991931223ec4c582bf16d62a844e58a03146e2abc28385c70c3222d42d485a7026a0a8e09c8263826e103c4c488fb1322322c349847d08fe1bec420883d10c62bfc1bd81e50546098a65dc5090a1620f2352c58719ad130e15f8a6d14be298428385c70c322dac5358e7f0fea1d142618a6516b22ff453344c38c321fe41d783b1075a15b428389df134e284c2618cbb0d4939fe2b6898b131e244c5ec89310a721ecc41f8659018a0c8c52181a30b0a39d60828126992b15bc64a4e6d8a1e21126a2cd451cda299450a8b5b14d61b7c53385771a662d7c730819d0d361a743238e75121939f65ad8a6a9cef04145af4e6d9a8a39b456386ed16b62b62736ce7716b62b1450686e10a2615dc6aa8a3915a639b45664e7b945e27ec5884e798dda2aa273bc5770dda1b9c3328ac11a662d7c730819d0d361a74323891b1ceb37d407f80509cdb2ec43d08e609a8b2d6c6a286151cda298c739cabb1a6638d2738c5130af639be08285629cdb351430a8b5b1cda18645308aaf1a661b9c5554e6d9a8a18545ad8adb14de34cc735c6e715a139a63488e678a1a23f272fc1a90cbd08261048207160135166a289d5148238cc56e4e598af6151a71ac6e7156d35165ad8d4514da2b6471a8e518dce2b3a71ac6950dde2b546998b5f179a397a6a2cd451c6a29fa08ec44316be11642a6811d08e538d671a8a5a9a8b39446a28a39139a38ce28984430aee151c6b687390d7a1b143d082730fd135163738d450dc626a47198a689ca3144c72c8e631ca1399634a87f51cbb1d145fd4e518ad6355415f8acd14ce28c47288327131622fc22185470a9a35b4062873905e2077c3624e599cb2262c5ec8e5d1cc71a54730cd3316be2fec2738e5f833a191a72ecacd14ce396e19387b29cb31fd43a28bfd1ca1395e36086bd1cab09d40ff4e538e5a1e32728c7f50e8a27145188e450e5a1e343c78bb1056e1e846b68c81170e1fba614c96518522ab2727c3391c9b041418d4e4b86f607941764e498a1e143409b8b009c8f0de43f74e458fea309c721c7551595390634a8a9f0e5a1e3c36a86bf056e087c0ff4e3f984e2ae271ec5c70a712d66345875516b138ee4c487f49c731d143c64e359c6a38de3778a7c9c6b26b450c8e338e5a2ec4718c7a1182938be07585509c5b145c21e84229c571a5460a4e298762389e1d78b109c4b1ea418d4e2382722c3a710cc2714d116462c88cd69c3f21ec4334e1d8142027432e4a25944a007400c801b1211386e3458ac09c3310bc00888e89c2f0afc47e4e1591be2cd464587069c270b4c1114e11965a108c25d84b90fcd383e0d48e0d90962272705c2bf17022fa447e82f11a7e1a1c34480d7019e0dec41e88630bb210ac29b4e098d1623f2703c8970351055e28385c70cae19645f58869113a06a40ab815d0b52381629c8e039226247a700c8bb1bff1a144ab46a58b8e26a450a87f50e8a1ba45348dff125e244c45a86a50a6d37fe32b865909d6068c3c683f7074a302a261c5c712ce25bc5c088fb11fa24c429c85a90b4e1a1c3448657015a130c5804dfd8b8e23f437f85a697db19645f685d91621316e62d8aba9bf7153420985649bf32aec2e58aae9bef190c322801c9beb136427184749be7377c20e85649be3272c55d8a03146e2b4c52a86590cae069c0d284ed89de13b4588446b88d61e426f7c0ef073e0c0a6f6cabf0b962aca6f5cac90dda29ba6f4c1930375379e14b829b03b9379610e86da980b2b143428c049bc732b45624de189c6137c2114ddf808e010c2b24ddd8e322b226edc7470e09358e0cc814e9abf1c4c38c8ac29a1300d46af4c73806a00cc1824c6d859a1eb2631c43508dd2cf634d86d2941b1bac3778ac494130b343d681d1060128161818309059a0802500c9cd147201ca4feca6b152229fc4f08ac493f32ad42b98a4e93cb2ad42e58aa892e725cc4f287d093eb00dc21e89d893e315340bb854693db0b3c28c87ac93d3042c18d49e58fa60dfc53b85cb14e927861bf8723130e277657d87d293b3010c022831e9343011c02286da933325140e9831892eb07344ba498783ce2d1a4bdc305060609cc100497392e61f424bac26703fd25ce54485cb150d25ae34d8c6c92c720c463949618f9234224afc7c118c500964e4802492b326d44ac495593a225524a8c9bd12a125164e68944926727544994929935a24a2490c9a5124124764e2891c9237270448d490d93522432485c9b1121524264dc890892bb0edc59e40979342025a46ec9a111b90106018804092b700d46b1405180620142025c09b0095013604d804c809700e4025404d8072013204bc999012d007600e80968037006c04b40198032) (ReplayFast.packedGroup 6 0x166c3708acd08b23b5c2b085690a72161407c87990a12142c52a8ca71d8e0a0c14381c9108d3b6628d82bf05e23b5e06a8ed59d6a2952601ca371406272c3e082bf0b8a17742ec85bd025e300c45d88cd06c20d9c1bd8ea585062c42601ca371406272c7258c029cbf3a6c51b8a03147227344e582bf131626243f288bf1cbe3a941784ed38b3600b40f381e103ca3a6c2b687b312ce2fa442c8ecd1d9e3b467628ecb07620ebc3ad8ec38ada1ecc4b38b811d853b3e3e0899713ae31844fb4ecb8ada1ecc4b28b790ff2187430f87f712ce2fa442c88cf1702078401682bf1d9607940168c039d22300a766c7c1133e02646308a2a9d973b0442385090a6e101e20388fc908f211c422889310e604f47654e9b8f82273451c8c611589382e3e082bf142628544d389a913be29ac630856d14ca1ecc4b3893717d23a6c1788e0b1d4b1e6429786b70e1e317274dca150f8226a46308a6513be269c5098e9b03c63a947624ecb85060d9a764c7b312ce2e0467b853f197610ac4314ec790de2bfc4318e91085614fa762c56d0f66259c5f4885912ca2de45c087f50fee187c30e83af1d8721bc4398aff10c63a4475f88451d83142c0678cf69d7f142421385369d7b15ac2b68ebb8a363ae67378a549d6f146c75ac1051d6716142b14eb1912e22644378e911d5f2fac32b4ead8ada1eca62ec7c118b93aae5708a109d53142434888b49d4f137420d848c9d4b26a450a895f0e9229a274dc9a9142a1f040f48c6114c9216615f837d01ae0bba24ec263093a216474d8adc9d47064c1fc4ea1803a00640224e9b95b229b45518e9b0c2a2cb274fc2ef02b20d8274ec49b0d22222a24dc70709361c3274dcaa314da2b6428a8327023a25945bc87f50e8a2f1c56386e7159e3a3634a84430daa1b0435e81cb1ca935d6221854e9ae71cf4669c6950d7d2f1e3768ad8823b1ecc37686e70ad615cc5638acf023a295a596c6e715bf34cc56748598f8221644ea8a4114de2b6c3768c61159121665e387c10a2a17cc6a0885915be0c9c51c8c6112be28345694adf90b21f042f987eb0fce09dc28a8d4106a62cb466986151aea321c2dc806501122b7c6a4854e99a721643e085f30fce14546a08d730dda3a34630872d19a53a3628a85f31a8228b44af8c27158535ce28a85f31a8228e44af8d4f984e2b4a596c7c10be61fac1bc85151a820afc4c588bf0b9e34fc51c8c6103ce2b1242cc7c10be61fac3f385151a820d4c50a8c9d074a2e1c59684bb0b8221642a745cf917e2f6417787b3018a15ac2a5449d84c612745ad8aa2893b0d4c24e8a410b9e2a9224ec49d178f2f1c52f4bd185062f426a2c323064a1ee42c38a48993b1f043f587e71ae616f25e3c9b514421f045e38c6115352f1e4da8a2112be1bac54f449d8f820afc1a985150be61fac3f382770b9e01946a8849d15be32722e7c7c10be61fac3f382770a2a35046ba85cf02ea01cc59685c110b302e46b145cf8a2a17cc6a7449d84ee0de46a085791aa2151c3dc80c502ea12ec191807305de21645e342639a8a098c5418a7314b629dc5408b6b14fe15b43768a79093a1ecc37386ef065629ec53e8a450d2a11643968c8919961afc3f4827303fd12765398a7714ea171c283861912ce259447d8b790b52169c3fc87f506ba1bfc47e42639a8a0afc24e8a99157e2af45318aa70a0e2dac55d832704c622ec42b8b7912ae25c434087b30dce15ac2b88ab7149a2fec74d87451765098e54c8a63154e1bb455a83270a0e2afc2e782630c2a3a3467b856b0ae23a6c5264e8d954e188c31086151532298c1938507019e03545268e8d0ad63a6e53186e7156e116408285669d1b289c4dd89f3057e1ecc4b38965170223f45bc8537080e222e34988411d19098e54c8aa714c61bb455a85cf064e141c55f82bf04c60bc40ef8b59156e1a546328bfb084a1d14445853c84c72a645538a630dda2ad42e78e53064e289c4dd89f3157e031406b80d5149a389c2b582630ff20eb419c8105063e0c6c09487ab05a60b54740804084c72a6406780d7154e141c51389bb13e60afc4c58989116a23ec2d482630b4d389e28387b312ce25945c088fb16f214dc2d485a70ff21fd409b8497099e389a2e7ca631ca6289c4dd89f3157e0afc2e785d310863a744b28e9b16f218843118e8d9d1a2bfa74ec5c5064e1ecc377853115720bbc3968e469d37289c4f98abf12ca2de43fc8e998fea0ec41d78e978eb62bfa74ac0d51d271a945264e4186460c943dc85871499130e55b874f1571127615f8d450986274c5058a3f14de2a9455985070b8e2dac56d83270ada1ecc4b3896f17022fa447d88fd1262325429c85371ca6035c06784071c82186c3498847107a227424e88629cbf079c7054e41880e169c24b88631bfb1a4c41e49918d4a2962261cd45098626441938dfd0c32187c30e8a97136e27bc5118ab10dda15b455487b312ce25b44b2896f17022fa4438885316f224c47468aff10e621bc44b88b91c82394c7488c950a6e14e406b8843093b127472f4e918bba17644214e53864e392e15f8e4a9c83217c54b856d144627bc4db8327057e1e64284850b108a07841788d3f01ae0354296837b0352210c32f84eb092a13bc0258aad013e08a472981c50e8a1c326fec4c3064e39042b687b312ce25945bc87f51bfa)))) (q (q (ReplayFast.packedGroup 6 0x262a0c3c2bf06fe061c1b088d11d2b22fc74a82ee9dc33b74531859b1dce390451389bb057e0dfc3ae8ee10fed3b9e76e8a63144e26ec4f9859b1c820afc1bf8ee517a63b864c58989117e2eb446788591c9621241b085e31dc222344314ee5857e0dfc434886f11263b9442487d30bc617944318b699c96096c5b488ba9dcb0afc4be8977117e233477083609dbb298c15f837f15760c9c768896712ca2eb44678b790fa63b5e1af86f90fed3b4655d8ed714c5071e15f837f0bb621244bb88cd16f20d841af87f70ff20a0c75889850bb621244bb8b790ff2187430f87f706fe0afc466835f05060d844c0893112fa22fc489859b17763b640e38a1313be21a457f8893027a035c179853903820a820e3c9131db21fe430e861f0c2a1fdc14188bf0b360afc7688325038e283c4ed8edc9dc7035c1794edd90d22bfc4498edc9da3244c76c87f90c3e18543fb8283117e0afc69f88591c960bbc0f080d5038e3b42758c61d0c3e18542ed884912fa2f6476f8a6b1d623ab276fc59b1dbe3aee2b5856d0ade3aea770c2bf10b20bbc067813c9dbf176c424897d117e244c15f837f17763abc1938a03146e2bfc4478ed91dbb04f406b82f30a723b6e0f082a09db3142c06785389d5f176c424897d12262eec4c0893112ee2de45ec88bf057e0dfc7568d3f10b2392c1778a03146e07840678eae908f012c5b588469da3283c4ed8eae908f0ebc1d883ad0f9a0d4c4238a631426277c53585db0ada21244be897713022f645bc89310f6620fc1918ed11485211e42389f31376289c55d83271da63b5e3d985710dce146c5268ec7156d3b4e19382bf06fe259c4b28bad17d221243e98e531a7e216417784a703c2033c2968867108a1a444ab4847875e0ec41d687cd06a6176c424897713022de44988ecd06460c9c1928a03146e29544238ed19bfe132632c87f50cae068c26483f707f621bc1378897075605540d44ecd8bb621244c0893112ee2de44be8bd9117e244c1d783b1075a0afc1bf8d3f10b2392c5b182ef03c2033c06a8ead140628dc52a8eaf1d7f0ce44234eaf84c6128e30e8eae84c721bc2518afe8097098c0258a8114b63afc7668a789d9f13b432b4ecd943226b4375895f14f93afe3e08a19135a318243fc6ed14b5214e3ad87f48d0f15b44378aff1d221a1c1508cf68d0f034c06484a390c63afc42041c98d121a1c420404b84c6012c55e81c914c5127634a8755156d08a6251853a83931f0451489bd18c22ad44af86eb1571012e131849d039229b456e804b0452295a2c3ce91192a0a86284850b108108a61148b6b15b102ce05980fa84530354192856f139e28ec50382bf0b3620fc4b38be910b2392c17881e11da1012e536804b064e2b64191887e838f146c2c38e6e8097166c536804b0d4a2b62025c56d0f66259c5f4810f139e28ec5038ec51a7e273c51d856d0f66259c5f48e4b140e043c762809f075e0ec44b28b7912de24c442c827d0c3a21bc42d8ec306720eb44b68853057e0de476688fd07ea071c150804b04513b162b687b312ce2fa4725885912de24c44b28b7903c23b2c76283b1075e1fcc13e4ecd8f3215b43d9896717d2392c42c896f126225945bc810f139e28ec50382bf013e0eb41d883af06aa09f430e8339020a3b0c18f820510d9072624e826303923b345374e0183ce38041784ecd948227543e08c6112be2b243758ad69c170b4c16a893283931f045b581c9142a26a47058a6a9d8f04145eb4eb186523a766ff8a429c173184532895f0dd229a20e4c1c916d60c9c1928e0b14a9397e28d8c03043e15a431c8ea09c173a6c28d810517ae1b845664bd78b0a2f5a6ffc6151d6d329e3aa8acc9807087c2308ea097db1d245694847939a15ac28d8c0283932dac15f859b1c163b4c0e4856d0f66259c4b2896f17d221c45bc893116c621647258d3f05e2033c06a86ed1d9a3b3c04f83b1075e0d5413e861d0fe621bc74e886284fb15b475881a917d9027e15f856d0f66259c5f482f101aa033c725885916c625bc498896516f225b442988cf0fee1fe430f861d04fa3b0c4378aff10b6225c45c8863111e3a440d4813d0cbe0d9c27781c50096027c114427d84fa0a0c143822906ce04f4448885f009507264e681c9075a0ec41d788470ad615bc28d8a550672300e082831b0aca280616982d508a22762423ced31cbe28043fa875b1da6280451c87c1139a318474d8a371406166c43788471176230c48b8931119a28dc5018aff111e21bc44b887313960afc6018ca700b60dec6ff85090a1604f4422824106c9329e43788ff15fe3a44763865700ba317650684f09807035c06a81a90cb214b46ff4a019d3628dc5018a39139a272c3e082bf0c2a1874437851b108e22ec46188cd122e2f7c75b8a55140209541bd8b150b7a04bc121836494030354439888315fe3a447638b85034e142c07d8114908f28dc51c89cd13960afc42c8e4b1a7e0bc4431837901aa124c52a833907ee0fd40da8a0104e231720e4ce9b1da60afc0e4856b0ade146c52a88470ff2185473748478ad6262c4c488bf05e214a447e8683159a116457a41c99da6397c3fc87f70c2a187430f851b147227343e082bf18063b6445d88cd039209541bd8b1506c204bc2de41c99d363b6446088c3122e2f7c45d88cd0a3628dc50189cb057e) (ReplayFast.packedGroup 6 0x16424864f0c9618542e282bf06fe2fd4002809b1ce235445a28a0f018a03e45f98118800b2124327864b0c3e18541bf87d316d2177c38082bf1dba212c002803b0072224c738813d13b60d8408c888911a11c0615f837f1d3d19562b9883e8013166c15f837f0caa25f44bb8889117e23345bc8b6305de0d841af87f70ff202b430f813d112221ec44180db01f61c0445a889500123bb404e809b1b0e28da32ac59b057e0dfc42487d30b8a177c5b48ef11a8a1fe44c58989131e22fc467893116c60bbc4c383611086212c06280ad1dce240443e807f02fe036c3898ef70ae6195277bc4f10cb93516424837f0c2a192c3278d4517eb2fd473889a29a8b21243258d451dba1ecc5014ef596d6370274fcdbb12fa25dc45f88cd1d3d3bce6dd8afb1b653bb630e861f057e0dfc76e897d12ee22fc4668b7905de0d841af87f7018e2f4276ec61d0c3e0afc1bf88490fa6177c5b4884315fe1d743fb898b131222fc4678ee706c12da615f8b689c3f387c06d4dc1943e26cc2cd8aa1064e35143d985730dce292428d8ec71539351615f837f12ce25945d68be9119e2de44248dbb06c21fe42ef861f1dcd089e0c3804b044e297c73e89a914be0eb42cd8a0106460ca42a48a4298bb1714586c57b082528064ef89a714260ebc1d883ad06fe251c2b987b312ce25944b78bad119e2de45ef88491b761f4c2ef80b31db9251e4d48a43067215260828ba514020c6a113c1870096089c5ad8d45128d089e0258187128e0c9419383af07620afc1bf8aa1140628dc52a89f5161a37044be897713021f9445f88cd16f224c43fa85490b8a089c02e8853109a241460286a103ce0bcc0ae8c5d0cb530165508ac50caa110c06282f303be1d546328acc8a9315ac28a8ae9158a079c17980c50a9210946024227864e2a841928a5513ea1fd445f8a3714060ebc1d882bf10a612a417981e7064e1954062822705e53a5e15b87969b8315ac550851506fe21242e28eec961b012c1a98187128e0c9c550832514aa27d451b8a0306460ebc1d883ad057e0dfc3e68b0d117e3a5c4bb898116f224c426485c50b1e0c9c55085151b82079c17980c50a953a5e1d688490b8a0c941938a551542163c1938aa10a2a0c9452a89cd0646104a6e0c327154214545748ac48827041418d8ba5063e0b4c16a854708260112586ca5513ea28dc50189cb075e0ec44be898b1db927d630a8e70928f307c226447b8eb621ba000c02b0052000408b40b3875e0ec415f861d0c9e21a457f8bf511262214421825b06ca04f40598dc0889b11344be8bd908f628dc50f87b30ae614543738a0f1d8e28ba23dc37f057e11344be88bf05de031469f81e1130e2d8c4c0893112ee2de44bf894f17b20ebc1d8847b0caa15cc21886e70dde01742f080cb02ba1bc44f589db13f6145476346f18de2196c5f58b0c8de315cc2b586150c3a21cc4228691116a14143788e711a662942381c4430d891bc67378a488cab15ac5508ac50a2a1946221854c89a7041409444318ae61b9c21889eb13b639dc4fd443186fe25f445f8987057e0bbc7258b63130224c44bb8b79119a25fc1d783b10862177c32588431d2e1fd2218c573075e0ec4218884311322bfc0d4861d17d6196a218c573075e0ec415f837f08621fd43ad84a990d221f406d80b1015a22d43808364886315cc1d783b1057e0dfc30e865110d2213443e88e901b61c7c00680b1015a10c445a83650e0612a223dc37f057e0bbc3d9847b0bc236cc0ae8a551bfe196223dc7b315420dfc69f81e1130e0afc1778e4b16c611ec2e28ef288f7280c1d783b10946020c4398aff128e210c38f847b0fea309c3aa86f088f7280c30a87f31ce2295406388450d2211ec382444d875e0ec415f837f109236ec3e985c50bbe3bc44fa88bf17b22d8c72582ef1086212c06288ed10fa3bcc2b5864b0caa134c2b980db001a02c445a8005089a2bfa269caa10a2a152a226c6e7089a219437d87f509a6263a779c2bf06fe0bbc06289870f662a8456285151ae93bc615f837f146e287c376851514563bbe5c687b312ce2fa4775c2ef018a35d24fac2bf13ea3bac0158029139600045b1857311862f7c08b4eeb93ea262c46888490bbe0dfc3e98dbb0762166c15f8eeb007600e450185730f66259c4b78be917be3b9c08c83650c9e1be43fa4eed95d2378a775c98b06fe1f4c42485df1b760ebc1d88edd075e0ec430e8aff0e42210a774c98b1092177c6dd83af0762392c4218aff0c3a3b724fac8490bbe17146dd89f514aa29244ed89a30dda14545278847171b15ac5744847875e0ec44234b6f9a7e392c0f08b0e908f1ecc4b38be91c96210c57f861d108d27d642485c5075a146c5b78b8d140627ac37683390af604144fb831b05a60b544fa854696df272c4d986ed0af60ce408289bf06362dbc770c43d0a8d2e364c58849075e0ec47708b8c9dcf0afc72582ef109602b4449813c971b0ec41d78dbb131621242ef8b8d1db93b863258edd90ca1fd2720c00b001e1442423c98b125e22644238afe971b0ebc1d886150c3a39c457f8aa1108626465c68e52908f2fac0d4865c830f012c0c38abf14de071e0e38327064a264456d41c78bb621244be8bd9117e0afc1bf8ead05de2b6c06a8990830f012c42381c714c63b747708e41057e0dfc0c387f91d2a)) (q (ReplayFast.packedGroup 6 0xeb452285db0faa1f441bc870f07ee0fd40da8a19135a1bb437386ef14f229ec53e8695056e35f26feca190032007400d8928930b26146d6cb6b14fd261653b85db142e278c4d58ead0ada259c4b2896f175a2de449887d50fa2128c1c08383130a1fdc3fc861f0eba071a6a8c71914f1261650b89e313560ec4448c3af038f2bfc38f8842800b012c00281c689931b9c7738ad0838f29bc0e38aa51d4a29bc0e384c916d62b6a264caa50a2621ea0e3c1c7157d061e2078659035237f444b4005830e0d4c02587cd000a0c8c4488a631426277c53085cb117a21241d683b1075e25f44bb89811226237c5bc89310992297c6a88a6314c218644ef89a914260c8c1948dad1485132630c87f50646141c64a85a70992133c2b6886f118e0cb2448c005030e012c19383251122261445e8e89155d22460028325064e22444c2ce93157522460028325064e0c8c0c3804b130a2d6c0028323064e0c940258187130a22441d783b1075a0d4c3e68df9139a280c51b8a55109225dc4c08b79126236b6264856b19e3144c082831f06360b4c16a8e8113b126161d783b1075a0d4c3e68947174e21244be89771302237c5bc89311d1218643fa8cf1143e27ac4c24cf18c320afc2838eae930b26142644ba78bb636b24a3c2bf15422abc6fc85070c3221244be8977116a237c5bc8cf10b4d00160c382bf00960dfc0028a631426269c4ef8a610b96186445e8849075a0ec41d7897d12ee22fc5ec88df16f234fc17787f50b3a29ac19d8227174e297a113c507019e22d42d381c3044d16765318ead0f66297c2b98946800b061c02580051dda12742ce8b5b1531167674a8aa6893b2a9c15f837f15761bb455a8ef9093a212477288bb119a167224ec97716f21fdc3738745093a3bd2772c37f057e0bbc0628d3f03be0d4c4b988490e1e171477d87b30ad63b942a54efb92ce2594467859d96f20d842ce87f89df32aec15f8a990ba2141c424897d12ee22d45bc86810fee1b9c3a28ef597f62ada776caa71dba0cec74a8ba715313a5615f837f0ba2212474a897c9dbb2a9c1a98abb0dda2ad476e8eed10ae260c4b9870f0dce38ac55b4eed86fe2aec3768ab5154e3b7469f81df0dce2adc773c44318c93b7655d83ad057e0dfc54c85d1109225f445f82ef01aa1b9c5268ab7067216460828c3f1d8d00160c3804b1dba3b9c45e8ef3155e22f451189ef136e1c0476e82bf06fe0d4c2c88a4b1dda1fe44c58989175a233c4b9800506be141437e88b49de71bb455486e71cc62aaa773cedd16b63b9a703ce1d09461964437815d1c0d3b9e1d783b1075a3b7415f837f0f9a0d4c06585cb109225f44bb8981117e2f6446f8b7912622d8c69f8e4b05de261c0f080c50de2280c51b8ac51dce3ba677980c71dd215ac778c4431dd7144c2a64ee98c32128c32b8aff1086210424a850d0b4d3b9e51b8a030c321fd452a8339099215ac32885051d5d1bc63d985730dce144c2b586510863293c7638ac081970ebc1d88525057e0dfc4db89ef14462abc773897d12ee260445f8bd916f224c469f82ef0f66078421886e70dde01742f0815d01961bc2773c6ed155226e451189ef136e0eb41a9897310921c3c2e28ee710ae25c43d9856b0ae6292c289833908253b9e42485c5057e0dfc69f8ee903be173c772c7a70d7d3b7615f837f1dba22f44db89ef14462a5c2ed884912ee23345bc835f0fee1fe45e982830c3e3b9245ec5cb0c32212445e87f898b3176c424897d12ee2f645bc8ead18b21fe276ecb6b17193abe2d386ff11692e365c68a971542172c30c86ed10922a6c4bb8b790fea1b9c3a28bfd15392e361d783b1057e0dfc2ed8eaf109215b44be8977155e272c5018a37117e237c5bc86190a0e34fc17787f50b4e22d40f080cf044f133c2078b00830f061c1138a6f154a2e34752c327064a2b6c2c88a58971b061c113804b154a29bc28a887b15b62d6c552487b954a0afc1bf86ed15922e343768ac9154a21242e2887b06fe2a943768ac9057e3baa113c1870b36012c1138a631532145454c8ea5064e0c9455d859114993a9654c892516b62aea6c3c5e71096248a492ca99057e0dfc3768ab5124a2e364be88bf17b20bbc3d980c50ad61942492ca9906fe1bb455a8a2713760afc42487d30b8a095c0b182ef10f7215c4b88b8d0f65095e25385e7124a1c8402f4227830e166c025822710f6297c12b83231b0e1fe44c48bad109217146a88e9f8646297c28a89a9142a0ca45218e71161a18f431c83bf003a006473ec01b1219361e1918bd11aa32e9c5354bd1865227d45214257934e284c15f837f0e022f443fc898b131222fc5d688cf1a7e21241af82570382177c6a2c867114e2fd665681ea97a31c044ef8a13057e0dfc30f861d17ea25f44bb88bf119a2de4177836106be1fdc0568bd097eb187430f870113be269c509837f10921f4c2ef864b17e61ecc73e4bf3857e259c4b28be9119e2de469f835f0fee097c752487b9dea21ec1918327064a22443fc8989175a21242e28b5b16d329545a2ca39139a14547388b0d11a318f431c83bf1a99225600d894491232d6c441c9f514a921ee77a870116b60022002c701057e0dfc42487d30b8a177c5b480050ff2262c4c4898f117e233c4988b6305de0d84062854b0ad638744218ee7120201fc0bf87131ded) (q (ReplayFast.packedGroup 6 0x1fd43a78a9d14921fe419c83ad0b21027e3fc809f0b8e17742ec89b713de288c55783270ada396c5ec8846813f353c2b68e5b12e625bc4988e1c80fb186430f861d136e27bc5118a6115622a5c557856d00fa152472d81c7013e25bc1d78dad126221a4748889d105e06a455684ed0cbd016e002805b0166055c12cc89114d9055e0ab8d911a9e09062b787f9075e0ec43fa883f12de24c470e875b0d0d055e3fc83ad0fea055c5518a21136a29244178339153e1d3c68f8a9c83cb0df46d841578bba353c3fc83af07620eb43fa83270ada152472d896712de2fa44988b651c3a09f44cb89d7140e276c417833913fe347c3a789fa8167171415f86150c3e187432580b314da284c4d389df14d6297c3e0851b0b7a04bc6ff8a43065220fc06a896717d2233c177837b1d2236b43fb836706c209641418e9115fd02ce0ab8e5f064a192c32780d50166026c51b811b17c2396a059c3250c3a187c30a85c50b360afc03e8ad91396280c3e0851b0b7a04bc05987f7105e2b4c3a98aff1d220dec4288e4a816701f450189cb0bb21774192864b0c9a18743f98dad1d2220bc1bd8e4b15a6230445d88c3054e254c4668bdf01661df20abc61512d218545ad81571d6e283a0abc64b0c3a18542e2859b064e152472d896717d22d947488157013e3adc4ed4157875a36b44cb8a0713b60ce43e0851b020a16e418d856905a60b5420d804680fb187430f8687075e01f204fc3270ada396c4b38be916ca027a02dc59b057e00140ab8c570ff20ec41d7805b14da284c4d389df14d6297c194856d107e0354417896712de29a45f4893110b20bbc32b837b09d9016e3fc83af07620c9402d8aa31366287c4f58aa10ae620fc2a4882f12ce25bc54f8be91262327c767405b864a1fe41d783b10fea0afc2b780d51c4e3a2456c89cb140620bc56987511b5a223c2c3837b03ca392c5c288bb0a160a84466824106ca016c09e45879406272c192856f01aa389c0878df1125e244c45f85871d2707841784e89864a15bc06a8e27107e1a1c4b789310945315e15f8c5714da284c4d389df14d6297c194856d107e03544b3896d17022fa44a9853f10b20bbc1bd882f14d234bc30e861f075e1fcc6d6886f09da210c45c84a505521df262bcc571cbf2a8c4178e5f153d327e15f837d193d397e3778aa098af0c942cd856f01aa389c62b87f700fa2b644178bec80fb03542b783250c3a187c15f883f0d0e259c03e8be91d960bc2713c0a1013a026c32f811b111224ba62bc3af0c3a187c3438ad9105e2b4c30a861f0c3a0ebc34383530a36389c0868c7118ae28e44e68a0d0dca2b3434a86d319961b5c14d84e11d41389e63885688d0f03542b78325057e20fc2a4896712de2e045f48bdf16ca0bc40f08687007600e408b4157800a055c5368e9d112320bc7104157800a055c4488d91954620bc6c848918ff20eb44c88e27146e224470e4e2792e6353e56c882f1a9d347e28d810506360c7c6b282d50442276472f845f172d25ce3fc83af07620c9c2a481c71cb6259c4b78be912622d9413e86590cae281c0d4882f113227fc277884282af18540ab89699d6e29220abc615000a3af40ab89730142027451b865f112325a472d41578c2a3af40ab88910142027468f4e0d8a3639ba5adceb714a925ce2cd8dff14aa268c4ed809f864e3b1404f4157875a2644448897302ad22465ec8e5b112126462b68ebf14a925ce0e388919bfe29520e3c3270f662ca442c4157925e055c30a851b038e146c30a8ed50a930c9c4c841578c2a146c0ab81c78ad615b475c415782ae00bc01589cb0a7e0c9c5c18b6482af055c5018a07105e1bbc4ff4157875e187430f861510de225c0d4865f09da3adc025ca57105e294a002c04b000a2a0c0ab8a73038e2d6c0ab8a7314b60d4c53f854913122eb4448454994fe29dc53a861912e625f45ec8e270ff20eb42a4497394fe0d4c448c89112e515262a48a44838f00140258a8302ae071c5ad8a729b5b0ec41d78afe93eb196432b81a9094238320e3c00500962a0c0ab8a7314ee296c53f81c7131626245ec8bad13ea17146d68a451c4f0cac2b987b29b5b29fc28a8a5b0dda36b24faca7f14b61f44448c70f030d071e0028a7f00962a0c0ab8a73142e278c4d58a7714b627d419585730f66259c4b78bd9175a24c40e387f902be0ec41d789850bbe22444298a82930b1fe41d783b10faa1f4432b84a30702128458841c794b60cac2b987b312ce233c5d6859b142e278c4d586150c3e18740e385df0bc226143fb8e2715fe223c42183810fa6096c1af8363058e04f24c2ca1713c626ac1d78891930a2bfa0e3c61d0c3e185452d832b0ae61ecc4b38bad142e278c4d587d50fa20e041c188910fee071c713c7611a6629ea448c61d0c3e285c4f189ab112127d60ab8a73148a27d43fc83ad0a930ce42a44dad94f235f62c78ae88a9326b42a4498590860d661c087210fa5061e37686e714f238ac53d415794ee296c4c28a751b5a141c30c85db142e278c4d5856d1afa055c4c58989131e2eb447d89310faa16a42d38383027204dc1ac8187116935f62b685070c32176c1958ead19ee259c0698bad1c4e0e043ea41578c321fe41d783b10ada285c4f18a4502ae0ce44968bad1af926166d6898514b60cac52286e714f63a0628d8ec69afb) (ReplayFast.packedGroup 6 0x30140f382f310a621bc25488ff00ba0574278865a81671fe41d783b10fea28dc5018a39139a0afc70384a30cb20bcc43781df03ce225c56281a902aa1d546b98acc80fb016c0258a6b00120c9452a83230b8a2d12004cabb14d60dfc15f800901662a8462c85db109225dc4668b7906c20d7c3fb82a30ff1002651b8a0313962aec535837f057e00245578df90c3222f442483b1075e25f44bb8981117e237c5bc8931168e0bbc72589870fea07840628ac500fa381c2b586510a0a255c2d385a9081e133c09c88411b5901f60628ee880b7012c02d89f31376289c5318327023a01f454c8ed31da1047676e849c80fb1494193859b0a2a249202dc00500961f3441d877b00b60c9c1948a1313be290c03e8a5f0bb615b4424897713022de4498811d0c3237fc53042a385063ac203ec05b06520c9c52189a90646001402587cd107601f4530827d917a0eb424a407d8a4a0c9c03e8989175a21242e28e9e80fb0c9c5e8832913be284c191877b00fa21244c089310f6204763fc83af0762128c32b865910de225c47f81a900ba13c203ec7f9075a145452189a918b9016e025837f0196016c4c58989117e2eb45a387d303be1ac4387807d14be1c0c532407d8096016c4c48bad1092032c03e80b31b822e9a03ec04b00b626245d688490b9601f202dc04b00b6047453085cb117a21241d6897d17b2167208ec0cb14be277c4d38a130b36145450087f917a6185430f811d0f6619542b58e6f14850476380837f12ce2eb442487d30bbe2fca02dc04b0196016c05988bd1b822a5a065c5db1d5a2ebc42440b3971a3b34226405b8096016c30c807d9de60026292844d0e021494226800880b714941bf86ed057e1fe422680cb0b9621244be88bf17b20bbc06286f0809700140258abd14c602cc55d404b80b60014025811d14d62b642ec8323064a2954417827d1bfe01f213ec2a304f922462838b5885472a8451b8a03139629ac4c488fb057e224455785070b8e23f432682a29123295451c89cd1122234468f45d98096001402d811d154228dc50189cb14d6262447d898b117e0afc42c85d900fa2abc28385c711fa0a8e2d382a30b511766002805b009604742ec8ad89123041419c851b147227344488d1f0ad231fc18e83bf1805224608282d505a615a4428c45f1289176641785d904fb2b4c13e8a6a8bb329ac550898b117e216415f85d91d0229522ecca371406272c4c588bf122603542b782f103be079c56286950bb2109436045d98a7e14ec2ec8e8a823b262c5ec811d14da2a8c2b68e5a823b262c5ec8655023a297c521882f14d21b8c5338e8100fa298428385c71cfd096629182d50f5904761938e5b0ada3a0a025c005009604745358ad904b22b3456c882f0dca2b4a423c6950e5a1afa12cc2591cee2952326c5cd108d16463428ac484b329ac002882f15a609f451c810f00a22d7c6998577033a37d4323411d8096047453686ed0dce2b1c7318ace823b016c4c58bd90096195408e800504b219342c886658dc6299a326c82f14d116464d48a150dd229942c784430d2a319435e82750fc21cdc717807284b3016c4c58bd90caa396c2b585131aaa262c5ec811d1cde04145d284e30c8e067c326411d9486396c37686e713f2398c528404b80b6262c5ec8515009629b456c83270239012e002805b009620bc5698a6b04b209f63728acc84b32b4c28a87c114d6283434a84430f5a319435e82d31ca9012e4c58bd906a619540258a430be614542bd854b01c203ac2a387c10b2239c2025c98b17b2195428a85f31a821f0415f83271cb6173c2b583790dda1bbc2a585470fda012c07584430cca302c561405b80b609f455e8a6310a20962447c69111f9214630a8e7284b309640024847826a16a2153c5a9093216ba13ec00504fa353c1538a6d04fa39443fa87450dda193e5fe8ac6854f09f4002889104fa309c15344958af633c2153c00500b609f432784950ff20eb402582a70a2615ec6aa864d867233c2325c1a910d22272153c3530a2a1f042f982a70ad6151c2a580eb01c2164631c8d63093f35242e042a78ff2164419383af0762396c4b3896f17b22fa44988b65054e3874423885310d222740d4865d093e196224ac3270ff20ebc2b9883f0a92259c4b78be911f624c45b28c9f1c3a309c2c8864b0c9a21446d688430b92195c24a85a70b560d5c72481e11a7d21462608c1b0c8e06745af882f1595192e2f985150aee2ba432547f381f2045a327c27d00b600146138d33105e193a343c21b0631193e3738aca8c9b20bc556464b8dda20bc56144ed82d202e407842a78ff20ebc1d882bf06fa055c70382ee84fb016c13e8ad90c2a18641538aae84fb185402d827d15be1b9c536427d8c32185402d835309da09f453044ed89da016a2c8c82f13fd13b630c800509da20bc2c3c6ef155913b630a82a786a609f62bb85150f8217cc2a3854b190e16e40f2c1690172053c20a84ad012612320abc2bf03c9016e02d8abd02ae2aea12cc82f1c7d055e0ab800484830ce40e3c105187e39ba0abca63016720bc04fc6ef1571016e002805b00fa09643fc83af07621fd404f832501662a8c4d98a1f13d62a8454b8573107e20bc2a4896712de2a7c5f489310ea2327c6d6884309da172432b40b38ff2335c1208aae813f027c551882f153e))))) (q (q (q (ReplayFast.packedGroup 6 0x104a4fec97d117e0bb437186e903be299c7738a64939300145d582568a93035408b44a99b0e1884714427d87ee0a3413782ba84af08a4002827d0afa12a424a82568953095c3778615075a12a41918325038e2952254c2570dde0dfc1a989fd0952215c4c1818889531bbc1bf82bf05de03147788aa1081e2f4212bc37f057e192456989ff138e28cc254856b1cb615244b38965175a233c5bc87d31dae259c5d6884906fe1f4c2538be9064e055c71486211da6095a254cad30dda2b0c4e486150dce2b2c34a84590ace158436b8ccb02161474022427d845209f42b584a906fe2b4c4ff89c714660c9c72d854912ce25945d68be916f221243e987f90fea055c253875b1c512f465de8a5484fb001411484a904f9234e2ea85d71c51220e4bb88df0b4d0d66469898284fb2b4c4ff89c71466220c54f8bd11176215c5bc898312e21fe43fa88491cb617442f285e30ae209f41ac4bd1864e0dfc15f82ef081e03145298bbd83720ce473a4883864e0dfc3768ac3057e144c44188bb16f21fd43a286e71d1a2b2a5d7c53b174b245c45b47858c061faa114c22917560012114c22914da00145348a6b0f0a18545c6857d179e26a450a89630f46158422c86648f0b29a415f8005174a297c3c28b8c940318cc3178ea08f0b15f44188a69135228545008a61184e141c4c58b59116a299c3408bfd08b21b5c14d87770c5e2f3c3c24ba593222e363748a64970b042c0784753875e1d4c3fb4b7b8e6e2ef25b4ca4915bf06e419c83f68cc3198456f4b5b806600dc4da85fd0aa1198605280a90cc219fa5a2c5fd160f144c2a54853837216046794229800a08a430a88530dde2b64506857d179e28e44e689630f4631c42b04adf814a02a433e49f58bfa27d2500c7c118c1214e30a8ad315aa28d44e4857d179e1b9c3768acb158611643c2cd8f12c508a6429800504521e1415f800515be1bbc52a81b90b2a309c4c58a0115422c1c5578507116a1a045068b59159a2ff422c86d705361ddc31784f50cf92c1e2f686270cf12bee15f837d1dc510c652784310f56393a56fc2bf000a043c19286ef1472014456f87f91316262445f857d14022a8406a82f103ce2b1474d8aaf0a0e23f45ac8681159a2ff422c86d708ea0a6c27a877695bf1bbc51b8a0313960c9415f87490fea262c4c488bf11f6392c64f8a011542035420782f106ae0d540f38e9b155e141c2ec85a9093211fc7144a01932228324fac7eb0f46152a114cad315aa08a43fc898b17b2396c37386ed0ad62b2c56189f514a606e422c8ec7199633cc28f851d008127d62b88991153d08a64e48a35075a08a452981b90b2a0ce41fb83a3170e35ac27d867e845327d45f4822893eb26243fa86e70dda1d145658bfd158508a64e48a35170208a43fa898b17b2396c3768571158638cc54f4229864e327c7258a33138e27fc15f875b1b5a38a44fa8a9f01aa15c417881e1054208a467b49f593221bb4561485390a600124c8c57d0bfa25ce2898ae892d317a428a8ae8928f15f4583485390621e1656c86ef15a91c9e2f083830fa91a1e1698686800b307c0024187870201f639387d2800b01f43e6804b150629dc002883b030e185430c8a750a36214c53f44c996f63ab20c3c7850ff2262c4c4898f17b22eb44988a7f142e26ac53b8a5b0dce29ec264877f0ece1d940c38dfd14e605f42ed856d1d5a1f543e8832b07020e0c4fa478594fe29dc3c286150c3229d428d885290f70e043e948539432296c3738a7b08b225ac6658569021624a21acc3591c511e161d68a7f14ee296c26487450efe1e143fa8187131626244c78a7317b22eb449885db0ada3ab43ea865906460de46d044c994b629fc3738a7b0dda2ff453c407d80960014540882b009629fc0028a8114b620bc71b404b800a00244298a6f09922b6c025832514b20c8c03e404b94de132456d804b1592278441a8ad6809729bc2648adb157e21ec42b8983109217146f685db154a1454025487b94de132456d837f057e21ec552840f0166296243dc37f057e0bbc0628b4703be29bc2648adb0b1a110c62586c089932afc19386ed01962b24552887b109225f445f8b4703be132243dcabf064e032c5528ded0a2a21ea429c009000a2b744158852924b217c43347b18f6229ba468c5070a6d225e348884490a7002456e8005105e214a441c59d05dd214e0048a6f15b61ec63778ad68ebf110c380c5130aee151a378c4ed1ae9176643888fb0b5e1e64386459d818a1942254c37f1b2d1256697837f092912761bf8a691c4212564c48bad0311113657d8848881f0c9464642a395f60bba13ec7510ebe294c5568e8115950576015802d05e504761bf81888013307c00440b386a201f62cc87ba80b7135c281404b8b1a2ba2004c04b00b629ac55d8009064a01f455089471576176c4248981126225dc5bc88cd12fa22fc489837f057e02cc3fc87f706c20d7c5e986150c3e0a0c76f40b394aa28dc50189cb15760afc1d683b1075e37fc4c88e0709460bcc29c8edb1b5901f602d8a6b009600241928a550646273455d807d04fa2aba03ec05b14d6012c0048325064601f44c48bad109217145b4407d80b629ac02580050f9a002455d83251106149451b8a0310761dec1bf82bf0ff21fd41d883af00fa21244be8977130222fc46689310166) (ReplayFast.packedGroup 6 0x89e41c89d082bb0c9c2c9837f075e0ec41d681c7057e0014440897d12ee22fc5ec88df16f205745a382ef0f66127429488b50d02077c41c86610a021afc68483570e7a05cc2f783f70cfa18543fa833913b6283c1138a4a910300140e388390cc214041bf88490fa61714387867f0372014444049cf8c42164c1bf81c7057e001408783250482103c51c885700a2273a310c0050afa18824faca550dda293a310c1c7000a20e41d686211116125437689d0911700140e388390cc2164c087805113fa140444589f50b8a25f442449fd9d0e2a824fac325117e261c56286e708ea1164560488b8a0220e41bf86750c2a222c45d885716f2260c3fa87d30e8a1c3c3c6488b864a0dfc15f82ef018a2c1a310c1c7000a20e41d6862111162da24e8cadf14a9222e28088390cc2193c0188051111606e43cb867f056e17fc2fd80728c4300140e388390cc2043c02886210c9e26d2310c005038e20e4330810f00a2164c1bf862110ae273e4c189b990921f4c2e2870f1101257e27c8c48910320e4330850108ea19fc3cb878d110213940d982b3056e006c0ff4621800a071c41c8661021e0144192859306fe0afc5a3815d05de077c0f080c70c41222e41c86610e7a17fc1ab4621907219841d883ad0a02193c23a8a1f13d62204387873d06ae18843e985ef036e17144be8977152e19f445a88df16f2185434885a70fea133c445488199a61e5c3c682b30fbb13943bc462193d6287c41c8661075a1c3c39e83570fa617bc0db8977152e19f45bc850d0c2a210474c4593838e0014114859310661ed2114c0050afa08a2218c4450d79104e31087f4854f0adc6b54229875a071c15f800504520a9c4e68a3915b220b42098379170e180427f87330cea19fc30a83eb03721e4c52a87451772103a209c82d15be295406a8325147227344af8aaf0a0e104c7008ac4882728e421842a7875a0afc1a98327054e0de4120841314ae20e42ecc1b906720fec13783ab02f2140433f4413857e0c9c1bc82410dda104c41686611382293c1d185d9037235ac27f867e882720b433082bf064e0de412084130c0217665c38031006626940dc83390259104e416872d0fce1e843308d090fba2e1a153c327075a0afc15386ed048227d44168413092b2b7c5274413875a20b43308430854f0c9c1d883ad057e19241be86ed054e281c4e889cf147a2b1c4fa88390ae2035472d896712ca25bc5f48b7917be0bc40f084950b8a0d5c20987f50e8a12a6280878c892b03542b88ec119ee0a8424a44138c2a104a1abc83906ae1cf2153c6ed054d0d5e0db8880854f20b4330835706f60df415386150bb226fc4fb89c11456257c5e78c0b15521fbc3f485070c4217143d18e2908fa39bc2d68a4f123e15c45ec8e5a886320b425442a7864e0eb41538e5b0ae21b9c21885d9905a0eb4254c72d0fd21e8468485d8854f20b41ab837b06fa0eb415f896712ca2fa447d8b7916c61fd415385c50bda25a4554872d095125a628385a8895326e42ec42a78fd61fbc3e0872d155227dc51585070eb60a9c7144229875a071c0028229139a28e456c8aa1105a17f45d887a30f4a152c2548b87074a13fc33f83e703722e1418d44a9905a1fbc4b48c0a8453071c00282290c2a27f45518a21136a20b45e78c0b0dda2a6c4b184a90fbe2e1c27f8674895320b44da8a21075a12a24fec615165a269e41685fd0827140433a4229864e071c15f8005045228ec50f882d0bfa104c3768a2b0b9e1cb43f7441386f21fbc39686ed145508a61d681c7000a08a43768413154628844da8a9b105a1cb42ec83a3170e35ac3eec4ff0cfe0fac60745d9905a12a63f78d6b056e0fe4339879688270c9c1d681c7057e00141a984a90b9e274441c85d914ae06e419c83fb04de0eac2ff84128bb31bb45638a3d021e269a2e7c82d0bfa2d6c3308bb10f461f742e7854b131605d43fa87450f1e1e3413784ff00e512a637683ad095227d42fe85d893eb295c41c8ade89530c9c37682bf021e1b9c25487450fea262c45f82ef018a14c451e8ac7134f01443274723856e1e4a327c50116b914c641689f484530eb41bc837d06f60d5c1aa89fd0dce1bb41148a210e462a74087850100a230da114c3ad134e08a429884a88bb320b43f58b5b0cc21fbc3d1872d1816152c0758a4e8a631d143fa89890bb214c423e8e288a6311fc2ec44a98952193c56744a9905a17f43f587ef0f421cb45fd8ac0845308a4254882d0fd61fbc3e0853093fb273c4d9882d0bfa1fbc39686ed137d269e4cb89d7140e27ac41685fd0fd61fbc3d18c0b0a9625a60b7888187f21e2c33f4723954629244168ade8a631cb455444a9956225a456344959102226407d81ab022908a62fe85e91561071e0028229139229a40e38494893b0bbc29887b2848315c406a883f16520bba0e3cbab14d612740e38c050b12297c2b5837f057e1ecc4b38be905de03545f941c78c2a0eb4534824106460ca40e38a42848318541d6837f057e1924254872312fa22fc17780d50482290a391c6150762269c5098849030e17442f185e514c2210c44c851b1c1a158c0d58a4301f215c406a883f17c20452254c37f057e297c4fe8a5f13be269c509837f0c9221243e981870e4a1c8c2548a650bae25a45304c0586522fce2ca8a4297a3070c0f544138a26)) (q (ReplayFast.packedGroup 6 0x4c6338c71121932fe1e18cbe9a13208c64d44d38ad634244da8571134a0ce42694c67802e00540098d9718ce00926cbc3370cd9131e32f84c709e136462e887d49b1f141c2e885389ae7176c4244d638af63baa56fc7c30fd919e62898ade8b2f04540d18678892b165c24a4bb986a2166424a8bb90f7b20d43de4d558e922cea638c037006a1b9c638407d870a01f23cfc7410d891a9e45b879f122e215c29d86b305e1019e4da8013002e0054484850701aa15c4033806b0c162fcc487891912ae215c35382f09a9f17cc6a0c5150a9d347e30c87f90b520eb40978370988f20bc6234d098a26355224ac351092933c62ca849499af178c3e84495806600c424a4c8d8806120a62cc50718b123563d188088713212c46a838898cf00dc01a86e90dc6319a638cc65138931862ed8d0c98bb18dc4064c5981aa193a5b4c09116d1315e0138033006a312e1d0830698930a4415d4c3f876236d2602c32904812fce00b8015002617142f6890917c3141c29c4b838ea218743fa4afd90321fa24cfc8310fd5265e1bf8978904f0414091430b842a0efc18f42f795fa1eca013c017002a004c0138025061625143d486e917e5009e00b80150026009c17b882f12a90bde01382f7107226f217bc99705ee3014191882685ef0bdc4b38bad0faa0b444d8837f1705265e00b801500260c2c4a287ab006e00cc2b5856d0a9a256217bc7ab002e005400985c50bb635044ac402797c2209c1918017002a004c1858945057a1eac3d4899f132e00dc013803505ee35044da8c3f12aa1ecc4b3896517022eb45f48c4b0d86270462b89a906860d3449489210e4603546d982f11892078c2f18ec898af270400b801500260c2c37689448d532eb435487d098971ea401b803518961b044e04c4b80d201ac350874298930c8c4cf8997002e0054013801306860d3449489210e46035443182f103c632ec4ab86ad0a7514d629a82f0987f0bdc00b801500260c2c4a288270f4a1f9c39689c1066e3036376890c85ef0bdc5f0c017002a004c18589450f5600dc01980310ad615344da85710ada26944de850108de06e4092855f0cf90bde2e28017002a004c4138323180a259c5d68c0d13820bdc64989548d532e0447e86a90a6d20a617886b50a7d0bde00b801500260c2c4a2882706462f844da87a5057a30fc3f4837905ee24a419c8828987f17141918017002a004c1858945180a259c5d68c0d13821ea401b80310dbe27145fd84590f0211c261bc4f1034e197a606c7a9006e005c00a8013006a1b0c387872d0fa22552602c017002a004c18587b312892fce68489c097c31eac56fc5771aa90c4e18981228cdb00c401a866c904f005c00a8013061625143d48031006a34244e086ed104d20a61208920904f26a4336c2b904750c2e5c185830026005400b830b12aa2dac41488271771134e019803109a50d065e38024861730943d48d0913822b7c4da80370062160c23b87b50f760c2c06a834086172b7c4da82bd0f56005c00a8013067e24340f382f1117e25f4168830b1362158c424866d0bb626f24eec9dd05dd2f0641b8bc0978f1b7448e4341868226923dbc82b0f6d2ee601b803100d6016e239805b08ed2e0e16489ac96d3024c3ba4b5d85122c425adc42b08522c3a596c95712ed137e26f85c0965300cc01881af0202048a56fc7ab0af235524fec575160d27d6076830293a301bc0368742939f0e9c1d48072932b1fa43f386bf02f226524dcc5070b8e32524d3c37104d20dda4a8c27f038a0922456c7c711170f341b7442d892e10b2440ca29003600644a84723870a1cac3e946898d120b0447e464f86fe17441778b830a711886321876d102117664128dbc8b9f086419f82368b27031c16182ee8a5320d45b5449d8a9615340bc88ac86af013c23942a79072198419282bf0a020a9c1ab80d50a52079c17888bb1186215c5bc891712e21fe43fb86150e8a19d433e81b70b2615c44e6849d15b1164e2e28e5b0a722b6428385ed155d14a641c8661158a2b1c4e085711cb625945bc87f90fee18543a28675179e12766b58c0b0e450d5e4fe8501107214a41ab88bb16f21fe430a86750bfa2f1a1abc1e7064a0afc24e83568a53140441c8661158e27042948b870bfa14c621f87008a5320e43308ac7138217f43f78c0d0cfd127615f83791a7e079c5628ac70b9e18544d3435785e203142988bc6854f140441c86610c9e11dc212803708820a9c56c8aa301aa15c472d896712ca2e045bc853f0ff2171430a8674854f20e43968b870fde0a9c3cb415d800a15f40ae422780360074021415d844e071c00283530b261f340ae8839075a0d5c2ec89f486af089c2c983571115089e0e3800506a6164c3e6815d10720eb4113849d0bb2295224ec2270b2605740e3800506a61f3441c86610a0222044bb8b790dce12740dc867f0cfa05e430a83ab0fea1cc471c449d80a230dc5284495837204b2113c1c7000a164c41c866106fe0afc0878051092a103c42b8983044d12560e38005107219840878051092a193c5504495838e001441c8661021e0144280864f08ea1b9c22c8a9c844f0dfc0e389b900090576002857d0c42164c1d681c7000a05741ab84950dda089a24ac83909290d5e1bf82bf064a090420788571306378a0aec621075a071c00289cf02ba) (q (ReplayFast.packedGroup 6 0x28c450a869d1a2a1e443668239046a0d0c101455780ca1ae4698855719ba15dc20cc419195133763678a390d72155c66e4ded8f520cdc18d45578d9e28e405480a7010e022434a8a310ef21b8c51a85570f2134c63678a391bda34c451a4ded8d7202a40538087011237b451686950aae377a6f6c7cd00c6019435087430d971b3c51c80a9014e028c36f879108ea1b2c51849398b4e1bdc3fa46b98f9a018c03289390e86155e05480a30d7211c42ab84769a2b018c03286950e8524e649c8d149bc724042784d158152028c23b80a90146155c2384b318222196249cc087010a0224212863b0c62289451485cb166228d468a856b0aee288428389389a2b1b3c6988a38966302a4053879110021e5a49cc7131271206e2e887d08d9f160c18887a70152029c05180631a2a28842a587b5146a206c5168de30d3a2cc4073847504061b3c11a86eb1429378e51887b5146a206c36e8a2c8f6b20d43da4ddf8ef21e4268ac0650a4a206c67fcd1508331064223481b8d2a1ed405480a70146021c0448cff146a206c3bc87910d7211da67fc7bb0d2a33fc5184dd98afe19826e0c2c11d2536d60c08ef69b6303b42a54bb5876e0cbc0368d6d02d205bc1b683f305162ed41804d6d865e0c0a6b5c2b90f1d359e1cb82cb06dd33c629c82e10f65336e18e8c71063532e601080f298af0c14180817518ad3276165830118e70e4c1ca807298df0b3434c830506021afc36081750976315e13b807298731f443ea87250706218a606c05108e1302e470898e98071a643614bf3897a05e40394be38a1a39b25e3c45916be2fec36c8b3d01fe1a7402241c991f6169c4b487f9099e06140568159051221a44398aff112621140e4813b058a23f25d8cbb10f86180c4b1867917730e643f44bb18f861fac3f3839b0cf12ea6122870c970f14042c4867496f7085c36a4b5790321efc5a2c76f167f0f144054b2f905e2ca615c8796962b140441c867e939f1b544e786d2961b114c02349cf88a6087c02344df8a2a137c64349219422006c00e8019124102f618280bd1251004e00989ce9403004c50042278026089a4ecc01316f526560098994893b004c24e49d5802632724e6c013161927160098c029383004c750408d80260232045c0130115010e0098042937b004c4ec408f8026023a022c013008926d60098dde808f004c02349a1802626824d8c0131be526b60098be2934b004c6b6473d80261cf24b1c0131ad524a60098d66902b004c63746798026302a336c0131761165e009896289a7004c5c3449580262c52226c013165d0f760098b3e80e7004c03942ff82f205b41b942a78b1e03c212bc0130f52011402386e30dae247211bc3a107ba05cc0b787eb04531e94181418382de0fe204bc173037501ae19b83b71bb1019e0f182c105e1009e1e18017866e0c7a00ac3c30bb1004e00b80150026019c4a284d3004d019e0338027012e01ac4de40978ade2692035c0270ad62ea2034c6311a65019e0098015002e025a025c44d168d00de40a880a806b1e0433d402780d627040138017002a004c19d8337181a2512019c10d0641009e0348017002a004c486806b1382009c3758024804f005c00a8013121a005c00a8013004e242c1db8b57092a2512018c1b307f5009e0138b571399009e018806b1382060c0138033006a1ecc4b38bad17d2261c4d68cb905fd00c60c1806b138200c400b80150026255462b892900ce27543db89450f66259c4b28be916f2012c490803713620afc034890d04ae00140f38229054e0bc42c480d5136901a603589c10062005c00a8013006a08dc3368596806f005c00a80130f6e251403589c10306019c4ea87b312ca2de4025896f17be259c0138069076e2f0c4ae87c307220dbc18c8195052600dc4a483f707e620bc15d8597804a08645e340978cf22562033c0270786314c4e2819d063500de5c0857d1062005c00980151242315c4948183004e00cc01b8067063603e45a289b501aa2fcc2cb406790620054009801718ae24a403589c1076e0efc4d88097057e13d433a85fd0bda019a01bc61519b6009c01b803106360c642af862f08de025c337828d07f5012e59489c519e2012a4e2c0270786314c40c87bf0632202c14d8dc08097315c013804b1c9926a627c878c8b9f1efc40a880c892b01ac4e080270dbe1bb44e28d7b13510d061e18c3883072ee44bb8b791b6a27341a08183092a0c8c63983c300950d0600a8013002e0c8c6da89cd18e624a403589c112420c944d485cf0cda0d02025c3b7136200540098017125236c402541838646060a6e0c4e7012d2ee65dc80150026005c1918db5139a31cc494806b13820edc4d88dc112aa0dfc6564dc186461eda5dcc0150026005c1918db5139a31cc4948dc1121a0c944d2cbb913493706191802700d6270400b8015002635ec48e8dc10dba00926e0c3230cd931ce0138c728b9f00c401a85ce9b6b0c8c03589c1006200d436f89c51b6a26a410c82369b6b01ac37689c09b63009c00b801500260eb41e189d50fee041418e82190eaa24720c1c0271c9906060c081830ff13686270848c9b2f0ce4633c10517852f96082858117c901ae63389cd00d61edc633833b139931c614c822280d701ac633852913991e7e14d822280d701a401b806b006a1e7a633c017002a) (ReplayFast.packedGroup 6 0x2946418ca51462077c3a787f7075a3aac1f980d5192a0de43ce82f2933b0c8c0448087010a37f42ab8a3906270ca4508858513390bde57085571442026451483130ade0bda570c91312fa27762ab8a21013232da189c313143a022404380851bfa01842ab8a21013228a42ed812505ee035464a8d8f0a0a237651287c90f590bde17b8eab14710c4e17b8a390112021c0428dfd0aae288404c8a290bb60dfc15f87d912fa22fc17780d51d550bde2ab8a21013228a4091c56d0bb60bda030cb610112021c042812314720b246fe88dd1422155c5108099145215b43e6806300c20d4c1d58997014e0294051806106460b541f980f506252376671855714420264514856d0bb60ca417b434b86fe2772091c2d50592048c04c8a290aae28842ed87b7145a04940438085011237f46728ae1142215bc06a86c1084a3a14092812319ca1edc5168a1515c228442ab8a210112021c0428dfd0d820af4207837f143a0b5c21b88dc8247155c51080991452176c03080a7014a028c043808501120d2c6fe80f5069e08ec11c81df0fa225f445f8123057a0354179837f16c30b4450e412394220c5409145578f6e28b42ab8b6086971edc51680a701460d2a2abc0991452021c04280610112381c6fe8557142215cc41f8df312ce25945d68b791b36289460d80f109da02ec3e98df106f228743e48c8506e218541d683bd0ff2290260dc085010e022404c8a290aae28442b98e071bfa20fc4b38bad1b36289428a87b7145a37cc6ba484f8c3a306a2abc557067a1edc5168e010aae38340f788dd01c2213a706c557014e028c19e823a909f0294051884e9c0f1edc51684430f6e28b42ab81fb024a1b02700c7b7145a10f418887009be702645148df31bff25f45ec86549be717143e8434b83f60d2a6f8c37f0fa5377e0fd8dd986860c02642c7c9190935763e387ac8aaf1edc5168a151aba28c422c85569abb1edc51686e716c32d8451c4d37839a08021cbc3970fd934c60828c089a2b0264514856b0ada0c4451080ed160d2dd628d8b749953084418c4c91803e03d23dbcd15146a32445188ca90f6e35745204cfb803e33ea694c7bf10322f9a68acc910dba28c267dc1cb1251324667d8a390f6e290468a87631921111e01184469a2b04945fd4d07878631ea67fc7630da933f61c88ade9933029c0528337193133d62c28cf48f6f1edc67f8a38969b1f6c5a64c1d804203c23dbc7b7183a28823dbccfd0676341c3db8a3c9a0f341c04c8a290dba176c51a88350676029c05283fb07fa0eb41bc8d0f9a161fda683c0a9014e1d143a78a35106a1e52681c6151a6533fe09286ed0dbe28545798a3099bf0cd45bf4ccf8f863472657c5cb19252d760e58200883308ec11c81cb0405026620c8d370832341c04c8a210b122d742898ae91a052c863878b20990b05346434bef8bae17544214b5d813228842f48bee81330264051885294331bbc50a49d78bca1f524cec0a501460184096812b016e03d2419c5950ced207618d8e13063d1aa6354842e8d9f0f0c4064661866e35ea2bfc0a701461b8c3778c84899f148c0a687c90b7907260fa83068133198451e80a9014a021c04280890622026451c857f1bb219dc40e88330c2a189c5208a35144a174467d8a310e9e343c3fa40999422133c51680990dbe333c51840998ae2198451e89d70132021c042899d01121b3c30a86310c4e290451285d10a0e1ecc67b896712ca2e045bc85370fea10a40e446cf862202a40528a18899f284429286cf0d7215c41888661147a275c05480a50132021c042899d011215f433b86150c62189c5208a250ba2141c3d98cf712ce25940698b81175a23ec5bc85371b221f444b485a70fea1fe424b8261030a133c5ae46cf88320de450885710622198451e852501520294043808501121b3c3d98967175a36445128627143315f433b46cf94220c8c194832b143228540fd83d9059227a449446b994220c8c194832b143228540fd8cae8cc320c420cc57d0cc104963678a3100ca049435c841898470c1405b892884830ca412080d5184533262838e3c8d9f049451686cf19531b7c51c46cb834a196235cc577024a1b3c51c8a2d015234a22abc0a90146110c23841258d2a28c40928a3d0d9e28e405480a7010e02243718a3519be1cb46ef412586221ae43678a390f9a04945108557145a1b7c3748a31146a345436545578f4e2ba2092c1250d72155c3d38ca90d2e1a6446e80b70ac532a635c80650a4a33fa092c6b90d9e28e43d487a700ca152c0928a1119520c8c194832b1432285418281fb19fd32a63678a390aae029405486b90cee28a43d3854b144215b45c485570d721e9c2b0841d0ac6049450880a5015219dc514854b1442176c3678a390ada1e84043808501122eb469888dd017e16f45128ca9199104962ab80a501521ae433b8a290f4e152c51085db0d9e28e42b680a3025a049419180fd0f66259c5d68561083a2374698c6991993324c51646b9810a021c04487a10f4e155c03286b90d2e12342dc8a250ad616145088d3119523322698c6cf1472029c051832306520cac50c8a1519bb07ec11d4ca98a0e17443678a390d2a28c43d487b319ee259c06280d5175a28646c88379060e07ec3738a148d731f3451686cf147202a405380a300c61ba436f86ed146a)))) (q (q (ReplayFast.packedGroup 6 0x212429c04f10a5398e2b8883e9cbf17442d6439d873e0e740394e55867e014262ec7bf102e36f261cc7e90fce18140094b0f87a6088466f81b18f4a0c620d0c1b107aa04040d0436386ce0d8c16282c707060e045874bef83de1b025e9c1ed0601234e3f587e70e66004a3a8c445082707d4361418792ce25945d68b790ea62f4c0c387510825061e1d8818711a621bc61c4bd392ca2de43a98967175a061c3fc8bd30c4621bc57f8bef1871235641187a311aa1dac3b4801b078e3172725c05108dd23563d188d51016067c31a8e3f878a006a71ec38f071a01ca71cc39b073201ca71bc7eb0fce0e6c4ec4e3388fa2c425d8c82d176138be1db83189c5b38b453286e7158138b636f8e278dda299a5f9cac70dda29b2030c06117e5315e0308c56993b018464e4c0d80c230325d8c061176131be0308c6e802701840094a0180c22802113c061044d276603089d8932b01844ca449d80c212724eac06113a9271603089c48037018400d401980c2006200ec061003937de0308df6934b01844d2473d80c21cf24b1c06112c525ae030896a902b018440a467980c219e2336c0610cd9165e030859689a70184269449580c21252155c06105551136030844c87bb01841ee405180c20142599c061166501ce03080729c4309841c44e138eca383622b86d89c0f01840328019003a006c02386d899d70cf46754e0180c217d42f880729bf70ddc6f9c16b02a1353619e8e4c912b018400e88948c83018431f86411a99379e40589c10641379603089a50e81370e03081fb10aa1b0425d8c5698e701846394d7984ee09d41844a0581d20d1450240358efe00d26b3c061003a39f24f4c061063a1b5c4f486d49ab3138469ac51b0b862dd42dc8d1982da290268ac19f1b85341603085fb0bfe01ca67ac06108862ba435e86c113e212f413a807299cb042c1904ce383de379a66fc76f102129060ca8a4099bb0c5c36d4cd98dbe29ea65bc4550ac132c66868a7c994b06e433e4b9d8ad62e7264cc7691011324e15b83fc990b01843c7878d056e13fc4b184d30fdd0426084808a9907085463d4c59847a1c1a612c8fd13121fea60dcd1919252fc6139836e974f088436a4b8f85320f540324b7b965a1f425b3c5c30b7205b40a74b4d80da184a520c0bf029d28f6030880d13d2202251cc0610032089a51acba71532174455340ff81fe03d40964a2d895e1232514ca210b8616e40b684b50c25288626a84ab0a05287625c86129433085418c4a15853a1dd2508c0610036007400c895493d3066c59949cd809e08ea4e4c04f0471270614d8064936304342b1406580c2019248ec0610c8a37dc00d8019008a010c19048dd974e1f420aec2db02b91dce11288dc8c9f141c32741c78fe2071a004c2db00111dc616a89e88c1b1dc404a87728c131824037860c82bb08940ae42418ae2090246ec7f11391193e15f864e838f0b6c0e348d9805a3a2a004c7f10011082601e8208915b0afc62c464b813a192a415c5171bf51ede4e18e7a88631cbc218457f8a2627322a9c7a71361135e3b38b7a885b1a746f243138f8e3562188c7c31acd0c2e19b830a85ef100c216412585a222b2054c6971c59029e23984d708ed028e030801b0032007448e409989c61b4a044cc4d010f018400c801d00362682042c06117e1019600d89c080c70e446bc406180c228e42948b6b146a20ac188406180c20194510406180c228540318a3d014615fc51a4063813228a42ed80a712ce2eb40448087010a018c6fe8849143a336464c40a7813228a42b685250112021c04280631bfa1ecc191831280c3029c51e80991452018438780a91442176c2b68089010e02140318dfd064e08943db8a2d024a1afc35e81df19ca10940258a1d05ee259c5c085370a0a141c46e42f78112021c04280631cb637f2054c7b7145a049460a40a781461bbc51a40a38152029c17b8d0480c7018c2a98a1480c7018c19187b7145a029c0518cdc8aa7154c51c8063065633d45084553984a018e66f8062866b0b2419783c306310c465208a3c80c728e43db8a2d024a018c188843719621eb40318311084a01945108335013228a404380850112141428d8a250b8e2e3c29b4311824a02a4051855280cb0c443db875f1459018e3db8a2d024a018c35e8b671432259c46c406380c6019417b8b4d0e8128665d68b81143210943d28335013228a405480a70afe0cbc51a82f70f2e20bc51e85db0faa14fc1bc80c5060528663db8a2d024a1af436082f703f6286451a455388ee11c42a984511a692d9e2218a20866b15ac5b38a39066a1eea5b3c099145215cc68a8a1096c3007c0fa892895c30b5c3d64a418e260182518c5130f5927760e586d6933b0b441e68318904f0b24082833306391ae608283391039155e00f80f085ef1edc516870f0e5a0bda17ec2c91252308c00f8cda85ef018451e40a58f7e2d9a030c2f700c2337c51c406185ee01842ab8a21013228a42ed87b7145a049405480a30ada27744be891317b2236405280c50a7e109423b86c10b0a0bf435c40a586461edc51680a501460c140fd8a150656209c50848d981323ab451442f785ee155c51080991452176c3e8899d0aae28841918089010e02146fe88d9142a0c9475548d991b229042948a3512ee2de44be88bf1226026451485db014e) (q (ReplayFast.packedGroup 6 0xdd414a82509f771a5c34c80429f73148400e814b0b853e4e63f8f929f6f20943674fb58ce60fe27d9c0470086159a13cc2b71c7a09e27d8ce3d06e53ebe624880a9f5b139c3bb4fab85961eb27d4c36f05160fd27d3c2b307f13e963d2831a9f430ae47d04fa38f4a320a7d0c33707e50ab61c6824b05593e7e10a829e9f3b136427387929ecf1dac4118f66895b1f242dc85bd095a0514039421d843a006a68bc7131a2e06227a6c08d011e022c7a64f9b912e21ca7cbcf97153d3e66165838b13e93cc6798801a893f088418c41e58a2a3db40f2849e977f0cec5df4f9795aa176c55c4f879f0e2b3a7cac3391bd21b3a4a2c2cf1289047e18c811f06413e4e0328a39063d34b630a8d2c9f232a3c0e38a7c817f02fc0214f8f800a2a225cbc51b172d3e365498a890bb62a12156c2ad04f1005e0218045002d37661648dd89f1709bc1d549a1830a04f2216cb631355059e0b58166830705d40c14087810e10b44d04f89816e010a7c3c5db156d077610781dc9f0b0d340944f83951e212453e4f0785aa3c1a7c0c76f042e1b6a7bfc1f706013df66f88a769ef7159408589b49ef313846a44f77821615927bac1b316293dce1bf83649ee3159405b89b49edb16e47b685c09edf0c6c18c8043043628e27b6c1991e513dae0dc8b149ed32aec52a856f15413d9e15987929ecb00640a74e438e92390a7aac19f1ea93d4e1658f529ec72a444248a7e9ec3001454a4f458bde01ca658ccb11e8a1f42658c84919613d7e3a286da987b0cc461e4f2385923c8a7aeca85154a071c5394f5b866630f27acc19b032e022c16a80c29da70a747694f57873a35b27aac093032e35242e14f37856e3cda7a9cc73060d3d462208072882b1f2458e84150b713d3e5488ad915a6047453f4ce9859e33a27a6c777010d3d2e5488f2b95b63cac535435995222b4c53f82bf0e260d627a4c2c918460c727a3c00113453d163898a8e96cb2d944d744159a9210540474f438aea3d062b18d271472042c22d80469e7f2a2c54886e9151d3cf600c80249e770b246274f398a42148c0474f37905e1e4a79ac6e915b53ca605c8f289e67357c3e94f2d9abe3cb45634f31849e0772797c3cf07a2006a796c71115a93cae3b98a7e8b7f20e43c945bb8b761e8c2df4e3f87aa38fa794c169029d3c9e0028a9298570afc61541d58db607543d64f25904a19d2791c39d1e430cbc1804f199e322a6a4fac34513e93c7e41c86749e3b1d545604e1b8d0a386a78dc2b504f13c662ed8ab49e2f066c0ca83769e2b01bc03883aa994b20e46524b1d8a462c723c2c1fb06860c222cbc8310f0a165a499c01b12653c4e1578f11877e0fea787c3f507f20ce40dd44df874e1cd43f4449f8a2a137c24f4f0d886611c425584229ceb01cc1ce8e749e1712e41ce4c518a023142784c5010cf520162c488049deb0b1c4ab4db18af636c246dc1f706110ed604188db0769358e0768d629d031a5436a4e23826a388a6fbc4590db12c363228b0c9baf34cc5af86450c8628e266ec6db1d2a2dd2586c64300c9247634a8088900b1a5467a426983320b441bb8d1504d20942401c80f1dda0c8475f89c4813f027c53146d18da219143218803100a2004403891d0f52021a403c6450c86201c1108cdd0f520b4c58686da99bb08841908edd0abe10b2403c2d50032088467248038da2190c322880302160b5400c83d31bcd200e64d86d10c8619143b78763100e37dc48e8dd704ae0092368c6d110061b3a368c01f1d9e1b441e983d51d6d1b4676782d510221b4467248039006204466f8eed1aca2c342b48e810f560114190480387a60f544018dd71d6e381c047869b19ba3bd21acc37f1be20d641b04f0785a6022a782c1050b0236342b38dbd10120f545994f019e020dda052c0a50fd60e944ec4f03820a0ce418f46f791be1bdc2d34f0185260c8201bc7bf0ed600da77fc4350a8d3bf62bb8cb69df708541904ef987a60f5400e40f18a9a27c40784ef7842a0c7a118c2af04613bae76786451dd53bd600e845b1d013bce1ea8107064138363b68e0c9de3040418f4eed821a3a0a775cecf0c86006276ecee9064233947418e951dba010a774c3d500653b964e086d69dc71a545784edf821a0f041904ecb88c20f041df8eca9dbb117c36d4edb866e39ca76bc3b706e13b565af810b1d293b4e14787929da305bc0dd4933803200744994ecf8216147c2b44ecd87820214164832f077e28e418e4ecb80363ada764c7650ece28e2762c8a710cd3afe322810d07aa02446b286d11d0215a428f808a9d7b1d8c411880e98b331641b74eb985920cc46bd4eb788be118400c80469baf087c34e801b0eda375a758c37906053abe16483311ce5271611089c50ad13aae3b489c09d4b09941284485890a13a425984229d430e7c0dd4af98f8a2be274fc17701e5089e3b58769044d3a7602884749b0728e41e9810b1382086c40880430f46360a74dc2c90662286274cc073088a151a74ac69d0d36010a749c92901e601b41004e8d975a366a745c6d504420222744c26d05753a1e11083d319be1e8436a4e8584420f4c18c4e838eda1dbc51c4e819bee14742b44e7f879a1f1c4084bf997f2196a73ec28d057511ee3ae847a9cf70ce45e14e7581d20c0a739c219063939b62ca82c9104e04147268c7f1866) (ReplayFast.packedGroup 6 0x420c81950899596421e3458706a10b1a5c34c808ca1071a5c34c808ea10336ac39e4d959b2a1fe2101c275040541fe83e86bd096201ca83ec6c104ea1af283dc3bd101941e606a82f2a0d70acc1df906a962326fc4fb8a2b1621010e02380430ad13ee63e480930122052c0458fb904a212bc7d850778562085411c4ae18d322b8214ac29506e941d63ea87d30e323c62839c73d0d7941c623a84730966140a60cc583183128b62e18a2d0b79286616883c914312fde32e8bf7179141be0fc86be98830414620506d8086011418e506b87f60fd4834c17103750a8e15187d4974b2e9464a503f89a22f72818c06f00da1d02810c06d03fa0f727d4c72f18413dbe4d3825090c30134430842e99c317740d3865884b3338412c49459686376a320c1fb0d8231bc6e18437128918fe41187c51ede18fc320903f1f513dbe3e288231edd3bde0fd8c2298870cf477b47bd8dfa3f4a2ccc50118850d461a885990f793ea63b5880a9f2b12dc2814f85856a07e44e64dcf8b2a14046e74f6fa0422032609c4fd18253d0e06b85dd0a7121963ae88649de7013c7a14d83821a360a403c3d3100d3a1e324800884d3067c1344773873e1dca680c7c91a01397e3e48b1c9c3b1dbc7434d358a0e397a672c7c51a6931de16a8ef291a70b5467243e3872a0f8a26fc82d09be258c46945979062165c63b84d2930b38744c24d8b8d2e362a7a1c58f1f093c2e0208f0a82bb1fc40ae466b8cde19aa7a0c32f1edd0ee61dc8fa899cf0b2c67343f187e23e5279cc5131e8128162898f42900f1dbc40341d58d3a0752134c09104d11dce0368a048b670b6c3b945b18b6216ca33bcf390ced09e603882789f731f247dc41e58a8a0792798c2d71e6139b61998e6c9a6b18ec69a4c85907232121a5c2bf069508c628982309f7b18dc818463f8f8a18fa103c68f040d3dce3d38fbc9e6f1cd479b4f13857e3dca0d0c6370341333634e8ccc9dfb144c77e4f05866e3c4a5dec581177937963188f049b8312f46f24ce38d32338a5dac3271b810f8e1648bb4846f0f8c11b500d905e4032812c823204940f634c903ca01317cc8044fa3877e3e8a7f6c4971fd93cee1978f3a872f1f0c1cb4c8d892e3232218c6950861018613b8060965b0afc2ed8b2d109127361a689cca0cf12c439f506585de403c45d4d8b8d7a362c2115063848e328a830c1fb1bb131be0fa8c6ea0bf26243fb505d9c3623f282dc8bb19d905a605c816901e52c9615e879d164a0c0a82cc4bd096a1e5a82bc0210a4636842e150558f8217dc24a801304ea1fa2829c005151941465d28536817709d46bc8301017603ca827c00514e141364bb87d8a0973e4456b4c6d8d3231b2824c08b011e02346634f0b808e023c7854f3d80363cf25b0c2cd16c1411e7c4897a90db00644365045903e1b3a821c1cb00893dbe1648ecd1edd3c7678e8ac8a08309b413983f893ab14542f989d49a3316e468c85c2a07f0f141e38894a07b1ce40f986c2a07707ec61e50398be6321a0a7c0930042122c0a785c2a06f12543f19014a06b1f147db503389ca1384211808ea06320946a94d598f8a13946ac4ddb8d16376a508c80d053a2842817c3c3101d40b60868a38a0570f144085029856a0fca813c3c3102140963b583c5101d2c762918b1ca04712bc2e14c87990e3ca46a050218f8a0f541e9863f11290d06411834092370c9c4c3486d8036007448d45b38b6621b2663cf65003a331a508c3d51421407e0db867aa03b0d341fd4f4580da3d12430c86111d1406e2b985711531406653b8573148938ee5388329148d385e70b8e3aa02f1e7429c501583ee3762785c50308dd08c61648d631b623c2c4fa420f841e08c2809c16f02e20c0a808c0b101b53bd665d8ef510793a8e0cf8ea2852b0a541b8500f857e255a725c24b06dd19ae33581b91c95403639a83a30fdd220600e8880a017007c07950098a2a151a7ffc3ad1ffd401e19b900599521dc400b500395120afc53b50018142027432f4fff89a60cdc6234ca985a632a2173c2e70a753fd643d8ff48e53177c39487d0996714fc29b80d7196521ee395887a9ffb023c2464ffb869a06e41fe4ff982ee0c2258ec2d916393fde6cb8a709acf00646b34ff58e4e38a27f9c86f0cba23fe47f84f0986f23fc61b4ff181f204527f7c32f059211542288ecd0ee23dba4ebc38713ad3efe28a85891f7d34de1338d369e3f15f42808f1e9fdb13346464feb89361024225848311ea23b2268c4d10816112a7f4c83918a306e46284fe787221fba7f2c82d0fdd3f8e280857d0ce93f864a8870c9fbf15d42a34fdd97ca2ae27edcecd06353f660738d409faf253c4c64aef8b1e2bba7eac0fd00852bbe28a8aee96432fa45d68df116422d1a7a2c51501de3d127e9c37f057e0d7a7e8c327065629127e7ce3d1dad3f3672187f69f970e34135836e9daf0b4476b463f8c7e32627e4c7690f253f1e3b4880e9f8b052c00d491192221fda7a2ce010a9d340629085bd0b7205142448072963b053458e89a706e2170c7008f4502f212bc3094b05876e340233bcb05011d0fbe33a83ef0ced3f0e1a28e74912b006444a4f458bd63d127e0c58119492fc65f881fe9f4f0ee47d34fbf8bd2151a7dececf1f7921b64d38e00840f0784160820710d92d360388b4c9f7b3eec2b44ce799ce))) (q (ReplayFast.packedGroup 6 0x18ec3e2896118c62be44068415055628b64118774855718ec1e7851b12c2318c57c811f0f8a0aac0a58a2d0b7a008c5a68fb898c70f44797801d0085105628d83cf0c761f1457c85cf0eea0aac0a585c3082a04345cb42ab94720aac5ba4c03827a07041b24ba38dc62b524a2c71312892e361ea8ef9003241b25c5c69d12f52d9e40c87c520f529063d685c3029a420a514c1fb06920c0250ac2191d012836124870a9343222c569812182422b0a445ca0d171a29aa1e7cc1f079d1086542856d15110f3e31d87c5084218ec04a83cf0f8a268428d8091215a40ac50a89c105223c0c4698b671a9228a44458ae6945302543e28a4104360232445c51b023e1f14514888b08e2014419b841d1b150f3e3e283cf0c76024404a8af9101a270414b90b8963b2adc3718ab895df062455c49ed87ba07e403949a18c76314a445c52108362d9a3cfca8f0dc62a3234fc3f507f638f41ce827702e20eaa33bca9d0dbe2a6a2dbc119141d0d0604b83f8823f18ec1a0811e8b6313dc3c8450384323832267c4150b8512b636f883f149d1236128812488431dac81543578b1e0d5a12cc22119fd086e1e9821b05a60c820eac33d009e41da0a4c2b11f3d04863768a68823f14543e2811f0bd218ac2c485b90242352427a8f2482433efc08fc121023e18ec28a87c50292110c0ea87c50a2a409c1648f790f5a16e42fa84ac8293048408f863b0a2a1f147a28149091a409c16487ad095a1c0412c8b690be22d9c2108da0895b1f148138515215a1db434d86cd145a290419081971ec9123628a87c5091a3d1428a87c518da12b470085f103fa41f4362869700c233a2256c5150f8a16f41c98c86891b42cc34a8c6d1a2627b484941498242047c31d85150f8a17cc5d1903907261f1428a85f31fb240e485782c91b4504860908443023e18ec28a87c502920756813825916d23de45b3414983aa17d4090843f086a047c31d85150f8a42b4813876d198e28b45208f550292359482441d5824218ec28a87c50b723de481341218c761f140ea81210be2380408f839720fa1a6428a86970f52409c6d08d1907860c846f6879e883b07e411943978d2a41f20eac3970c7614543e281d5144216dc20a857708d9105626e841b145907560ea87c504b21f1428a811f0c7607545b38b69204d075631d87c50a2a10542e183970be2075420e9057204d0756011848d1b4213740ea441d8c761f1428a84150b86288408f83970be217d47fe814f0d36114c3d688c51e16163c60644158f8a18ec8568415029200643b69026882b0e5c2db863b023e14543e28b67215e1eb46898f06872f18ec3e2812087272da40cb8810854f0d345c541218a2a39644d0411f8c76047c09084431e8a0a9c267431183ea300a153c5f313b20e5a090c11f0c7641140908ac50622140c57341218f8a047c31d8121086a10fc1538e010a86151472f8f53029a07c47d942a7887e31cc16585150f8a105415384ac862314542f98db10621048608f87c50e0238042f8839302420534855439385960e4c153c24d111504863e2811f05961c047008393054e048431d8aef0b6219dc047841d1cfe136c80a8c0c8b63007443686e900490a9e1e78e4a823f18ec3e2811f08860a9c2f984cf899e110c28a87c5204e0b441e687ad21161dd458e9084899f110c3e28d00854f14542de84cf028a0a9a281d04515b22b4c28a87c5214239fc3a2876d112a052c2de85c30b8a11e46868b37167104863e283d10296269a08fd0bf1c0218ec28a87c5023e10d42a1812105a20f343d6880d0d3e075c12690b8824314543e290a11cfe3de43b685c31f8a429a08fc11f05a20f342bb85b0823f42fc31d85150f8a163c2a68121023e409c3ba84e509b611b208fc63b0f8a0f3c81382d10536047a090c58f0be2380428a87c51cfe1db428190a507a2052c2e18a2d0836318c7d88e3d035e048413283f2a14b4284155801b214a11ba85fc5150f8a18ec2de81450b72133c1538f791cfd42f6389897f129e376a85bc6951ab92d0685b8a8c85ef0bdc5a08c8ca17729f43748a789a831a6c34e808c854f14542a382a71a81353e1498d68934314542de84ed1a8111364d0836486231f1428a85f30b722e8c0a2844d1cfe0f341888f7909da353a674cce9209133562758cd483e71a640f986be889b0da422687eca1730b446b48124a16f29ec1bf8acea16b0fdc7c583faa1671a548468d490d7a40c483f50b18dd22b1a857c69b0d3a022a856c3c519bd3df67be8a88a157039c72f4d018a2a1a5457086bd20fa1eb46e08d0105b2424a691c1af1a4542a6562871915b1429e28a89611e173c2c21a8041008e41c2785c5150a8e17c4785850308a611b2520cd19091a28b40378a40a013085c36c4e5f85963d4c1c9826706e916c628a90090a8e03c42d88e5e96570b4c59550a58032007402050458f8a18ec82250a3a11a106c8474e939d2625ea850c3cf19bd3f5e7eb870ca13f024404582d91edd427663e801a9a17342c3fa4f6f9ede0dda84dc291051a1b5284cc293052e1b5204cc4e7013125863e4814d12c2133a811c45d084525868118960a12f423c0428b330da9425614e8776a127011402386d6a123007400d80429dcb1b5c369829b0eed021e7728086a11f1b5c4e086d2a11b138426e86d2a117138457085c3029a) (q (ReplayFast.packedGroup 6 0x34941a1808d042607b439d82b90465347e07385190a9d02360478bc5097612c40464ce99d9a3ae263bc1ed011b022c34d85171a25022e045808c978b0d0c6f7839d19d1023e3d482cd059e424c21a82cf059a1ea484987ab18ee023c692873b05720b3c16687a921261eac1a1839d08a6344c36990a30efe2f12047c2cf059a1ea484987a50f560d0c33684351a4a347c39f8275011d347e3d587a918ef12c4689408f8e7e0ad4119821708a6344c369908d0eee047c247408d811e023400c4bc587fa064434f4bc1837216541534bbf954217445574b918ece1d9400c481f940215a2281c4591f02375a1eac83109a60fda19dcad91a162b6a0b3c3f707f6059c7c541078676207c5c883c3173e273c083891c8677207c5c889cf01120b5428183d5020e0cec18d481f97221a6c6a086950a061e841e1881f1015140e5df888b0432140c63b8018977f2b4c56186ed177e29a400c821918ed2efe376850314d12e464038e1c968b20945a24b338c86191422c9009003128e613282ba936b0ccc72649958f46151c2a5843f01de01ca4acc58915d124e64b28b7912ce23ec49c4955904218c440740f1804203c2499c50716f524860f1800b00ce0bb40b08e1e92170f4c1ea85030031225646f89769103285446982191dc62ccc0cd831d08be3c1a436c5fd0fd520de3fa82890ff10e6e1a68bc487331f0c1cc89d90c060e6c3f547b9897226523dac3d500310f3e25d8546869f0dd414a80a3839a367a043cb7911be347a023c8fb16f2347a00ec631079d006e1d387e880330d3c44a80171ace1bb4436804101461a5400d801d0032011c04345538e420e143e942578bc6010e38f87d080830d3c44a80170dce359a013c3b71a55005e1a788950e4a009c00b8256804f0d3c44a87250f66005e4b28b79008222040138933003a006c00c8017075a010a032c4a30c961962013ca3900ca009a020c34f112a006c00e8019008e010451c80650afa154c5aa80a30f6a1b8c01247b58a0211d2352c6950dad15e615c8d80869f160c5df801d0032006c4da851b144a011c51c85670c2a14142bc89590a52009439289330c8e1d2441b86a517821ee44908dfd069e03540e387f51216262c4898d8f0a7225542e280628b1b16343da45798af22e42299c53305e12e4628989b4921b140423747258ad6006c00e8019008e010448680a3183e225436f86e30e49243600c8065003628e400e80470ad6154c36b47258e4a21b42398475088614044ac856d1101095e191801d00360064020806504ae028c37186e70e4a2e4448642578646007400d8019008228e40328e93121a2e4401282571ce53a4e00e80191cb63d046fe4c178f46165a484cc170f4219b2021c01d003600643fc8ba10c2a242428d804286e715f422c856686db0dcc3d2836c9cbf2a942ed8adc9cb30b246e14e4b8abe06748474e0d81a614e2700c05108ed37765eb8bfb02063b22671c79d06520bba469cee308be086434a8d71142a234c84982d31aca338c8164b318ae6141c2e387b3166214e2447c3a10e5a20bc3f4475789ca11d2354c47f0eae1c1206cc517087a153c03086c2815f2eb45c085071b221f4429b826102c21294431884b00be21f447480af01b20b944478ddc815f003405786a89bbb2e0476c8c21107936f63e3907a9b4301b43074d418d3a42bc6a0808f1c0d25ee4bd80b71d2507963d081e49b17377456e4d5995521c645584c69a13631a21cac39506d9346631886749a0308546834ce99efe01ca672c1fd00e5337651a8ab1157a171c55143998f861fa43f3839912c53086160869311f9304634a8c011dc60f04599420f88a610dc238412980e6276461040df8b0a04141a6804f02520a9c06f81af19ba3044107856708a23eca608ccdd020a304266ec04f1bea013c1a68105054e06bc1078cdd19c9083e0f6820f00353396027834d020a04a4022c0df008a209a66ec30b0039335e25e860a998f40a40394239812a02441578239010a0fca46dc39d11b601ca578c69b08a62bc2631c4531e1931863d287a11af608644f44b758d2a1af25b3c4db09ce19f259bca91069629fa57cc6950f59251622482050d912146138827707f11f160fe86be8e4b007479e463f966e421a315c23d210d047e08f862b206918ee38f872110cd10563928cd6879f36f414e8808855706bc80e41978ed62cfa08fd045082a2aec08f8aa10f8a2b6415583cf19ca11e40cb8acd0c7618fc569463ba17a31820cbcc63032d0f3e22a8197882a0f3c31d8895032e2be40868b7508b218fc3ba47c5855618ec3e288511ab220644044851882a0f3c31d8895032e2be42e78775021a3afc5ba8d6518ee2142155c11f082a2a8455d863b0b3639fc75d874516ce2b642ed82ab09821da43b684e515a62b345ba8c610e261a2c082897d12fe2954489894f0e0e08f4092838b14fe035429f86dd1289321e75f8ee894831cc43c84415948218ec20a8d5907862be2520c4150c761f141e68e7f0c421da45208ae698e71a543694a418a361f1473f82d109c22902636c44b11da23d46514c63879e1f1431084610eda2dd4775831719b92d36212853e945b406c524856d149925860818eb2882b18ec1e7851b082a1f140cb880d15f228b43e286d0832f146c3e2819b032e133c5ba441580324242155c51b079e) (ReplayFast.packedGroup 6 0x2522678c5c50f3a12544d28aad153e18642b68969123e244c5ec8cf084d70af415f8a8f096e206456b883115720edc3c487c307222b4c3f6826b0e1e08f415e8fbf1c8642244a68bd90caa393452944b7876e1f0c1c8806320661fa2079c3a10e6e27640fd81b707aa30e41fe40b7857a0c0413a8d770e7e12dc05b8fb101e502de15e801f016e352c7398ae68ce30e8418085fd12c609b40fb81fd03e20ff40dc86710cce25ec6c64be787422f9c3f4817720aa276413a84bd102a3704305503580da165c4ec81f90f421afa819c4bd07ee0fd40b9827100e540ae3df8d29097a1fa27f9ca3313fe192c7f94d798f520c740eb8cda98730a3c74440ed8f7e03b46948345187235e44d24f5b81da3d6a581c5cb1605409e76583c10dae350418b89c4a047067c84b5015956e1d5455f4b6d8f522db480a501f97221b6280ec3fd07ea064404b501b84321b6280ac69b0d3a022a59ec45f16793ff61e880189fcb0dd414a8250977334544d2873917713eb600c81030acd38fe3188808912b22542d44df386ee37cc1b74c998c86326271bce3f08c2333268ac7c31c6d05060a08d1506e2066c2b3421384262d52586cb0d1f5938ce23f8e329c07380c2d34c938ce2324a7ecc60109a53f1600c8101078220725c6ce3f17193f06038806d0c1640322e7c09301221de2061c0c3011500de01b8f270b9d0bfe1e383f883b305b417f837103b2094258bcb1719290f961f290588f731ee43f34ebd8f6a20324dec10d0216088410f8f070f0f022c00c891d086e40ca368c1b910720ff235cc09120d50bf616483c306321ae4793880f1d7a1da44e082230366072c1fd8f2305fa1e1c2fd867a8d7318c481245bf832e18d21e2c2b3078a0fea0d8c1b114b60ca45218323137a16fc52e800510460f0c72687a5032e1b4435c45bf94b60edc19183290b7e290a7dfc49f0632087c12843ed8f220fb43c64fb98e3229927d9c43d0d851ffe25e80610ffd26f652d832914860c8c52d8fb31c9a1dc43d582d3137a2c4e2288b128363296c1948a43064606c441c88251f6629bc0e38a5d0b7f0b4472640fd85a20fcc2df806d04ca0db41b787c918fe39ec07e81508b7f0b4473e83188363290c0dc8a5b0b7e3ecc1fd83f71f6609bc15d8c491cfa3ee453781b110153ee67d98a69038e2974168849f0cc93ece1e183b714de071c52e45bf948606e47b58c93020a16fa649cc9312c516fe52181b91e223ecc00c84f91ed6171452d8a6d0b7e0fdc1d683c3076e29bc52e884912ee2de43fc86151f8116fe5368a4303723c447d9801909f23dac2e2837900c23ee41d683c307ae29bc2df87451a1d3ee60bc8a4303723ee41fd4fb394863dac0dc83c102023ecc1fb83fb02f23ee61378e7b07553dae2ca8f6a99270e8c6494fb383720f041ea86010e661f9c3d28c7e9e230acc78846358d9e3ef431a4773837220bc1a283a117260ff43b982b70cf2258c7c04fb18372165433f4f9f8bfa3f9257ec7bf15f93e2e22080129f030e847bcc8310fdd3dde37286c503f629aa66bc7eb19ae1fa231ac63500313da65a6847099df160c677845917fa136c8384c0b981616a2167c2cd059e022a7b2c0e906660c0a7aac695041e3e5426d8bfa9e9b038c04547c58e721f12793c6351e4d3d063df859697ef18645fb4f3d99ca0c02797c3f707fa0a3c15d4f278c6e006216cc2d90115382e271819d00312bc65788e0b1e4a0cdc764c2191af639cc0cd89e91d921a7410c86d91c2600641589077046611a410187909e4b08647578eb903363b2436c845719d13bc619e8ef09e1b008c00f90430d7d37362288af4939f007c6658dcd139d3c2e57c8f078a3e14740454cab866e2f0a584cb091ce5315e32280189607186468d47ff86e23f2c0b6807281cb03940454789872232aa20dc4b10f4a1f6c20d848f09220254011822306321ffc1db87ca88371f6c387811f0f92307c41d87891e0e12c43d287a30f42315c1ce827506061d0c35d807301c605bc63783f320da3b3420d8b029e0f00147938a9115122a1471d81229df3206c6038d8e9dd71a5463286bf0976315a774ce7d07f53b6e80981ba8ec31d841d787f69107172c4418d9a9ccf20e480f468d8d1a399a020c3c7078a010275dc5190a2e022c3d38eb388862fba74fc43508d93a6634d845f1d2b15843178e938aca392c2b04e1f9a0a3a6270ec6bf0d7a07f422280729bfb03bc2ff854a9ae311646b8851d0a3e332c0454dc38e9229626cfca530ae22a7a6b8c4590ad615942b0819d1ae23a546a04a2d945a3da26b8c56b08b23dda6b3c6951a81352e13a82009a83026484740bd8f5602f268fc7d115b933066c785d1198131de06f808e8f0b1b4c8198ee48eef1ea434d869d008a313a047c343011e0b3c63b8c4e8a471b546b88776811f023c1d083430a461e141148be7097a236c0b98b931aed148e047808d1d3e0e841a18be70f421e941148dc301e635dc8098b928a43148c290808a8177067c6a5408f9a3e20bc40c83a1011a0d0c05d808f0d2a370a047cd25086e023a05dcd7701761cfa68fc82f103212ec2588ce91a3e1ea43d59023011d347e037808d0686313c0798c77816e3b6a047c7a9059a0b3c7a6408d8686023c5e284bb096212f468f808d074231dc1804d2b95521ba4556408d811e2f1425d84bd1a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c4e58a03146e033469a8139026a041c121824506c6185c1ac43638f46098c57f856b1082210c2b08691084e112420841078e121c2c3a6874b1f35033630a8adb0f7e2b6408f8aaf1396280c51b848108fa16940668f1306c629fc1d687a50f46041c3fe880282cb120423e836308fe0ed2066c5a508fe1204121824515fe21a47198841124e0e0c06686251b1e194c0b246dd84ca190456d811f155e186c1accb0f15750996569864115b61efc56c8713023e2efc3e8897f129e25f44898aa1155e053c1a989cb140628dc3d08acd15ce1d1c36e86e50d52376c8438a6b0b4a090c123824511ca062c1ac833104c9239623e84810a0e2bfc71988e510820334217853c8c832b4c4da87f115a6190453586e5159a24ec58589bc961f1e8c3d084590afa3a52585c7a10f8a04a41d4806f0f4a0cbc7918f3b18de404c7a682d9086e1f6c5ba4a0983fa11047e149bd95b21fc43208ad314d61b94566893b029e0d4c3e590b3029e2b4c3a4871306a61e943d0832f137a0c745cf8221075a3b341e080890fee244427389890b8a16ec5d68f291d6206224dec7a108b226f436b493b9e56053a320ca09154224ec3d08b0b06621902585cacd0d162b4c3a7814f06a6272c5018a3714fe0afc5858ad91e9e1c4c1bf897d12fe25dc68b88b5129e2de412382a11bb639147e684cd1b592c2e3d087c1155e141c70b861518b615f481a8bcf025104fe084813f018528263f88ad30f461e842bb8cf515ce31e469980991dc926d6573888b12770cdc630414f829e2a442bb87a30f4233d449d499984960db20a7ca910f922abc3e38adb0f862b645698bbf1a1a25fc4bb894f16f2266461386150c322aec3e18ad90e261f1c56d87490f4a1e8c3d089470afa2b342b18561210e1b94086845508a208f45358017029e042a2c0c5811cdd2666548893b8f8e1f0c572845915a62b643898adb0e921f2455787a30f423b9404c894716062aea132c6e304c924a63718f76903f3c1c40f48c58f5e05721c9c199072520ce16790468d531a2c35447bb85a631023c3c147213d1e162b78ce08ee33c1c7b8455985923d922aac51d1d310e5616583948a330b244da44738a2e3b8216ac8c501cd03d628b82d481cf0b4c07a408b81ce022a0a1c143011504fe09f808a828f051c045410b8216022a06ec0dd01150386070808a829b053404540c18182022a16ac519011502e605c808a81eb0b5404540ab8156022a010c02101e905460108150803f007c0a8441b9a622d84164841b0c8a190c042878506361dc402885590abe022c21b8472883715545c782c9063604344e0880f044e1dc47dd8d3b00322c3c6988b6101161e142288d83086e15f4211841b0d791e1616481fb042a308c5c6831a8aab34c45b082c9044e024c04a84551ee63b3c3c3892903f6088a28fc4550b0a159a113c7ab12763c1c28f87ab0f46047c0868227079a26740e98dfb1b39089e2aa8f070a2604145b08505044e38ec5238a71150a15c406a8cf70a262a1408f8a870f4617442e38a930b2e2a22113c10d0a3e04142ae8f070a261e8c1e1881119523a0c1138aed0eee0afc3388a9d180a314c5a0477794a2193e3718a528aab15547838513020a2d843dd855d021a147428f87ab0f4629545508a7f0eee2a4432780151459193e06a811f155e314c1e18ad91952193c1928a6a8eef047c1e689991be507be0f782328ce31b8c2ffc6e714d1133e27a845508d9125607585ff16ed0b661fe8c3907ed0b5e2ed8c9484d72adc32a8a5084cb1b943208a6a83bb31bc7a68302829f07bc0ee40f382e60fe2071c2d705b102de0dc8832811f15f46194025857a099453e8c4f07420c040a780251062267c7c087a304ea03cc05b873f09763f7a012c26514fa053c15e83a10602313c0628ad3157209ac54f808f12ce2e0425b85c7155a1f043f68ad3004a2b0c57386ed18ee29a2012cad303ea07ec4ec8a6901d2038c3738051004a3d54565408f95722b4c1358a9f0ada053c15e826514fa0e8418087b3011e07f40fd8a6906561b9c5298acb1eca1ddc094408f87422b4c5618ae70dda29a406f808f18c21fb2135cab904ca29f40a78d29057a0e841808c4f15a627d40738a530ae609ac3d9832b14d207b40fd8bc5004a2b9c21f851708a62db43c2426b9572099453e83a1057a053c62780ef1a522b5c180896516f209ac5568619174239141d68b6d092a276470e4495857a133a135c7c10a2a1fb413a89d920ce133c1db8f6c829f0af41328a7d07420c04569826b029e26947bf81fd024109ae62783a1060220c43388be6829f2a7c15e826514fa313c0bb85c5018a0e84569879d157215b425b8cf7121e2e045bc88df125a053c56b811f103240ac305414f84ca29f415e8c4f07420c041358a8f02ee1714569879d187e128c0a784cf03fa07ec24a807314d22ab4249832b0c32193441b8ff2899f2b4c5618ae70dda35ec534414f857a313c0bb83a106020eb41e083bf17421fe47948019155a185428d87c1092a41540a790371412133c0fe90470ad109ae0628ad30f862f9c418881915722b5c1db826a896f1e742b6853884d71f0c2e2879d057a1e245858267025e12544d28aad153e18642d4856d1c09099656982bd057e2a3c1c883b712ba1e2409784b71062206455c8ad704d633c413283f31c9a) (ReplayFast.packedGroup 6 0x2694030827120392cfe3e38faa95e32bc456b4b3b8f56151a15dc105034e39c4185862f003109be1e183390372109c1fb826f1cfa0aec62483190f4a2cfa24ec3a105b20c02184c7c71fc9036606c81fd093a1534181843d059d036618280d9061126c607190b681b31ea406c82ce933726941d3899a88231a64208499b8c0e26944ec81fd13360c1c3d48fb3059d266e4d281fd0c0e27642a286c3207a10424b0c7c706ed24ee5eb85850206359c2b045b19e4e16c20a1c6c10d8a1e8434c86970e7a1cc41c781431fc9240660e85570ee121862eb8866896701cc68286750966151a404c0c119851d5e5d388768e97292c06a8a968e4b1a6c08545b19ffa2032278c7570ef102be2e880ae88cf310477e896100310f667f08bdc87af114474f43578c5e3bf20d3c6331361034e3e68d5f01a614a485440d38e9616c440483d91c361f342338d8b0dbe27dc5158f1d01a6259c4b6896512de21c44a18b791262213c5e48b530c32187c0d3893b13f20d5c142828117ba3fac38643578e3e357c3bd83d710de178461b41a787b238b45948d5e834b114421a835681a70f6471688091abe0cdc39287b3165212b46a880d3137a26d474d902c81a7354449d88090dbe1c845158d5f07b238b415c86e708ce1f346c5874b0b62266c38f877b0e1e024c04a84c109ee1e4427384e11dfa2cec78c8bf7034a069c06984f1122622246c784b70a7214fc6ac8ea90a0a218461980f9022513c64048d5f12fa262c83a8b5306f20eb461641a58e96202436f8f1916761c8451589f708ce1f346c585b113361c7c31d886311ce13c408881a510de24044be898b189d240648984b70a7e3aa421744f18e3e357c3bd899b10121b7c3908a2b1086240427888630e963c6423383d91e3a27dc3e68d8b0b622fe432f861f125a24ac4378bad16f2313e83a87611c412fde0d18949012e06ec2dd81551ab2210c6f18bf696530cdc2c2804f0f7607546798f07035e39bc6fa80188e4b202436f83d91c5a1d2c2d88d5f0ad615b44fc8b3b009e39c40ea8cf31bea064c39244679abe208c1ec870f1652357c62790251046202427b8041003220343d1810d08cd313e6af88230e1e3104159876b0f1d31063218c56987320e415c8b8c8e970f643a58e2c971b14043cb474b9abe14043a54b3d8bae36e2404c3d917191d2e6af82b91072328236dc4f918711b661a182b9078616fc7d182c90e9621dc18c81b31d55160e41087c706263c9c40444698c5e34ca18bcccd02160c5c34d86da87b3357c22c8ccb07b2043459e43d98f9a1c3c6af83d908d211646658f071d8e014449d835116be15a42b28b3b0c2a15ac2be85830b6242a42ed8ead12ce25bc5c08931173e195c6a884eb01aa3da21ecc45919963c1c05d8b910db202141ec881688d31c3c6af83370432384c16a8d7b1ce6066c00c8b91051e41dc80484690f2100ce3d280329873208c7e44c33823e1de427286390ad12f9e3c78dd30ef12e3638c8ac096532ca471649a990722e444d48b8c979f2e3c4a34b3d97222cf40854b8f907218bc3198b8d97220064159878e96ef2bdc2b24b0b867a2c2a57bc7a715ee3c1a585c105161239cc22f80e68b631c6455a43d78e421c6458843519e5a0c8c1a3835105920f5c63f8b910b622e7c24f83190032087c7ea869b189916c679683d7068e0d441648c7f17221c3c766881706a20f5c7668f2d068e0b2463f8b910e1e0f661f085b087af0d44164834706463cb43878519104e31c40e583d707b20c021ebc8270a3231c40e58983020a0b2458583d706012c2e7ce851e86a32c2c1a38f2d1f720d446a84b3b8e322a6a1a8c32706a242a2585c3471e5a0d445f990a8937b0efc1e08018936b0b247ed49839d9a14621a3c34712763ee4195894ba15214a4796434794da295c19590a9064a2a041a38f2c92771c64527492790720e741fb83f5036e239615b807290ef3c9c407481789ee1e323fec8230ec632fa3a6c74d032a007a3a6c0bf032a05423a5c825191d1b76231854685ff06cc17f46cb93d20c62356c1810355194e0dc8839073514d635685348c832dfc72a8cee8c6b072c0ff46259cb240ec63784118d2e022a00ec7bf0822205c00e442783720ce41fd44118f7e205c31a43b584320b5419043838572208c1e18c0906e630ec0c78ea086e70f0c19b83f4802f0ae428085790f2e1cb439a8679102a399c0db84e71d460fe414e801686c7303c39684d319a61fbc0fc896286b318cc0818372854b18542af8f5f0fe906a60c081a884cb187c0c0865882cb187c365414f98221982057cb81015e363a09ac69b0d3a3e22066cad30f42190456d80cd026a04e4281888a82731e8c3d08106826b1e8c3d08ae7020f15dc67a40cd95a6190456d87bf15b21c4c08f8aaf029e272c5018a3715422efc28387d112fe25dc4a788df019a322c0838acd0e8e421a083caa10a0e237c2d3847f08fa12042d48139026e28dc50189cb1916253c5698ad90e261e8408388451c4621cc12a8381054a1d3443b8b3b03be252c5624107946e280c4e58aa10a0e1e843498e5d1c290336569864115b61efc56c8713023e2efc3e8897711be23344bf894f12fa244c4c18aa1155e053c4e58a03146e099436e80cd0d26091c383870b0e9a16940b240cd8c2a253c56d811f155e141c56987bf15b2)) (q (ReplayFast.packedGroup 6 0x2dcc4f981888baf2eb41bf87d5001208946f884a70162097c01681e5119e2fa415f8a4b154e0ca46d985930caa212c43389651126229c65685d68483058c2078bad06fe1f546f8870f0162077c5c0859b18ae1a84362842504821c0c0048225175a37c41bf87d5094e02c412f802d03ca233c5f482bf153229246dd83290b26195431d884b12ca229c44985d796f207ac61f8c028483176c1208a4c881f2eb460f87cd02c637c4058870f03be2aec6b98aa10e0642a20b1cc1f0bae29540b18c1f06fe2eb405881df03ce2b145f482bf081e2a8419282ef018a2dba0b1cc1f0bae1b443e682db06a629ac41c833702c5175e368864917d22eb41bf87cd06a61f5415585d702ae101a2ebc83905b60c8c0b181b0880f0afc0f280b1005a2eb41bf87d51be2129c35588fd0a0a097c3248be905de14b46c38189080e27aa155c0b1175a37c412f837f0faa129c01681e5119e2fa415f88c5064e30ac17781570bae14b4155418981622eb46f8825f06fe1f54253802d03ca062443046d189f220e405881df175a0dfc6f887d50e1e17146e9878d056e139c0698e671ea21b12349c02b0bc614b43ab8866824f165409340db8372036c36842ab8b42361a0b1c2b9137a289461c40db89f2374c3ca8dd500c200d2058cbe9057e0dfc179802b1a7e07944678bad1be21f5425381630162036c425889310fa1a4c19488fd0dfa0d7c1b28185015a0aac09e4693857e307c0588bad06fe37c45f482f318ae2794387869314aa03547158aa08d27043c0188c1f15b62eb41bf87d51be2129c5f482bf05e600ac0b181e501b6210c46480b11a7e0cb42ebcbad1be2307c46782bf11fa05743de40db975a1c846f840b198ae2fa415f837f05e62eb43ea8df11a7e307c0f28721016214b428281630b8a129c062802b109621f406d83291aea2a821e3c10b01850aae6c880da834319246c34189975a0dfc3ea85d71be2129c0f288cf057e362c35588fc8063307c018816705562eb41bf8ad3104a047c31887130fb217145df85750a26158436e8d1882cf0aac4128031175a0dfc3e682db06a606241e38323064e0ca45348a53078606e4213816707ee3c1415a81a107563c9c00c887702f2136c33d43c7823e00c41bf8bad03122ab44ff89c717d22d1c1e2c1e5175a0dfc6f887d50bae1a4c31d40318556047c0f28be9175a0dfc15f8df10faa1c3c1e2803116c62d1c17781570c760f1c36d878f13de36444f5478f857e1a4c54b852d019e1d5e44b88fc8db7001c61086930a5a2a5a1e3c2ab175a37c438783c500622354203403190420b6c191832703620ae436d878f0ed600641e38030880f2eb46f885250e420dfc65687d50b8a129c32481e517d20afc5b18b4705de055c6c380c50c7639a42a588a70b161a4c00389db080e07aa349c4a703ca233c1bf82bf0d26362c47e43c5975a37c4387837f0faa1714155811f183e2fa415f8bbf15de0c8c41083c30b7e1e843d283190eae23545f48acd078a15d40d38eaa95df0bbc06289fc8eaf1d8c3ab46938d261c846bd4a2587ea3c5434f48d591aa03d2334c8210ed63c9c40686be8b1b280c4e58b00878b20845128f271ece198c334866f0a9616341e24a259042203c02086db09f20adc1ef8d050cf520363d0880c93cb3824566468186720f0c81286cf101e1e943b48f928557338c08f8c1f17d22eb41bf87cd057e37c43ea870f0b8a33744f28df915de1a043898aad05562d1c0ef8d828557047c16d8327065206c452582b9078635ac6e982ab0ed62892340c11f183e2eb41bf87d51bf2338c4f287cd19ba17145b9868106460ca452683c30afd1a061bf8bad16e626ec4f987d50bae37c425381e5119e2fa415f8b4704be219c6c588fd0d022c826bdc8cf1cd21bf46bd4d8b8b422f8c0e08f1295df0dfc5d68d8b16e6208c5774d8b823e2eb41bf882303122ab26c1ccd3155638242828eee9af7388c1b24ce38d42315a355c25f1d8a1aaa5e8c099204516361918da683cb2f4450f81e5146e1634519811d975a04720f2c1e518af2eb40698df083cb2f4450f8be9175a0dfc15f835318ae288c28a8df10faa1c3c2e28d75018a0bcc0ef86bf03ca1b1262bcbad06fe2dcc5138c5717a2287c2ba850517d20dfc15f859d0aea14141778ce3064e283c15d8a1298af2eb46f882bf11fa1a045e88a1f0e1e3052590c44316412f465d6884917a22f9660f8a3697a30afc1bf85d1180a283c51185db17ca289a355c6ab17a12dbe22185890a9a15443d385c518ae1b0a203c32506fe0afc5a381df081e164c4c38c9f16de27ac4fb86e71dce27ea202c405080d358e159883903721b441fd80611da5357e7838ec69ab30b244138c711c99354621a8c1d0a9915160fc87028a8705341ba44b7983e29bc1938ada81b315142a180d885cb0b9425b4d358742345e1648f2099c32b5c79a8ce088df03d42bb8d630e0215344f88051011601cc228846e99e32eb44eb4cef8dc62b42670cac915b62b5c37186ef15a229bc661c69515e5328663786970089323e162895696471ea415e8b2298f3127c7c94c7781c21532139c27302ea01ca25ac4fb088211da237c4b508dd31861bf82a298af1c3c3ec4c4f86de31261e583c9003130de4858eb8843b1e9c78386d30daa118410e4c33966634ca616c68b16f52fde2838e0897af) (q (ReplayFast.packedGroup 6 0x283c0868215140215c45028a1e8337015402b807500ee01e40298b110166284c36f8305145e28cc10c86611c2626f20c4c1051a9a2d44738815789c626f2050c82f02ae24c45ef80bd142e036c04d809d014215cc08d865d01aa185450f8c5313aa062205ec0b31426037c0e080b31426036c04d809d141e02f4513819b145640ec062811b17be25bc2268ead143d066e03c807700ea015c0298055094e02cc50982191d723abc0cd84071c261ba451940bd859202cc509833100f201dc03a805700a6015420780bd162215f425b810d080e18bc263c455184615840f68f06817b103c16480b314260cc40fd8b61017a308c7a4821514022e6225bc0b3142601e403b807500ae014c02a8eaf094f1b7c3db444d86621892207c5750a26069c1ab84078166101c50941c18166284c2b581c1141e15cc2b88a27143e144c0d38357080f00644de8e9a878b3964650903a873707ec69a43618166284c2b585730ada283c50f8513009e33cc0828e6f15ea06bc18584e30031036e1a280db142e0ca40abca0f01662ca450940db8166284c06d8f25145d036e0598a130646036c1b0839b14760b24513815700f201dc03a805700a601541e285db143e189436f8b10878b036c51383230166284c800892d175a1b7c3ea8a2b06f22e521cdc2b91e760e844178c4707fa0f0476843618166037c50940db81b6283c1948a1706c20d121b2c7371f010d860598a1300f201dc03a805700a6015415c883906c20d943db86df145607ec6078f2286cb1d946744361816615e450940db81b60d1651983058166284c37486e31456330c51740db864602cc50982b91072036a17ec0e7086a2cea12fc2d11c5d068619782fd02bb1a0479381b91e2102ce03a807700aa01e4029805701661edc60f86e7146d03a630c8e448167015403c805700ee014c03a80b3146e068412f80b3146e03a43d4822502ba073c118ce57086e039a0aec25f142e03a40ae8c65147610dc22180e3143e286c11881e512cd02ce29480b314661bac5158bab0c81097e16480e980aa01e402b807700a601d40748b1104be1bb451b425f80aa015c03a807700f2014c0748b110dd614a451941899446186451f40e981d211640c486950da61b5c3a28b910ec61d9c0e5825f147d0aae82081fe84bf0274050810d172e3c1c40f8b51186a288c5138a1f0c2a171c5fc418983122f92074cc1f146e1bb40748a2a84631bb451583270dde097c51940e9983e28dc0748a17064e08c451d86ef14661a541ee8cd318ca1c3c2218a1f04be259c5d681e514361f4c3e883790b8a17442ed8a23144e1f240a285011cce0dc4314902284bf3ab45138e63141e0d64120cb9117f908c660f8a3702bb1bbc519805500f2015c03b805300ea211c0d040e997ca015402b807500ee01e402981a102ba03146b8809b013a1a5477583230f661bbc4b78a3317be0f7408d80e9141d05760ae8231141e0cac6b8830706f225e43878cd301a508c61a283048383055c7368a2683431bb458841898dde28ca0aecc4b1475055e2b68573143e08c4507411d859235b205ac4c70cb102c655f856d154901ee15a8072806301cc6828bda805b0dfc15f82db175a2fa460f80310162077c03d8adb016a29bc25b800512360bbc56480c5005a21645b78aa4805b307c16d803100f62b6c05a80050c922fa41bf82bf096e0bbc0588a6f03c2394c505802d03ca2eb46f887d5094e212c49183c50bce033c34940b5823a055c112803100f602c401681e5119e2eb41bf82bf157e2dcc6f887d504be129c425889302ba02d400581c108990476018811d00f62b5c15c8c1f15b620e40c483230652296406dc65301b626f20c4c031023a01ec56b8c1f15b602c40ef8be9175a0dfc15f82ef018a0ae461c85790e1e27343ec8a590b8a03545528b6f0b122b247ba8b9102c71b7c568415b8b122c520abc031023a01ec56b8c1f15b6233c5f48bad06fe0afc3ea872702b6055c55f836106520eb43298a5882bb02c44678fd3038202d203dcc1f000e280c0b180b1119e2eb41bf8df10faa01ec0ae8fd3038202d411286fd016200b45d68df106fe1f54253825f03ca218c01882bf05b60f1447e8005197606820aec0b1005a2eb46f8837f0faa129c12f81e502c6001c03d884b119621f460f810f17d20afc0ae86ab065a0bbc47e852d202101ee60f811d15a6233c5f4837f0f9a0afc16d835302aa17840ad815715760d84191883903720eb485a400782c602c40ef8be9175a0dfc16d87d50482001c2f08157055606c415c89cc800f2eb46f8837f0faa129c058825f005a079446782bf1096219c44988a700f600241128007031202d400581c106be0d941d8813c816b02c45d68df104be0dfc3ea84a703ca00b46a24007800e2fd203dc0b1005a2eb46f8837f0faa129c12f81e51096224c431824102c6233c15f82db0c9220e40dc82ab0d56101c47e81b107360eb47e98c2b038202d42d08d87027a01ec65d424182c604744ff85b303122ab47ee811d0f9a2eb46f8837f0faa02c43248f97195a1c3c0ef87031585058e058802d023a307c0f288cf17d22eb41bf82bf02c62b4c4ff8a530b6637c43ea8189065230146d9859304be129c42588671b0e224c4538655195a07ac4b281c116f20d9461f813c82c72eb41bf8163081e002411282410bae) (ReplayFast.packedGroup 6 0x19e43f789a5056e40721eec06d148209b41ee47b599ca3c8a1e9c3d30f692316030854e88271e9c20980f4914f1814298489789761aec7914881983e2fb243ec6970d32011243cc745142a390a43bc095066e26f461848739d7635d2437c2d110de006226dc1fb0662136c64e486f87963dba435c0d30fa1150e3e486970d32150a434c823205d219e390871f0bad21963bd80cc8b9b193443045af8b5e16ac3ff85cd0c490196497806490c718144d284d30e721fa22c6c6dd0bad001e003858c815f001c7074037806e001c0574861800e00dc719484d806e001c43c484b800e2482424c037000e2d6a31dc0070c75211601b8e18908700dc77a4841800e00dc7fa4389800e0e2241ec007006e32ca41ac037000e388a23dc037000e11ea0c3c007006e061a40fc0071c411ffe01b8be2854300dc15047cd806e32ea3dec0071d211ede01b80071d851ebe01b80071b591e3e01b800711b11d9e00380371c51192e01b864a84c700dc00382628eaf00dc4c24011806e0042397c03710811c9601b80071c911bf601b88448dbb00dc41e46db806e001c57f46d1806e001c43946ab800e00dc4374693806e001c426465d806e001c4344083806e001c0414653800e212a320c00710d5017e003805e8c4b001c43345e7800e210a2ebc00710c5082600382088b6f001c01b88648b6700dc0038c8a8b6334142c489948b431a6c34e8108893b32e47c44363837216141b18b14888f0b3c2d041dd904632640ee4271888e080200dc3a1093a3cbc13887a500351686022830285170a2c51c41218f5e222c0904065806e20dc0af80648b27141c2e3856d19ed0576412815c84e30ff41388f2e86c714046528d6306c318bc319801883bb409400c4039859e077201bc3610072144c01b89fb0d2a041a1b0c9f7183e280c1b086ed13bd00e601c89df06c300dc4fd823188b20cdc5798b0919961c9208bc2b906c5027634a8219180230447788b908073307c50186ed13ee1bbc4ff836113d608c44ed857100721eca01dc2b712c500e601b89fb0d2a3ea460f8a030ae200e401d896f17be045c04e80c513c60b247ab4231806e27ec1128c1f14061bb44fb86ef13fe046434a84a705a608c2294cf0d0dad129e63f846597223a2a08cc69502310d8601b89fb0d2a307c501832b064e276c4f1811985923ea48108fc2813b307c5018039007615c42a4409b88b21a545fe876d0dae3afc847403f88b22bdc4a34037806e02745b54037940602741b08a0b08ca00dc4ed803d86721a041e18c411c9a1e940cb403794060d84505846502320f0c04d89e70c62409404e868b007a00fc0b38955006e00643a28a0703661b2449f802d13c630ec0d041198dce04644ef41678c863f1a08cc36114160f0c4f98573013a1194253810f007200ec1c183370572278c35c83fb1882068c6298dbd0232281c4f38167110d129e08783290656278c4ef86d907050d861b085291e0e129c2c1c33d0f7514a61b0858515ea114422a80e70dce277c4de8d4c86c30d84253c6e713bd0d864ed84a713c61b7c1b089f70ad615cc2b889f313d6144c06d835719ea069c6a886990032042c1854361807a00fc1b0883e894f1b8c4ff852d094d103e0fd8528813b02744f1840f14061b8c37386df13fe277c4fb852d83f60d0c03b8529873a136e3978dc4896f1a5c69d44a78dbe27da04ec40f1406027450586e3104627fa04ec40f140600f401f809d06460ca44ed8c6713ce129c503802d127e2f72253c40f094e280a0c4ccd10312114407344a7905e119637189fe813b00f401f846513fe20e44f98361081e280c36f89f70caa1ecc75689db0ad61b9c4f589df0a2633d422181a50139119620786e314050d861b0896c881f30644ef88350dca27fa203c70303f226921b0c94317b90d16361833f8f4e1a6434b8c7686271a5422c8bfb0dae11b463281cb09b63c1c74943058592086475c83311d5e27a409a830285ff1af457340b390920dfc4be88bf20f100a60038029124a0132003c0b31426001c51b833f000e2dfc51b41e59e0e070622c893a833706dc0ad40358e8a1e0401a867f0c2a15ac5b887f481b715dc2218ebb13e102f63d38f0d1e0d02de27c8dd50ce902862808d571e4e15e461c82b90ed200640d982ff00c219ea04ec69918ed026e3e388210b060c4c3b485b080f33aec574407783f60c043d48c45059d005e61c80170e66134a03ac7ff0fd1015e2e289fc80ab11942b4405383720cdc2ca8bc1009e36dc7c28101096a01cc0ba81770472006427a8df5016d001e0038a2706c202cc5098337017a285c06d809b013a015451d80530f66286c4b78bc318ce2f7c07c85b680ab001c51380db0f6625bc050834480a7036c0f28b88800f01d403b805500f2014c02b819b0166284c19b88810f6e02f450b80db060a28ec20781c1080e1e941688015143628fc0038b88880f02cc5098ca91e0e0c6c18c810b021a0854500801908b637220e0c07500ee015403c805300ae066c0598a13066e22043db83051476103c20381c0881f02f450b83ad076e0f0c50d8a3f000e26245a94305833602cc509830514661cb461c419b80f201dc03a805700a60154588819b0166284c36f82d5145d101e07387ab017a15ac6e6856b141e15c450f80f1886a03c20e0c0b31426353418d83191952)))) (q (q (ReplayFast.packedGroup 6 0xae453083df07b60f8460f8aaf0aae29d433e867b0ad6324c5588e5b12ce00b41db8a868fb73ea41ce4405880a2aa23e7cc1f155e1b9c3768aab01ca2aa23c7c2b906860fd22f1c77b183e2abc2f18d2a8d4b20945a28fbd0d4a38fa39bc8250f4a23645a28fbd0d4b1db400c45e3983e2abc3778a6100ef0d0c03b458b90622d2446a827510290d96039896306c9155e60f8aaf0db22aac26a86d90a772aac60f8aaf0dbe2aa4373852d14c114d660f86e3155d103e19782c9137a0fcc76d818f13690bae1758aa9081e135e60f8aaf072b1bb453042eb983e2abc2078a610656292c1ca8a61183e0bac5574447888e10ec22bcd59020a260c28c8ecb1e0e37842b4440f872a115c55481fb1bb20b2460f8aaf029e103c55584d58dc62ab222bc395183e2abc35086df1a563c9455544058dbe2aaa1e5c9491f410e561ca8a748577162c28982ba872b307c557832914960c9c5308c1f155e2c2c55586e316522ab21c4ccc315550bae37786e7155a0464555416182c20e22171c9e706dd09ce4b3802d150e2eb44eb852505c60bac13985e3144a21741ca83979b2e292a1cac9b7183e2abc4b38bad13ae189447382eb05c625bc5ef8b81072a14ec2028534872b00b4543878f14c201343f98caa84e7259c5d689d717d22e044db87d10a7214fc4148509094a2802107c967005a2a1c5f48b810a4a083c3e78d970e96405c178422d8d1e1bf2107c96717d22eb429287d505ea28d40628bbd0e9505be568811f155504a622c80ef9e0e15a2072c0ef125e110c34a8397182a09cc6e0887302523e241da851301de09cc09480e5136205bc84a8a1482df03bc22b8ee28253110c077827318ca114c107822d0d4903960778695182a110c1cb82731b8221cc4978513061a039434a816f061a2f442898cf50b1e110c0778d25182a0e5c1398dc110e613b483f81290b76242c3e5416f81de0b541ca80ef0d2a3054221839704e63704439892f0a260f2c072c06f206203943e0816f1a250f2e34a851319ea163c22180ef1a4a30541cb82731b8221cc5c283b4872b1a54518427384e60c3634a80ef0a260b543d642738d2a3054077873d0a2624bc3d284d7035a09cc22980e5027d09ce077844318ca1a5460a8c730d4a1e046e541ad972224720b7d08d091d03be34a8c1502de1cf4289844305a609cc0d6876304b2395c6398c4d003203bc229813e85a70b241698e5684e71a5460a816f0e7a1cb42898443072e28cc3d681ad1cae03bc7a2854f0f9605b41398395061a0f2c5c88e8084e7426412841ad8d2a30540b7873d0a26110c10f8c7d1d02384c00c89bd035a1dfc3c18183118a0fe20b7c6950a2633d42c7805108860e5c6328c15041e135439b89d9134a153c072827302de073c6d18b2b139e1f6c84d83bf07f1135651b8556841f144c40284430d2a30541078d1309aa3e5251bc44318ca07d428983970d2a30546e090310a9e41fc689808a8aaf1a542898cf50b1e110c1cb8c151cae3704818855694671a543658443072e319434a8c150432087c31a80f51a7a33d42c78051146603bc0458c6300e528ce4628228945f1a5422c8f07021a042c21b90a3084528ae1a18e58925f1a64759454b81ea151c2a5843f01ca01ca40fc96f12620994251884c80cb2f6413280648eaf0ae41fa8b931ad606445c8459d8b3a0a8a250c73d13c5057e497897d1316057c32b87d10faa1d5c250881e93c7163c4f1448588b61212513cbf71541289651285d50ba226cc2f34a25936e2a5c2f185e68a6b15c406a832917d22e0429c85e30a760b8c47e8535085d1b662be8459199615547838f7a83431b640d048d98f4a38fa2a1c6990f5225d40ff854311b1288e22185890a0201e423b81f900a115464ec80eb0aa101e622185890a02341403c8e00943f2b3c55b8dff1b35286e2c18f0684cb25bc498896516f2099250bc32f09fe13e44de892694273cdc4b14a0f923e23ec4898bd9125a2cc2505c839057242046b540438bbe010a503c8371099281634e869b008a2e2a010c0211fa9280e46f8968940324ec21749ff8d162e92403c807188127f630c8b7911be1fe441b884f0b520614426413b815a056409d49fb81aa00da4fbc98913e72eb443546f58dea1fd203bc0771a4a11041ce46238e0a1c1c23f848108fa0914123824313e6255c48786230bce174c70646238f5e1b6c3118c2493e70b1c1ad872f0ff6188c36d49ef890211f4121858c91ff2fac35588fe810b138c18e819f010927ae81d8cda8a3b072c11143d18f8e02441e88f6e859b1a5c28e8b3e83930b340e449e980e60e740bb8228916322c436d49e782d61d32067c0cf01ae16324f2cd3308b218f46a049e388860cfc60a49df8f4e152a48dc4fd08ed0cf619e8fd50639214622b84f708e91cfe34c869512350fc64ba8bf082e720643df87eb0fd20f0c40c817312c621443338c5282e7206481984bd0f7e0fc456289d90e7205cc1fc83371f5d0fc63508d770e7e0fc442843a982ee0ea418145578aae153a4edc4d31ef127562698f1a933f2fec6998b5f0eca392a4cac5b10e6a3e7a4c2c2450486218249dc05f11d12496073810b19b5248e47985d692431d7c203c0db13b2101a48dc6971faa35e246cc0711b4107b60f68c3c820f144c08348d58742267a2a8c5510a9a269481e80f49197) (q (ReplayFast.packedGroup 6 0x29d460f8aaf05d60e8c10787b312ce00b4543806b07b50e8e1ea83a315650f5601a839507c206740be8615183e2ac417580f3155602ec53a8aa7155e26dc20283d51d5a14d454b87cf14c110164b38965175a2de42db87f487c300d40798aab0746191c23084e707c2101455443e1806a0e8c32384e701e62aac04a891c874703cc5558c410ede2ff40798aab18821dbc60f8aaf15521bb453082170aad0e560798aab07460e541f0819f11a6135a29ac56b08b22dda26bc3a3072a0f840cc80f31556135405d8035000a257454343e181e62aac1d184d5006a191c2308d66872b03cc55583a309aa307c557803515520f84556882f09ae191c1ca82b91ba9135e41783a3033e064c26b82b9066e0fea26acb5718810e8e60f8aaf017603cc5558273006a14d45308005150e0edc168878912ea0e8c4238e78874703cc5558c1f155e09cc1d18ab3041e135461487b28a770fdc1f9882f051514d6079823115550e8e30a83a309ab03cc55580bb14ea307c5578323064e0ca45308a4b043204143dd8f031e0e3b2c2b443a381e62aac30a8d33183e2abc05d80f31556185401a827309aa14d455488d314c2001454383a30b0d14d660f8aaf01e62aac376823114c1135660f8aaf017603cc555820f0f6625945bc8ab3006a0eb43fb8745137a11841db901b000a2a1a139c7bf10322d5c5ff8ebc841f00d45538c1f155e15b46998a9681e703cc1db8c1f155e13541078ab104e603cc01a83a39f8220bc1c887c319ae018c4d68fa703b109ce1078ab101e61f0c3368535155903ce0798aa9183e1b7c55740f381e6083c5588819183e2abc37186e7155a298439682b9198a304c26940f384e6083c55880bb150e1b1c60f8aaf006a00143718aad105e1cb415c8fc11ad62f9c609829d09a601cc07987ee872f1efc40c8863014909ce543820f156202ec01a82730ebd02963df8819014909ce4d2840707461ce457e8004841f02ec53a8035154e307c55782eb041e2a1c15f802d06fe032c4b38a9707aa0e5c2b586df0b8a144c2ce8aa8841f083c54b8273072f307c55786df0ebe2aa2139c273072e0f52139c20f152e307c55780350b8a09cc4b38bad0faa0de430a8535155a0edc73886e714c23e84655818f012d09ce1398ab306a600d455383b705a214ec4b28b790ff20e5c2f1c837103d0e5e01a8aa7183e2abc2b983968a77307c01a80bb14ea2a9c55786551c9e292a139c53507be2ab2107cc1f155e00d455380bb14ea0bac75689670bb62eb42b687d10faa0e14139820e87bf1f1c0cb420f983e2abc1758035154e3ab42b680bb041e29d20eec721070225e20cbc82303ba065c62041dd9046354c0ee438983ea319205dc38901760f7c29d832f08c2117c10f82211d6e04244da43df8712307c5578aad07be086434841ad8d72310205dcc1f155e02ec555853b09a902ee1c48c1f155e332c10c85e304423c1c5308aad0dda2aa40d68a2f01762e7a1c4c2c907121e5476f8aad137a14ec230901e87131dec1c44795865e0b2418c43d5983e2abc17587b285130a241ea401f82d6007a1e8c19907a11e0e64380188b03286c2c04781821a15a22a5c0f51dfe152a3a5c2d1189e1cce4f383768cdf21c43864557983e2abc36f8df71555101660f8aaf0dda1b7c530901b15550e265568c1f155e1b8c6958aab0d2a2d52147c33905a231e201ac035155a307c55786ef0dc634ac1c48a60806b0a3c41c85570f0219fc558866f0b8a00d4202867a806b0a3c01a8ab30ed63c9a01ac28f0aae19fc558866f0b8a0bac41c8c1f155e101401a467f8f021e0c41c87330cf2134c30181b707f219ec14e819f09ce0062337c2eb051e155c3c087830e1e20e460f8aaf0fa225f45ec87b30ad6101433f8b670cfa018475183f9053a0062202c557051e307c55781b703661cf45c884048aaf20e4147855714ea307c5578c3914c20c9c33785c50dce1f3c5558a97172206cc3ca87f318a22e743a58cf68fe7307c5578c3914c21b9c5c78aaa8f2b14145e7466f8a0220e47d88a4b1872298414787450aae29d460f8aaf0dce1f3c5558a970ec62e442b88ab3036619ec696883e87db0ae4607428f851e217455683ed0cde282c5308c1f155e1b9c74743d585020f52337c79515510fb642e8aad0a020fb455882eb10ba2ab441c8c1f155e155c53a866f0e1e01843ca8aa90e7a06dc1c7867f150e15ac4cb479590ba2ab43ca857914c11e5660f86ed155d19be42e8aad10721e321f6c85d155a0fb4554872d19090fb6147885d155a1e5441c83ed0fe63214337878b07f11fce1f6885d155a20e41478c1f155e284c3f78679036e0fe415c839487db217455684d309fe1ccc1f6479590721e54269860109fe1ccc33d83eb0f251e5641c8709190a19e43c58daa8e1320e450987ef1cce19e2348c6e315550f863bd83e089332ed43e643d58e0e1c243488499099a248c241407b9062134c1ea83f5036e01ea147c28f10ba1fca147c805183e2abc1478794900b307c55788390f2b2014556428f851e1e5242ecc1f155e1dec402c6e315562ff469547f38a022ab2147cc1f155e0a3c2808aad0fe61b8c5558a1507bd1fce147850107c3307c6958aae851f307c557828f1a560a3c55683df183e2abc3718a1515550f7e60f8aaf155a0f6e3778a60851f0f6c147836087b7) (ReplayFast.packedGroup 6 0x1eee4fc81468f0f2bac0e6476995da06620d8c1b1049d1d365c8874c8b7716ec01a45c38b8600d23a6c2191d0230043a5c7a91d9117263d4869d04421a6c2e447398d2e1a64085473384361b360b586518dca093a31fc105188517fe15987908b93042c19045af8f661b7c13590188b230c641978337000914d660f8ca6891f307c513448d983e26820b9cc1f02e511ae60f8864882f307c6704007983e001a17fcc1f05fd0fa660f8590819b307c0664025983e00921e6cc1f12510cee60f833a8727307c5164369983e2cda17ccc1f11150b8e60f8ae4859b307c79f4297983e3d8a149cc1f1e9509a660f8c5a849f307c535424b983e2aea111cc1f1395086e60f8ad283af307c41d41d3983e2b620e6cc1f1541066660f8a7e832b307c52a416b983e2b320a3cc1f1589049660f8ae6823f0c2c1df8b9f000903ae54085cb14ed03062bd80eb105502fe00f83cd05a21f1c08f80bf01220304190821b052608841b78377101205ac0a840c1817e025400f83cd05a21f1c08f874b0526093c76e80c11a0238b2060cc1f003e02fc08f87c7012a0f343a5824f05260b4476e8e1b052e39fc318823d006a2b648548acd1576366c4bf894f0e0e1d1c6848ad2817f02fc6208dbc817f0b4408f83cd017e1f1c0608535133a2f2c168811f079a02fc3e380c10a6a092c0ed87ad0ca207340ca8f31024a157473f4125983e007c3b489a081833dbc16682e2817f32ac16883cd06421f1c05f87ad03ae088c3668c411cfd02fe60f801f017e38b45628acd0dc229aa05fc3cd1aca3c1a02ac4fb08e1007e1e682d10f8e02fc190801f1b3a04945ea82931b7e028c02a82230d2a357436184170181015605f8caa803f0b441e680bf06421f1c00f81d305260da47b7401f85a20f3405f831b06421f1c02a814704ee1d0425d801f1aca08641348c64803f047c3e382d1079a01541bb8393003e05ac0a880c10f5a0f3402a80bf1bda0be20a3c0bf1956015416883cd0f8e0ddc05f831b06420fa40a383930331051e16883cd017e0c841f487c706ee359434a82210d7a006421b814687d30f3416887c7023e024c04a801f04461db434a80991cfd0be616883cd0f8e0ddc190811f07d2007c17c80950c42088a1f4c2d10f8e0e4c6438b1e85f30b441e6831b0f8e06661f48de680ab0b441e687c706ee05ac05f83210e7a32ac17c81991882072c36280bd00a90be63e380bf195605ac39e82d1079a0c6c190821b05360a3478382690f221b1423584630ac909a617c83f083331f1c111876318e639fc27182691c0d015602a8562817f0f3416887c7023e02fc399836e817f06641e682d10f8e047c1668297052632fc05f8d6906e102fe08f87c705a20f340cc82cd052e39fc04a80bf0e9a1a5c037848f0aba157c6e342cd9ede0944036874c83330f3416887c7023e092c127819884973c5c00f41998f8e08f40cc8f271f6d0666168811f079a14d44ce83230d3206643e38c411cfe36f43a2824b021a041400c87691a0e0b345188c1f145a047c51a87b312ce2eb468683098bfe2b2a166cc1f1bf22b345698d0d0e2618fa125c7c71d0606545e54199879a0b443e3811f03321ce473f824b003e093c620424b85a20f34125832106361ce465f87c7059a0a4c2e442cd8e72066416883cd049624742d7424b879a0b443e3811f091a1ce473f83cd05a21f1c08f80950e960a4c125899d06461e1c18480bf0e9a01bc2478c1f15b2047c01a8631059a157c0828abd150202a452b8aa301aa164a3c3c2d10e7232fc08f87c7079a02546a7874a8e7306641e682d10f8e1ce43c387bb1ede0a5c4b047bb823e1d34036816b1ade04923c3cc1f15b20f34168832113821da43b6876b97462b3a39cc199079a0b443e3811f003e074c39c8320803f0dbc00f83768e7306647418acf052e00643b48691983e2e8c56c465185a2047c1e68535066e26721e8c2c308f906661e682d10f8e047c0498091033206740ca8e7f142221bc1b885351ad106661e682d10f8e0c841e88e7f04d206640e9896087a3307c16883cd06422b643e383d10f0e08446b28e5114d90f4616883cd0636024404987c700461a5c1e88a11086e1af46df85c987d20dba2d7c3211956088a2d5c95502ce1dac00c44d58ec630043d08e3e84e71354139413d80fe04f22cec11f006916362d785c90b55161e38389850e0915663d48a048aaf22c412443cf897a0f3a246cf6f0e9a01b40b5848c8a6b1f1c0e98d9d13ce2582277cc1f1521135e60f8ada88fb120423e858c87c326942a5431d85920c7467d8cda841b179c6f141c5841a07140078ca280270ccc16480130ab23cf21edc5770ca10f5634c869510fa3f5419989ea8747115400c43958022227a175c42516e9083e34b8fb281e713bc2eb40bb85861bf201ac035154e307c55780bb14ea03cc555839515620bac1d1820f0f66259c5d6802d07aa2acc6b08b4f155a1c4c46e80e51a550f561ca8ab1017629d460f8aaf05d603cc55583a3041e1ecc4b3802d150e25945bc83d5155a0f6c3ae87f7075a01ac53086ed15521a54232810d1aca04a21edc035154e307c1ca8ab1155e0bac0798aab0746083c3d98967175a02ec53a8dbb136e010c2a9805f120a0f542f3896f126225945bc83db00fe187c6da43db880a187436d43d581e62aac1ca8ab10176))) (q (ReplayFast.packedGroup 6 0x1d1438e871b0e22092c111870f119205fc4178859049e079c57d85e70db605f440b8bfb137a172400c45dd894206520bfc75d0eb6088c45d88c3119a24c41af836706f20df42f3882f0db61fbc0bf85c5041a196a09ec5cd09ae1c7438d8685044623244c289930a1614242ee87fb03c6262c4c488bf119e21c457d836700be194c47c8893027a328a4c9c4d70d0a30924c2c24b094206544dc8993121d232638e824b04461c3c1d783b112c2141c2e384a1032a23244dc88611c0523262e385071192247c3264961905e242a4a2c10d18691be619183251c9a06522e6c4d70e3a1a1412582230e1e1be441785cd12171f043f487e70bee134a464c0d7122622fc29e86b515f51776292824b044630943fd87cd1316175c48988bf0bba2bec35a81e7107a093c585839290b320bc6b5456f8d42252c111824b0d0a1c740d684d704b21c3c38d8929027e14d42e687c102d61d5c0cc856f184a242c48e4835864a06522b7c22304961a1438e85cd0e361c3c284883500560a843e688c90bae1774370824f12161fec4c58913117e2bec42c86b5065a15bc29f4835906a2476370824e906b091c417890b0ff626244678834921720bc3e08fff0bee1f9a41ac7c106be0de43f4478584460a843e688c90bae1e1419688588eaf20bc5a445cd8a0e171c45a8c25123e0ebc1d885cd0b4d04fe350852509ae1a14111879d057e06643ab8535105e0e8408e832f1a6a2d243f782690f8217140bb8609027e01c44c487fb075a1e546238b5c8eaf1a8415f81990a4a114e41783a1023a34d45a487ef0eae1f040bb860900e22d7410088272015096635089291296114c12c47838cda181e3d0899e88a7073433687a1133e073212cc6a1129624a40e681ad0e1e114c12c882f0fde269415b860701222f9a303cefd105e1fbc4d282b70c0e26f478746d39f460062229c6a1129624a40e6866d0f8220bc0d6870f08a61fbc4d282b71f3a3a8c30844538d42252c0e68259914e134a0d6c6a112962554494413f91f604fc24085a6827f23ec47e8969058a20d2084c8610e19025601e8869065e208c0d081ac81131e0c3df87a10112024c04a876d123a242a044c83b0f061e843df813f1e5a1d8c67f86d304b2022410f8453021104fe3c187a30f421c3c41d89450ede00645ba843708821afc0fa813e928b20ec3c187a10f461b4c4a28ba7003125163878b751d02114c22086bf043e04fe0fe80731e9a04fa18bc3d30eda201c2308e37062e03ba494c21b0e22051a3c1c3c30f05242e5e68f2c8ab31a7434d82c906663f5473985588f0720ec1648621900e18844088cdf0f0504260848c088e631c4c10d44a188b2332c6af44958d2a11644ee8f0a80f301e424a84a080f3288c03c87310e0520ee4a28929107629f44858823078606640cb803d0f4a20143d9832306361ae481649458b3a24a441d8a7d1216208c1e18a7712ce25b44b78bad128624c44b08a8101d6366c5b9886b0e1e0de40cb803d0f461e944018a7b0d1625144028615130925160cb87a30786409443480190e8a043401989450ad126160cb87a110460f0c32b865909d6068c7b38fa107f2006415b80330c6a1afa4b0c83b14fa25563df8196925320941e189290e6e1a943d1880292531da4491c5bf0f46248c31b810d1731248e41283c30b5520ee3bd883b0ef6026c3b4490b8786208c0b3490585b60ca4404802d14ad239e3d287a3020a2bd40428e6e91ab1e8c2b58af50ac218bc1c9488b857e41922acc6950ab11b2e34e821f0d95085e10b901e898f15f41b084c700310a6641382990a3116060ea845786c21602011c02308ad000e160800281fb0edc07e47e18bfa1f820bcc06d02f1212e3d488d487ab1a5c1ea47cb9032222a307c7c31771166e2cd860e8c8f166c3e546118b36191a305c59b0c2118262cd860a82a3166c0a845c18b361822248c59b0921054e2cd8152806b170401a45b98b7200d22dec5bd006905360a680348917122c01a45f18be200d22fac5f5006917e62fc8034828b051401a414b829600d22dac5b5006917ce2f980348913122401a45f78bee00d231ec63d006918b631680348c5318a401a46278c4e00d22f7c5ef006917b62f680348bd717ac01a45e98bd200d231cc6390069121e24380348a43148401a451b8a3600d228ac51500691f063e080348f931f2401a44578666115a001c00310951d5e1a1875681fb0ce407e48418e52210246ec9e51cc11f863f08bd681670afc05945178a2e35420ecc3391f8905e60bc81d89007201c40148db87a6379a018c5890061033e03889d4805700ac067433d81ce0cf209fc0e7027d23661998d5884df2094137426b84d605aa1c1c1a10705212634e8f0c805f00bc42448d58d2a2e2a462c79f09dd211601788448d030efc64143d5859e0f52147c9bd051d1506411868081b3150406c403d904600f2458c8230141068641081a088cf144c23343d78aee0f5a44fc32f1369205e3b2881691170e84815487d80c240ca24ac58f0929133e2be84ce90e70a6c58640179062005a076c81901d916fe41185be90cb0d0c46d43db8d322fba1e2c51307b50d261a483c490c71d8c74042138d3a084a42ecd9f043520ee85d819890572c741254421884213ba404ce3b09dd201680c8198813f027c12547f397e6074a3e7cdeb09ad) (q (ReplayFast.packedGroup 6 0x51c10283210e721eb2103c16b1792263c498898910e2262c4a0868b0a6a088c387873317ba081c2628657035b17142ed81ad03a5081e22588ed11e223d43498ca302ca096c3de4011839a142428584ef0496088c30f861d0412004442686d116a623bc4c58941207d00460e6850b0446092c30e85090c3e082428387c91b2e065416883b704f600440f0c23d05021e241b781d306f2176c68740118c2a141c3e485090a161414345822303c22f7449f88710e1a328c23c88f90b8600440a581bd0032053422a86971b8d078630a85070f921424285850505a2088c22484d11ee623b47d5872f0332081c37c81e120b509a63458b59116a185430c861f0c3a25344c587c90a362d4c42682810e1a11e45a185b90b8a414206cc26911221f02055c7f1027a051c3878005065e02ac3d087a70d320b1a055c32f0d7a110421b839d00721ed2053c13d028e1c3c20381d30e62029c27780e5182a05ac0e980ab0a5a0664016898916a60eb439c8dec81571fc400287a90f4e1e8406c82c4814f04f40a380e5080e074c398813d028e00d412585350a861f240e9870f0156278c2218c150e0615dc1e28051014e1ea434c841102ab31241f840ab82d61a2c1a9852504461c3c2968199087a038c0aa85b701560534205898b13120f6445a440b8f9214543fa8b530c2a0eb42de83710be238f21ecc68b0e3e1c845d688711b76219c32988af0a22103420583d88b6f1a646ad415583321c7c390852504461c3c49f8bad1c1236ec0aa88670016003c4504155928626343fa861f109e2d4c49f88710d160d4c0aa8557081a1c320aac7c90a2a1a2c1a98223127e250c5d68871131a1fd45a9884f0c2a187c2ab870d194611e447c85b900be05546dd81988aaf0a042ab454382d6074c0a3824b0e1e172c6c48989175a1f5470483790a0a16dc2218c150e0615dc22385430a8d16de0b58d8913122eb43898147044614b40cc8dbb0c76241c11286f2887b1a5c21e86bc880f04f40a3870f0b6e0e443078adf105e039420387328b6f16dc09e875f028d16de277813d028e266c3f88407000914a634a906e896f14ec2de446f8bf21722223c5130aee110c380831113e2266c23780710b3510c67838e6e88271a540f284590a510dde0a6837684f3146c57c420f817e13ba08cc7170e2a175a01ac13d028e1c3c01a820f09de0afc0cc83d504f2074c398885506721464413811918de31c213cc4ef057e06641ea8339057a0e8469a8013145207d422340238876008a107cd97006905562f885f500e607f413c824d1ea6083c04540cda016072201ac13d028e1c3c06681d30e62055401a832f086203645b084b70a5a0b1a06cc32f089a03642098311058d10c619782bd0e1e10c43d384b71bde03d43a887b4896f2d8478344318e1e0af4197852d058a2d84163cd3d096e2492162c32f1bde1ed422280a38a9e104460a403582aa03340e987310f360af409e81470496066415f84ef017e0edc26b80a3058e0b142e585db039a145429d8fcf006a0ddc2de843108f208f430a816b0a6a3f5c5e442c78ad625cc1c942c5814603340cc82bf09de02fc26b83b702aa074c39881950f3a04f40a3824b058a0b1c64a81cd0a2a14ec76b8fcf0b7a0de421886150a6a342a29dc5150de10b1e15f84ef0f360af41258223121e2e044898b79166a24b44be81650faa16dc1bc87f506de185411e851b0e1a11e42dc40a3819a066415f84ef017e135c1db815503a606543ce82bd027a051c12582230e1e171416381cd07260b5c4878b8112262de4496897d094605943ea89d706f2219c76b836f0d5605b413d8613014612e436242c783320afc27783b7057a1c3c60a87030d321ce46f683f084cf0edc2f885f51c7a3f3c039836f04ce0934107814c858b135c16182c1057e074c390879d04461864162847d0b4e23ec496898902ca128c50387f882ab1e8406681d30e6204f40a382c703321f6c0aa42c78f42074c39081950f3a04f40a3824b04461c3c15f82c1058613bc05f87c909ae172c30c82c508fa169c48f8913192a30540e642c583a61e7459e838712ee1bdc19d4155827a051c15e832f060207d408e80cd03a61cc4111865b09de0b1c162853b02aa3d3443383ff0db914ee3d0853a8cb71e841f1853b9f521ed2066c13d028e1c3c29d84ef057e06641d0865b0e221fbc41780cc8e231e8469a81fd065e27a425c86bc8cb714ec27782bf03322d2c26b832f07420af412587570fda22042e2899b075207341c987b5164a17dc4878619176d14ee0ca82bd04961f0c1c883b712ba1fb43f4836f025e05b44a485c5103220bc26b88810e22196c2fb8cc70a75196e3e183910fd2206426b87ed12ba05b409782bd076e0dbc1978337033225d432d824d029a1a5c21b86c28e231e7430c8c0b0fe916d60a685b50d2e1eb232dc5c50f3a269403981cd0bee325430c85cd9406243a09ec70f0d42252c494813d09de1f0c4178da487730edc1b7825f07720fd46ce8ea48b9317dc039456f8ad639ba23dc24b0c3222421b3c4a10725096623d87f6835b20bc7f3413d8d4206b426b89291296092c387813d0c3225820bfc3670e1a04bc23c85c2827f09141238006827b1c3c38d871d0d42252c49481ad04b204fc292856f027a114c0cc417d8c7a18e400c413d89ae173409e875d0eb6) (ReplayFast.packedGroup 6 0x426387803312521cc4006857d037a093c4de81d302fe135c440821b0e2e088c0b5868b1062165c48583990f46322428384ef0ac2065430a836104f6081c3ca8199057e04cc61288a306fa0d541d8894f0211081e2be85970f4615841b085650f4a20c4187828d040e19ac1fd42078d0e0c64492828d0876134c1fa41f9a05a0c6a0dec5b71e0e159439c8d85021505fe1e98c5c82b31f240a685bc82770e9c2d84137976213ba056cc8f10850286038806d0c1500ce056800d107204dc78480a10e1e003441c81370fde252c05681b3135200ca09bc0a1001a1c3c09d8963056e20e43cb8dd30ce604da09dc00d0db204ea09ec5eb0bde01ca09dc94b015a00343878033907214043cb82b318723fa402884a9006615f427840a1815a003441c870f0a0215f43cb83eb0cf900ce41c85bf0786203c2d59025014219a428e803282670354192888a826306cc5c840ad801a20e438780ad129604c409988390fde258c333866314260adc2738137937a0fe2099c4d30c021f9a098c8390f4a0d841df82b30262276c3f784ff01c60c642be83e7162904c633387df07f100ee2cb87a1107214047d487970076276a056c70f001a20e405681310266166400c4133907218dc2e784a8826320e434a89a917a206cc0ce8b9f1aca0ed415586be823320e41f640e385660a6c3c940ad89ce12a2053c5eb0bde239441c8dd30f2e31247da4089907218b40d98f08806b13e4314867a80573dac0ca40119f4e0062006c13d028e004426b81370e62074c1cb800c801f20643df8c530786326c4398f02801b004426b813d006a1674044816b0d1604dc10d87170e2a092c0e685c70a0e1cc40e9814704461c3c2478957116e22d449f890f11c22534006856b0726003c29e80c5014e185430d8617086206f4015811901ae06641888f8b039100ae28387470d16223435580ad0b5a1204015819906921942056c5a5175204ea053c0c50b3a171c28382230b4e25a409780ad02b211f40de8f07086237340538fd50186038c277400f82d6086c00685070d1622dc47085c70e8e051c1118425001e169c4b4848108fe10bc47188e911d6017c225813102661b24355820b1089003e2b5861508621a6417f400d8d16141c45a894d116e23844ab890f0b8e1d1c11190510a7205fc30d861703f200340078481080216b438686c902b209fc13141f9884a051c111842f11d2017c06b83cd033105fe28385a712d212042178159127504de00884d702fe04f401a8089028e05ac345870f007a04da0e7cfa9204239d209bc24b0b3a07342e383930b3a141c0cb87a1026e1af20d6c5c70a0e2e920bfc01109ae04f40a3870f1c62065a0b6c33318de236209bc42520a1029e2ce85c70a0e185462089690b4e193413d813710c1022609e81470d2a004426b870f0112029c66988630ec61af4639846307ba1e441158634814f04f40a3801109ae1c3c39881d3014e2dd20a2c3170c41029e3df869510321ee2044c01109ae0b6c0444011827a051c38780110d2a029c0cc816d028a07d435f416d814e0b240cc4145827a00440a38145043611ac7854145827a00440538199028e1a545e68459019f423c086889e814f033c00880a7027a051c387814509de05fc39881d319fa05b434a851b199d05b616d86950f861afc35e89750f7212e43f1860900da05b40ff81cf06e905fe008813d028e1a5401a80a7028a13bc0e6817f0a0a141c3e481bf0359078607187c90032427484c8376838b185431e817d0cae2e4427585fe837f25ac31e846482ff051c34a824b02fe185430c896b0f92146c0d6c0e30f5905fe0e6824b02fe243c0df898b131222d447d86fb035a051c0e6824b192a169c0ca851b038106fe7328146835b1c3c0d6417f96f21bd44ab41458012033e09e80cf002104fe10c8522819f330c0a340118e1e04f40a38035014e00440f0813f0f9205ac34585350a3605141c88adf0bf217dc03981f9055a033c0be823d049a05fc1d6836b16a6170c4c484790cdd05fe3e486bf0f5216d41b84145827a051c01a80a70022078428d813f0f920b441db8337063628646548739021a042c0be8f6f0032122c0a2845b0b722874211413f89de04f40a38035014e00440f0816b0d1614d40e6824b027e074c39885db0a5a066414b8b2d06fe25fc28585091a16343c4a7861f0c3a0ebc0df413f839a05ac38787f10a360894345824b04460364485882f04361c5c38a81c50a16142409f8bc9131626244c788bf1282233c4388931073606643c282470e1a05fc1d683b1075e06fc2658bdd040a16443d48d8501cd05fe28d817f06be18e431e817d06f226f443b863f012e1fb20dfc693000e23e4831413f8d16185430f861d037e2d4c4c488cf10e204fc0bf41bf8c3a187c3458223075a0ebc3d787670d26001c47a88f1048e328c4a688bf1282112c5ee8205037e1e5457d8198838b1a2c45a88fd16b225344c5893f0c2a187c30e8b530ea61ebc349808311ea1ef447888ab038a2f74224844b1632100482841e182d611ec0e640ab8a361f241688d1d15c216d414a886f02fa11547b940818f9234543f485f71c71004605584ef049e05ac3458535014e073401a813d028e092c1db82d11b2e06541c982690a0e14243e480111792262c4c4894110e208245ee82070102078463642098a0a))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c0e183650f66259400283330f860e44168809f0dde021c52f43338dde29720e1c01b00b60f7443c8cc304fa20ac3b488c5057e1e1c19983291cc630141ae896712ca0dec1be835507620ebc5f4887116f233b45b28b830f6e1d9c0e1849a87cf0ca42a443d98dc62ada1d1c9bd02650e662f985150f8212da174c5f30a76257202dc3dd00360b1402884430a2615dc02d42d98b8a2d32162c0b907b90ad6118812485330a6428e88268207041415a810306160e8a15ac5830b0a3c1c57a427d866e0e441db895d05a225243c48877205232a4128422b94920ca453941c78c2a186428d8560825b0d546974121866e15dc8028ca9056a145a043c5070b8e021a084ca530ae62ae203ac435183a153a00dc10900362b5c03a859713221e8c552857114b20704677407580360f82031c6e91591006e084856b1062006c2cb83990f4a264416c812d06e2018c19c88e71c9d018e162885c803720c4096801b03720ce4082808f137a109c13e8f0280370424090812d1062006c7ec860300c6071c3e183b705a201d2031cf3b065e35c465c900b1249006e0848121025a20c403188311e7634d4197801b1f02352c0db900a80c7018c0e3cf5d059a15c40e38a44825b04242b5807b87b204b419b88310462183417486750c0201ec4de845509d2158420f822a87b30cdc4188361077e1a047d1830b200a01ec3d487ab0abe3842174c33709ea13ec174412d8f8204b2090c12109190d967e881b0824304242b58513034e04841ab86d285d326f403d412d906217b41748627064219d42558ea6824317f4418886d025a1f9a084c365021233bc56b410987ba0d9430688310732048416c810906120b16371837682130b642cb87c10f4a1e8c3d0883107320cdc340879f02120b144b28b79184e3f3430a83ad063601ec802810d090a0062162c7b300a603da084c681066e390c41889c7153e2b2c53e80250a0e1a2c45188b711fa253c48b898908ae0f6452980d50c46222c08482c485b3165c3d282d90742377a1b2c37107b90b6641883a11a6a0cbc0fe82d9036e0d921f0cac90dd22b5a1eec12507b708c424643d9865205bc52981b91e0a115a1e4c6cb1a9504864c885fd0a2615d40d382fd06ae00643408120858b1c3c7234145858a1eac0a2422d8d1a08b447e42ad8c2e0ab2023c967008e2592055ca5f0dce2a72040c7c10a362cac1688d1d0d2e1ce40a6808102b205f41e48f00810302043f180aa87a702ec47e43cd97922ada040cd15010217e44ec42e7926e2e0447e82e70d6d0f1e2c08a4e876b160452843a799b229e21bbca8d038e29ea1b8c57d0aaa039c587832686d72a7453d8c0514a10d7e54f8a7d180a294a1aece430fee262c5ec87b30f0e15c442e83338dc62942193c45919963c2a190c51b0c4e158218cc51b128d0c5e22c900906c200fa187c62d003104fe34a8a1511a60a7409f42798f8209e2174c6270bda146c2dc41598a420562167c4430b1e154205dc2c101750b160a28807062e039c408845f1dda15a202dc5470c0a016a11ac2150469054e28985750c62054a15ac06d07c107e62468c37024907b624581f88277137c09d899509bd054e2b18a3d0ac1030e289806f059207b42a78439021640140618f5902a50ab630d86da854f34cc6eb876f16650a6e2bb851315d2110c1e289210172036c1ed85c50066041c0e9873d0d2e1c0c2a28f8900e6158c27e891b0c2a08bc82c87910e8a200468d84d6851b112c364427f8f3a0d742d44277801a088c38289ef0e0d09a60e68507001a088c45188b5184a253c48f83b10e0e161c2e985b284c70afc277425b8a0220b44b182b70e6a1e5a126c3b70f11055e738857f02ae3342115c4af0921082638587070eb6120a045c2cf17a6022a0d7c5d11265040e0d7810281ff161402780ff045503867ea80e11de500861048020847b1fd466a86568477176c65a897d0fca244c29b853f0f320ba435b4239809e106413a823a825b0f3c26940218b0a013c1158103025a006401081750471040e081822b8b0a0a9a105c2b504ee3fea104c04f09ea16546db8df51b5d081e34a8bcc83f318a42dc41f3871a0e3c70f406592ca2de430c85cb00c900866488020837b1b94371824e82ff17a428a895882df0b6c19381b08173039405c40f78ed220fc52883290c9d02e6490813908861c042e281070f520f14208892f0d2e02e42bb877108aa3aec7c485630c2a03dc0b7817e80833aec2bb892f078a041c34b8f890ac631043b884550f52010477d417f9d7615dc49783c5020e1a5c7c485630ee211543d4816b02fe135a0b7c921020e0f14208857708860cfc49786970ee204e438085c50f5202e422a8ebb1f12158c30a80f702de2b2c56b817f80823bec620416f82fe1b8c568816f14f629445cd8713143d03de72187f513122eb407b817f8ed6074a07bcd0b19620de46248370801b003401989290e62074c07b8991039903de006803312521cc40e980f708aa18bc2be8c170ac103be6b280ee821317145f085ec81ef00cc494873103a6003438789bd01ee0422099c49f03f103de29284590afa114407380f70f4e1ce40d383210032085439940f78afa1af422080e71062165c4858e4f13b60e643d189630c06069c3e281f302a603dc1e34109801a00cc39881d302fe24a408486951dc9) (ReplayFast.packedGroup 6 0x26f48058cb91066284c3b28cda803b005c00e8025049e051c01586eb043500ae00b824f0cda1e8404b4025803a009400785fd005619b43d185fd201a20c43f783a5006100ae0cd8678803b011407e814707d200740e68199002e093c007825b02420c9401541218a0e005c127800f04b604dc0f382bf201e22ec676802a822f0ce41b140fd801e005c36c8e2c812f1b844cf816a810b18643d9896516f220dc5d085c7103d016e1978d35074220bc00b879507ea0adc5ae400f801e016c164832f012e0e8441780850e5a223c38887ee812f0e8441789f51bde232a042c00f00b620bc164832f1a6a3cec1d08017010a0a64028831d021a25ec76d900b03e232f403783a904e21fbc3c58fef08e102161978d350592005c1e4845280b7003c02d8909012e092c007805b003a255426b8619033220bc3968dd109de0afc04280e982d614d43458268812f003c417805b0e5a374400b8955209e025c00780e900b503ce286850f0e5e1c9423e82ad0b1903a64aa882f0e5a374400b808501d203b67358a6e81d33a1c052ca5d0dce2a3204bc00f00b6005c5318e35010b1cb441780170482211c34a8b75078204343dc8d650f461e940ff82ab18fe01b46f48c3480b7003c417801700b602143e18391076e2574168824d1b2e25244ad8fa707f20adc12881db1b3a3b7c7988bcd1c5902160078955002e413c0078955002e1f3c02d8017001e25547c780171d0e2a2c3768a5c810315ac1c9856f15ea041419c80851c9d016e0078199028e0fa402d895509ad016e007824b00b6186404084ef0f8625746cb866d025e06540e689b90b8e1732040c017049e0afc0408783039a06b42ee40818dc205aa02dc01d001f005c009821b008a003c69a832f03ea3c1c23582c6801f0114009824b0332016c2ce8397014a05cc0e685c50722141c27782bf04e6003c0b589ff0329016e02280130496005c10d84d71102003402d8619184e262443882930f860b44193824d0c5605aa02dc013002e02041494045802e123200ec7c1105e011200bc01d12aa03a400b872d00b6040c118809680b720bc3968d6b022e016a074c82f07420d0c3c78b93046e06444d686790f4a1fbc18081f712c6037c76d40178206007400b882f057204844de8dd51df9005e0818231003a255400b84d700f7058c5644017803a25541188017012e1cd415c882f1826134c03d87c108de1faa04bc2b9105e304c2698d6b17ce1fbc2e7829d068101ee00e82b9105e304c2698017072608c403d80970ced036636f8a9c812f08c470d8017003a0ae44178507066e09f41fe8c4703460eb404b86190b8e34845d04097956a29dc8018a4d164e0ca4353407b8462386c00b8199039a092c0ca81ad04fa098a02dc2b9105e19fc5f38b2f053a13fc2698fb513b5011e0d983c107f5011648587350cf211bc62f4017802e0072011cc4907f1007600e83a120c20ad200ec023003a15f403d402380460ad40098199058a07340818013027e05ac345860d066e1a8411284d711020034125821b0446065413e84ef057e03640d68045131626244c688bf116a21c44a99087048e091412187cd114a22e40f582a915f603cc3be40458a362cac5e487f70c2a0eb4802869708a210dc3d685690d82108c83e810d062a2884245825308e20064117829e8027004c3df8025008a3d042c58d34808b004c01287cb1a521674022860902ee3cea022c013004a0cbc5a58d2901da1f82012c0130f7e206441d802502de01140528f41072e0f0c629800f1936310432186450726025c14887b307f2259c1bc84d300c22fa425c8b2311b61ce42ae87ac808b1234012c0130f7e0054011cc530f7e20641e1880b09ce09cc5b487750c7e0abc782906906e5006e65c89248027006c00987b08037004c56b801b198633ba00dc3e100270f7402d801b07aa0e6c79d8d35002607d401180448037016c1ee80250036040c12e401b808e00941ee801b01d2262c5ec808101fa00145388a5d0842396a07ec10300b503a6012805b184e185428d8eb4810f128c32b865911fe01743254047804a016c1ee85150be635f2012c05b07ba006c04380e9157229f454f86190ada141c2e38339004a2d64565813f14d23e4472d87c307220b4402340e9810e016c1ee801b01d2001419983390e7e0e4416880fd049a06d44ba89d919fa1b0c220860881d3021c02d83dd003621e407486190fea263c4988cc3038615b43c341c3809e18643718a9d0b8e19640d1858519d503a6661882a810f016c1ee80e5059e110c2c7833f05fd016e1ee8087073634d419781f50386016c52983dd010e0e6c534832b1e76031419782c900362ae42c98a9f1bde229c3da408780b60f7404380e904bb02047c840e980b603a454f808700362ae45298a7d0caa25945bc896710e22fa419489c707ba0cdc012887906be33b43fb87f504ba187409f8acb01021a2c5478c9f06aa126c3b340e9810e006c02d8ab914a629f432a896516f20f74174904b073221e45d940878036016c55c8a5314fa19544b28b7912ce2e041ee89b9153e0394074405b87ba021c1cd8d35065e07d402d81c38f821484163405b80b6021c79d83dd018a0e6c00d8393013e18643a487f50dde262c52f89131991021e00d83dd038600140438081118a1a5413c80e7086e0b4a043c01b00b6)) (q (ReplayFast.packedGroup 6 0x1445c888511b020acc00c40bf801e02fa0b1c507045900be4fd8966803b00740178124827f003c0b7832900d62bcc16a82190d3a1a6c330833d075a29644828a531b86417a017c01d07b500ae0358a8e803b003c01581d3039a007412585db033200bc2ce80bf0a0e0034277837f0fb225f448982d7016900be0bb802b003a135c017824b039a06640b18191020604fa0c8c199032a003c0a3816b0d06135c0e985db001a21ac29a823b12fe306c488894f0c3e187438386b3050202cc4264177805e0074015817389ae0c8c0cc80af049e0c940ca800918ce13ba017c02b039a00740178393007a00ac0cc801d039a00bc26b81638726046c09fcd97001213ba05ac03d032900be0a38199049602d40b586e1049e1a0c017813f0206065209fc00f03a6092c2ed810f01aa06b4151837906fe13bc1db87c902770f2c76b402f801e0cdc15c81d30bb606640a3879d05820b0c09d82d70a6e3d0c0ca802f009e095420c413b922625f443540b5801e074c12585db0332051c05a87fd001a13bc1bf87d912fa02bc45f8987049d02d60cc80b5049e02be19b80ae816b051c0f3800f09ae074c12585db028e088c3bd800d07d221ac4be897713021f9448988bf16f224c435b84290856176c05a82f10a5e2dea05ac79d017632547a1889b120606a405a4067949a365c544402b8056019c53c816f06522ca4527411b96520e4a033c02b0646019c0b780af0652040c06cc6df14a102be3a58af280cf0e9c024c4a104620d92015c01d00922a6c015836701b100ae024802b14e50126007801d00922b1c78c8ab51d5a27cc4b34049803a012403380af0ada0e4c3768b2914c502be3bd80af0b3a386c09d80d3035e046c09d40af801e1ecc4b3896512de2e045d68be916f224c409d872313ae046c21686df156e3e1c56881230e5209942518829041a0354057865e8237003c3d98967175a275c3918b810f3a0b04161802f0dbe3e1c29b40678462007403340fd801e1fca033c00f0fe61bb4069812314c501260078a8114ee034c091401d80ce01240cc801d01fa093a00ec83900ce0c8c00e856b18720ae4089820304ea32a440a80b7137903f6191832506c6065206bc8b1049d019e36c801d0092051c0b58683039a066406b86e1049e30e4033870f0a4e1acc07e406780921b640b581470dc2093c00e856b0d0607340cc8c3900ce1c3c0ca80d50236077c089c2b90af220e419b8047022608ca08dc2f116fa1ada089c215042227041b08f07196d019e0338c3881af012436c816b028e0074370824f03320afc27782bd0ad6017641c83b7187215e415c833718f621f402380b7138100760078049039a06640e9801d0b3a208400680bf09de0dfc66080d51bca0652014c00f057e083a00ec6d9009205ac0e68199028e00a4191801d00ba1414283857d034e0c8402d845108aa042c00c83bf0d0d017619181cd0332003c34189571176074c370824f00ba2ebc35982f306f20dfc41c82b907ea01fe1db84ee80bb03542c08194803b003c26b816b0d0607340e982230f3a0afc16082c305be0b8416e86e1003a1cac48a842901761b7446b88f710b6231c660804d001e093c277832303a620e41db857905720cb41fd81a30e8a0174444811301f232aa02ec72b129a262c59c9087191a3fb411f807f07661fea00ec00f02d61a0c0e9800d003a25f43ec85e5005e245200ec7e512261adc00e85388053003c36c8049028e05ac34181cd0332074c014805d0e560e140f482ed118222ec45f8b1b12ae25f435b852b0fb1017601480490db201740a3406785720d3411c405d82d61b8412784d70d0607340cc805d0a0e003c31381d3107230e42bc8fe91fc61c3c3a281950b8a03543e88911069625f44bf88bf129e306c59c908700ce062c266855680bb003c0e681d3107230e438781af16f6189c2e28fe28053003c02486d902d6051c0e686e1049e1404341819903a600a4395838503d21c8c4be87e5117e1adc17a842501aa06542ca8d98805301240cc86d902d6051c370800f0446074c0a381cd00520b043ce805d13ae179406b813f02c500a60a3816b0d06073400782c1058600bc15f84ef0f3a093c41c8c3905720edc19b870f084e1a7c1fd82e7032a124c0d1888701aa00a408d413f870e179409f853882c7301c41e413f9232244c42b897d05ea1ad43ec404980921b6433b4121916238b2024c0490db238b40908571078d04862be86d9024201247168501158204fc0278dcf08ee11446358f6a827f003c5638a4f095a03544b38b81175a363c09f85c510d504fe3138f1e80931b64024810f1c5a1b7c1da404982421b642be813b1c5a1b7c528857101aa398c4b3896f170200b45ef8d8f151a146c190805b0f92069c68e845108aa03e4085801907ce07441588049046904ee00781378dbe2b3a090c6d9074d03f64ab8935117614cc35b4089a01e413202dc6270a36158a022c3591d8e2e4410e403b90421d8c5878e3e8057003c55180d315361bb452f899710262a12012c6270631008e1c78022803b1794017401790720ae419b80470e99004e3e4814b0112269c09e400f804a004c10d800f003a005c1b886cc804b003c00e872d00750076022800f003a04ec0128f810cfe0e8402d8a17077e0d8438440258c06137c3d28773002e016c79d832f142e) (q (ReplayFast.packedGroup 6 0x15c1db80a108b6401a01dc05f003a00ec24682a7024900ee001824b03a6017c2ce85cb028e00741f4886b12fa25fc4bb894f11be00ec30381968077167412581d30b9600340cc802916f622fc0b586e1049e00342ce816b0d52143c12581d304460f7c0c484ef032a2d1c01d81e903c603cc3ac827680bf000c02f83db05c5025e1db82d11b2e3b5c1b7894905160fe202fc003028e007402f816b016e093c76a8096816f000c00e814700be05ac15c81310405017e26b824b0332074c29286c70d061b8412785770312003429a80c716060d4c02f897d12fe25dc3f2894f16f2421c59c884f17922d4c17b861f0d6e07a40fb405f86a6074c11187230e5236ec320805f116623c405b898b131225044389087167225445ee84cb0812112a05bc0b71791031e0ca86e1049e0ae4341819903a6088c2778369057e00b46f880c7131225f44278c3f117e22d45a381df03c60cdc119821504aa18642868837000d0956292839502fa0ffc8038efd137904de0e9802d131204dc3fc40a185a232ac340902c801f003c050424d801e191a124c00f0b350916007860a8487003c2e0423f801e2412075c00f01d5007e007801e847b003c50f423b801e0d4211cc00f068d08de0078d1e846b003c19d422f801e397a116c00f0d2108760078b408433003c4a54217801e40c2107c00f1f2d08360078f8c8413003c78a41e7801e27420edc00f0e81075e00781d683a7003c0e941d5801e2a020e8c00f14ad072e0078aa2838f003c56a41b5801e2b3a0d2c00f1579066e0078adc8323003c3094177801e0eaa0aec00f0e8504860078ac681c3003c39d40d1801e29b2034c00f152500ee1bf82bf0bc203441514003800600ac5608ae3001e00ac01d800314f22b1c00e83df151600b44b38121156a19547168189149d00ee00780690076000c5638ac900562b0453c89bf003a3c7470d8e2d0a020f5c070898916a604de1d6900681c3034c5d68871167a21ac2a987050baa1894240859f07a501a601d801d107201a201dc00f00062ad45638ac90056007471682b903121eec3d9803b017718640e8403b800600ac55a801d1c5a06243dd87b314f2003c5648ac7158225945bc884f12ce2eb46dd8871137e3c7443580d30fea1fdc02185530c3e0a245884003801e00ac00e803b0006167441d86df159e1ba456580d3143e38b452881d508cd000e01580030249018e2e589fc80071b7c031803b00560074568800312ce16bc716834d057227240d289cd03960382001c02b007638b4001898b17b202ea001c01d005600ec53d8ab70aee38b40168a8d000620dc05bc337076e071c228900480070074292802b007629ec5d6872313862adc3948dbb0ca602dc5f486251c5a0ae40018e41005a175c47988af10e209243cc87190e16103410440038c321ffc00186550ae6074205bc02b007629ec55b8e2d016e259c05dc1030b5d02de71689c3175a00b43948dbb0e462a34312905d138602ec1ff8337076e401201dc02b00761b7c05b40fd8672057205bc1251162389a01dc02b0076049202bc57505a21a040c8403b8dbe20e400e806900562b4453d89c3003a15d401d82b91072018c02b89891b0230e43a287f50fee18541d68b87066e21f202bce1b10722eb4438886b0b8a360405b87450ef22ce413d859f01a62eb4438802d0d1223f4391886b167a0b0c2ea805680d317a43138b8680c7003c015813680af175c23e88af141900ee716802b801e00ac2ce803b158e018c55a85cb003a21ac4be8bd903b61eca01dc6e90056167402b803b00c601a455c80d31b3625f45ec820e80d300ac00e87631865018e0158069003900ee02b802b1076007401d848d0dda1d8c0318a63036a25f2031c59d01a6366c3fe8f7c807700ac01d848c80af003c015801d15aa1d8c61980fc805700ac031802b003a05dc02b8d0316be15dc46e81e71a2106461b08d2680af0074015817700ae16242898d3308b2155410986151d2a1dc40cd8d1082ef003c858802a80af0be4015c17700ae0644012820d015e00ac107c20f0f6508360078177015e2b52101c99f1a6611645af85a1042e05f2015c967005a00aa0fbc1e30aad05de00e81771586070e76a899e82ef12340bb801d00ae145407e81c30dda298c76385731485070e00e87b312ce2eb40fb419b8b8a277a0bbc01d00ae17a40bb848c80af066c02b80af158504c62bb820280af066c57881310f66070c0cd801d00ae0834107cb0b021108362b582b90407003c28988dd1a662d7c2d0813513be15345c88611097213dc2cd89d10f21015e3d9856b003a0c5c2aa82131a662d7c3a28f890c2a015c60d4131838606444b38bad033604c40578caf157107de4cf857716be21ac0f3c1350b8a2c1a0e8c96f126225945bc8967175a366c2e5870f047904c64b38bad005a00ac00e80d30fa2171409841c3801e2b54057819b803a066c56481c303a1076e73b87ba83a3003c5618ac703522ad46cd8b0312fa1d145ec87b3178e1eea0e1c00f01a62b1a0cdc7cf032200740cd80fd091a1bb40d48a631b362c0c4be8745036b2f6432a8bc7148506a641c815b82ee056c6828061056e36045c88c5516bd066e00780d30fe5056e41c81770a023a5c682413182b604c42bc4023836e008a0c8ca790dd229f453c80af10fd05de2c48f6b1eea) (ReplayFast.packedGroup 6 0x3740934007806e001c0328633008a14042be8459007e3a72032c24100b9018606a81d31b1e243c59a850702d6088c00685350d1633044ab8705070a0e1c16083d080872e044fd8d8e806f001c02e80370086008e025883900ca0184011805106c6019c1f28e3c804701942be80790a0220e423a84b508aa091400c82b30045019e41c8fe903723e9c1b0406180ca15f403c883902320ae42bc8245036e2d9c011404b836620e428086331a8d00de01b84ef00ba001c021819903a60dfc15f816b09ae01e40e685d1001a14d4074868b0b4500de003805d008600dc0ea806900f2072c28382bf036a38244b38e63022e074201bc00700ce1714021803714f6017403c88390dce296c08c82b91872091403081b71a8500de01b804b03be0dfc15f805d00f2021408b836a810b0dfc15f857d0dce045c0898a5f180a290a01bc05d00f22a1454680371cc61b9c523858114b900de4b38037175a34e461c4067800e0174032c57d0a0220e458a8675036e0d8439e8598802320e42f7838f006a0042026c8390d2a14045e68c69003206cc316867b0bde04f439e8e968087001c005805c806f259c01680a4801720e43138fe3001617bc39e402f805a2e22005c8390c4e3f8c5c682b70279001e005802f009a0734283824b09ae18640e985cb033200cc01b8cb516063a3444182c1058625dc3ad875d1312120400388df0ff206144b440378a0e18640e98033160606bc37f8882801700bc026805d00161a5401b800501b613ba01bc1d3049607342ed803300d60ae40cc81d309de0da4021804a805f002c02e8037157e021401780051512013434a80650f6615ac1c98bfd08b23ea46ee8413172238f43d187ab02821cf2032ca990a0e06942e88967175a206c38789390c2a0b441208edf021a02f461a402f9376069453b805d00ca2a6403385d10a0e1ecc0178cf6810b00dc0d28a7700ba002c34a804d02621ecc4b3802d01b62a2201bc00b00ba00dc0cd81d501f601340e5856d0b2603540e88085013a002207dc03700ba002c34a804d1986001406d806880cb039402e40378016017402680fb02761ecc4b3806517022a944e98037150504ee058839317fa104c3a2870f160503ee02e800b01f6013434a80db979a06fc62481e1012218f406d41318726146c76340fb809a03ec002805d00163d842108a85041a1ecc091896f00ca1c3c498851b038a251412040658b9625bc5ef8bd90c3201941328001080a057a07dc00b1986017206dc7c9179a146c62480190296170c2de8179095e0642033c39304260792026c05d01ca002e06d800b000a013426b81cd0496074c2ed806702d5013600580ed00160134079cab70dce298a026c00b009a06d4065c6e701a1013606d800b000a02ac2b687b300ba048c02680cb14f61b9c52d40cb92ce2eb42b68b8117762fa46dd80cb14ce365c4338a5101aa126416b40cb92ce2eb42ed87d506f215b45c081550f922c144ba80f30a7e365c06540f38e1e109436240cb81aa02ee3738a42809b001452e86e720a5002e06d800b09ae073412581d30bb605ac026835300cf00cc29a868b196a24444bf8977129e2de4383884f17920a0430f884c806f26e401b404d8572092c0e985db033213bc15f837f00960a8c021c1df01aa27340ca400b81b6002c5688aa503362afc4e9822f150602c40658ead1d822a544b38b81175a33c411b87d506f20b9431d81631ac2010a005c0db0016204c026806713162f6405d87b280cf002c06d8813009a40544dd81a514ee0f343fb818b01761ecc4b3896f175a2f7c4eb82570aa6194c44e81ab06a6365c6558067164e3fc205dc81306a615c4033404d80ba15b43d9896516f201340da8d8916a60eb4041c7c90a3632ac0508043200e1ce471e848b08b610ec211404d92ce2eb42b682b90176176c3e487d506f2010e1db8d970275002e06d800b14ee06940798a888017036c02e86a1001626ac53981d514f629c475685db0ada048c4b3896517b2057c0ee871f175a2de430e87270ece2d4a005c04301e606d40e5856d0f66259c4b2896f17d22de45ef884f187e1d84041865d0da222a4442885f0015010e542820d00d210844d78a8d1d5a0994345896712da25942028b81175a250c5bc861d00861f545a988eb0d560b94142903f11f9002e112804d057e089459481d1180a0f9c676837b01f6002c0f540f3805a259c08d87b281b7036c02e829b000a13bc12584d703a600cc29a8b030261010e6dd804301e504c622185150f922b8472b87a90d2e050c0a6897503fe0e341ba40db81b6001402e8131014905564b28b790c32172c2f18ba0804f365c1db82d10a261f2468e8b2b04ce1a5c39c81590a76009c6c9817c8263144c221857702720f14098810713e22b8448087a908aa05540a140db80ba035e2898443031215dc06d83c501ae240422a89bc8263144c2bd833f13e241ca079c5530bad035e2a689f10e7a2e146f686bc818f0edc19b8d97200a2864654843d1b7e1cf41c78fa112920db202ec00300ba00ec410801d018e05ac26a81a8818f000c02e803b028e1b8406b405d80ba00ec00e80af0351017601d801d0006051c0b585890dc2093c26b8199018e13bc168858900b9031e28081d3005a262441c857918720cdc3a287f50fee18541d6887d0ce902de3878d9480af)))) (q (q (ReplayFast.packedGroup 6 0x2ff43a287f70fea0eb430a8459199628bc0774057800600ac0178007082e015c3d9809f01ca070409d851a80af000c015896516f2259c5d680e517fa07043a2851b08261fd438786190087206c54c402f8462000e001802e802f15f405285608007010c00b800314f60ca4528885302dd00862be80a50641000e010800300e9007e1de87c70bb1000e02e80030042005c6cb804314a2007c0228a9d00ae019a022c5070089007e6cb8a51003e2b444e1864902fe2a74731857101aa259c4b2896f175a2de45ef89d700fa2264356811501f215f402d407d80fa10544eb85e680bb017401080758dc629ea02ec02100ba019e377866480bb000c0108017000e1b8c546821d057e014c05c836a80871b8c010c007159619c40038a7d002e00841948a5300a600de00381248043008400389c714fa005c00187b312ce2e040168a8f00ba294c01b881301aa010c28d87c9066e0edc80280a10d2e122c0f6845b05b2108a02ec00300a6005a010c007159619c40038a7d002e00841948a5300a6017400e4021802e001c00180b9000e019c1a681b9004203fa033c0b910b900f637181c6802f005c017c007038e1b8c0da4017807a00bc41d80170b3a019c03f81bd00cd005e017801707860cdc654883b007a001c8038f07017e08fc4b380f70ad603c41c94017802e00bc41d859d007a01d403fca510e2608f203ac6e3002f000c017859d000e2ae400b85cb0f66259c5d680bf1f0500be0038aed005e019c1ec802f00ce00f41b28003000a001c0eb8417037a0ddc528826b0ae605543e4809706f2325c4bc85db0e1e009c54e4067800e0c22017c007007a00bc1948776805f001c20b806707b2019c001803d0dc629441358573005e05540308a8c80cf000c01e80071572294c0848655005e05545478061876e028428d900709161a5c032403d820600f441d816f00060f0c19c82270083393458980e6807b365c0038417020600147c890530dca297201bc0070172000a00bc56d1596010454f40098ba222543e84007801200f40038017036200dc027cfd1106a066201bc03d0012005c41c803702b60072004c007007a0c8c02781b100c20664192819500121d8c1e185411a121e843d2809918f100260308007007a013c0d88199064a06541918067001213bc168828f1cf61b2c3b28fd508ba31ca004c061007a013c0cc800909ad019e030800702e600f2030c03d000e013c0b7883b000e00f4027816f06ca0c8c0028a7105a2097c73d821f1faa1a6c253404f998602ba01ec03d009e20ec00388b101fa06c40b78834807b0184003804f107600f40d8816f064a02d201ec0070646208c1e180bf05720dcc1fd820902e227b401e8de910190186003804f0646208c1e1806102d6051c370824f05720dcc1fd8171007a37a40dd86cf031e3e92030c007009e02fc41d816f10460ae41b982090b3a0c8c1e183fb02e2092400e8ca901ea062403a9006809f013c03f8199000e0c8c1b18195064a093c0308199000e0c8c1b18195064a019c127407f809e001c191836306ca0184003832306c60d94033c01d0aea140461c80a5022611b425d827502b90186280857d1872029408986bb08d9017615d816e809f001c191805d0332135c0278067032a0c9412782b901823c1c03f808305a2031c409808100c1020e02e84d70496013c033807f0c32074c2e58199000e20241bf8535046901fe003832303320654192824f05720304783824b03a6020c404829b039a176c05981df046608540be80a50ad23dcc086810b0032122c032406780ba019c0cc4079821e092c0e98d9709de002445e802d044a0ebc1d88989065a213c35588c680cf135c6cb84ef16520022027c05d0496135c0cc8007003a013c0ca8325049e019c30c807f014a15dc1eb8b511a4e13dc03c407fa00e04dc03f40678332001c0ca8325049e02942bb8d2702fa1a0407382fd0bea145a027c323020a39c42bd8cd109c6019c30880910326067c095804f1039019e738817d020a365c08f84ee80bb001c03386a1010e0d9402e808513562a0c0ea8a7714f6291440280eb0c32057c48980d70456283c2838d8f0b4e14dc08880c9092e100c4228659085e1a3c49588e3015a018a042c05d000e021c033877b0652296452681d1134618642e5809d072608ac021892d1312196441b808480bb019c043800706ca020c28d832305720304052805d0e720434085843700ca122c4de80190d72085420e86bd04a61dfc0a440c1842207ba02ec51b00ba05f42b44083876e020a05ec8f50eaa1a2c7548ca3048e1bf2052c45108aa26f4803409d800e035c1b240879b2e021c594904e810f001c594816e810b06040434079821a1842033c3a7003a019c003832901b2293a033c007064604147388d9702ae334427189bd1c9a039c060805d02fa076400c824905720824691405d8616047c0b78a70807f172c54c400780ba001c1e180bf104620ec2ce8197007a1e8c3d288031246020401f806700f20afc0da81cb03a2069434581ac80f302040178067841a2a14523850719f101962288dc680bb001c02e8139032d00fe01f81d2808b174467c403f89de06640ca88ad039900de41c81b906723c4401b80930782040402383f7024e0adc0ba828f02ed00de34a8b9100321b5463984f9043e11743c68fd50e7a) (q (ReplayFast.packedGroup 6 0xc164832f1bde31bc3da892519b617c423984890ab602a2017c003151a1b9c3718a5d0a5a2a3a016cd3b0005007e2ba8dfd1c3e01c43da4005800a36440b08d8e802b007c00a8003065e0b240928e2d06c61a042be80a50096131c1b085668057000c28d857d034e3fbc190401f803e38b40018015024a046c06f807b0f6625bc5ef8f4712ce2eb400a802b1e3221aa015c7b312de24c44b28b7912ce2eb45c089710dbe2a3455b8a9d10f6048c2ed8727187e128c39485e70bae1abc35886a30db6210429b87f70f3a1f34141828710e9005600a8e2c805320e400185130aea37f40d38029137a0efc317895f1e7212cc2fd81f11e4500a60018a17065e144c2ba8dfd0f2a249c03883cf0966038c1b04015802a00a400183310aea144c0d382c90d022f141b080190bf6030c69384f308b60fbc0454029802a009e28985750bd22c1c2a38627034e0c8479485bb1a92121c75340218be214c200fc1b5003b1b7c0904015802a38b200bc00305323d6a00ac0030aee0b245e280a5000e10fc5a88d27021a184426c846c800f000c2bb82c90d0202940be8d26800b0b6c001c0070006001400f8015002e1cdc03a824f04de013a00bc015000a000c014800309ae001400a801f064606640e9801d0aea144c23481a7137a04cc00c87a905a2039c11084ef08be0c7c016856113120a9200ac00303a60664002801f002e02fc277837f000e1cc441283c30b3a00dc19186311bca00544078195009e1e940178b69049e341c0e689c1200a035422d88d51981005e0018005004e013c127816b000e086c26b874f006e0014003800309ae007c191819903a6017c05c802109de07342e8837f046a343c30a83ad002e32a47834027803e000c003803700a6011200fc003004e007c00280299986093c250804e804f007400f8513000a000c1188ec7009e093a00fc037000a007c1e183230006089c01381cd0082000c12581d30b3a172c0cc81951372244c05f897d052d009e00181d30496007c2ce85cb000a00dc1918227017e0a5c4be88bf033213bc1bf82bf078a110c2bb829b018a1c044f8824f05e6092402781df097a0d1200fc00302d6001c1718003003e0734003821b09ae1d3c0028199004e092c0e985db00f218642838195162e1fd2013c0030496074c00f81cd0bb6001c10d84d70e9e0664111802709de0a4c14b82bf005a0dfc081897d12fe24b44c48d0f032a0e4c489894f02ca1d4c42787af1db202f43684027800a000c6cb804f00c2093a00fc0070006135c0138048800b000c0cc81d3000e00ac2ce801f00762094352873100521e843e384ef06fe016c02e81cd0ba21f5c4be88bf168e0bbc0ef80d5032a01fc00286bf18ca12ec0ed407f8006001c015801f00761a9402e81cd033200a40e987c709de0dfc398859d0ba21f5c4be88bf05de0354137819480bb017402d40758786198202dc02b0006001c00f803b003a074c35287c709de086c0cc814713c2093c35287a10a0500ee00f802b0b3a001c001819903a6092c01d85cb0e62366c4be891300ea07342838c9500b6065203ac03b00bb039400f402f8f462094318880f000e2e6c2ba856109ca1dd41e2829103062e1200fc02b000605ac01b802f0b3a001c001819903a6007c277873106fe1a2c02e81cd0a0e1744044405d904a04e40a9402f800605ac015859d03a6092c2e5802f039a141c0cc81d3000e01d2017c05d005d01d639880291859017605f802a805f000c0e9802b0b3a092c2e5819909de00bc06283c5006d00ae001807f010601d402e802b09ae1a540e980e50afa11645fd8b0f039a0c4c74a86d70e8a17442208f07109238f46ce870f075a244203fc07500fe0172041c02b004a017203fc0070006330c14940758006001c10d82f9046201760038003043605ac0de805d0006001c171802b00bf02841db84cf086e401a02ec00300ba0734003802b0332074c1498853032a0354398836880bb001c001802b05c60174289857503e6017c0d383b70a2615d41e28ae906ae13b468289990031017e6cb805d8006001c171804981720a4a015c007000600ac1498049039a075c12584d70332074c6cb819500ba017c1bc80970f92018e3988b0280bf03542ed87d5054625f43ce891305ad0176001805c805700ac661805e80bb001c44040498056039402f402b800e000c0158732804f144c003800304361d3c12581d305a20edc3988b030f92009c5958fcb1b8215dc2a540459b2e0a4a015c00302d6017c12584d70332074c01581cd0bb6040c0ca80d5005e13bc03089b90a0e018c487402f857e3182015c0030536017a001c05d0005001610585288007000c003800503aa04fc0038005038e00bc03e400580060124001802b198601d400286ef14b50016001802b094201d4661800500fe020c02286ef14bd020e66186ef148501fe00180e5005500160018025000901d6001802b1986001c0028a7d2096365c5298025008a039454f4005800e00140e381d500ea074400183290056330c03ec6ef01a101d625080028087366c0214005800a01761e1883b000605143d2866102de026c015405b83ca2ff422c858518ea1db46208fac80af2eec4d9402f8006330c0154005805e001402b816f1fee0d9202bc0030056015c02d87b301ca0e4a02dc96516f2000c0158007082e) (ReplayFast.packedGroup 6 0x116001800b06460b246f7803f0f6a01142fd875e808b002c00e803f00060c8c020c2c91bde1ed40228020807f0074003848c803b08c400182c90206001c20b800b06460074830844d03f628ac1bc839d184611047128055075a1c3c7e68989175a1f4c017c22d036900760928007800e002c191801d00060b241b18029046200ec049876508c218bc1208ccd1e0e25ec61a401d800e002c191803b0126090411884a1005e007201dc00305920e8a017c0030016001c1188323038612840128d7108b2332c11c8f0700861bb44258a5d14be031477c8080803b034419581d0800f000c00381b5001600bc0e8832b01a214b400e402f80b6000c06f8e2c804b29941958a4e803318a418740078032001c0058323005200ac02e800f8006019402880290afa012c7f7890d004a003c25c839d048a09c47fc4025800615f40258fef00ca014448688391fc6257c1b089bd0d0e249c21989248033000c15c80071072002c19182c90052005e03280470d02009c00184c7011d001e001800b0646001c00b8e2d0082016c5b08f070075005e0038e2d009e0122003c017004a002c00182c90a5a02940038019007e015c70d80d310d625dc5bc88df00f62e84581861904fe06bc6d44027800640b444f4019800615dc01340078006040c052852d05921a04191851b000e05f42b4810d0032130427b80d300d21d14270802f12ee21ac3e985c506f216e42dd8169045100be0178057956e1b7c55a402f96f2386c017897d122601ec02b8003166a24f45bc8c3f0fee0eb41d787af200a1e5436888f507fe0814477844b0d922a74651835b048e0a844ab406980060ae43c884e903ce12c4245886520163e22017c0d30e4e21ac3e9822f0bb6177c1c08c3f1366021200bc02f002e016c01b8392802f002c03480170f7629443708a4280d30cac2b98a62802f000c164800b0646005c28c810513060a6428f80b1075a0c0430a83790476365202fc6391df900be00182c90ad6029408d8027978a13f421f846c804b00bc54686df1515002e005802701360092013c027001600940018121186e1bb406840258006002c02f8027004a071c03b807c80bf009c01281c70dd20482026c4590a3618f43c04025804e00940058069009a000c16486951f523c8c1268494809b01340404025804e017c0e5819b00d2002c01286d90a0e04840d2856d0c32171c3d98b7112ce2e8434288fb04fe23f2012c0250103000c164832f0d9614840218231010204d442540858bae1d9c12c4081823e05f461a407f907201fa021c003065e0b245e69027026500fe2e8803e804f010c005809b004d010e021802703f2000a013c027008602040054083819a000a040c00301c201dc34a8217112e1ed4640845909423032013c043001602040138d710f66259c4b78b81175a2f7c7a380850106141c2e8886b05d614da041caa501062a12042c00b0086009c6b887b312ce2eb4438896516f2009428d841703ae021434a902700c102164358f33059a3c64107812d1aa9009e0058027049a000c1648ed51461009e00580271daa2372040c0030086002c06f82c90ab202042464083830e2a7a040c00316ea282435f407f8006056c0468c388087010c36c800a80db000c16487631a120cbc60488690f423a140ce8e0b1a81010e005805f1ae21ecc4b38bad00060b2419786cb09421164118806d01a6010c4bd81290c72227a036c0030d2a081c067405f8386002a01ec00309420b2419786cb01ca0c145b68d17179a0804136840e8017002c01e807900bd00f6005803d00da017c018c003104a302402987b500e217ec27d85890062157433a406d80be002c036807980060cbc037c41b066901b602f800b00061674164832f089a37bc02287b480bf049401ec00b002b000c41183c3066a302404a810d02ce2702005c00b036a00f400a800b000606d429680ca8017002c20b80030016005429680ec80ab000c0fd86c48073000c50b832f0a5a016c028805500de0e7c01c8927086e26f4227847080ab000c296805b00a2285c41c873d0f6a12a45c6844105661f74238403580aa000c41c832f00de06dc2f78927006a26f202ac0030a5a016c0288a1710721cf43da8b8d095217ac22082b300aa12fc26e877880b7000c19782c907aa073a027c003065e0b2428a8def0e7a1ed422285f10145002e00a800b009e000c2be832f18de3c1c0d3824d1fde00b439c8564809f013c00a80370f0e002c02f84c91055013e00180150a5a00dc005805d02da016c1c987b28017002c0018015006e146c164832f0056020463781d70f66014c4b28b79009d002e0058014806f000c08384110789002e001800b0a5a00dc02440659cda000a02fc1d700be0eb4030c00305920cbc02987b500e21e547278b9f021a308c76d81fb1dd1017e3fb8ba109850176001852d05920cbc1b18b61063a3c1c39c824d0f59016e4b38bad1702000c29682c9065e02ac6c88379023a0c0406282990726363a029c003065e0b24036839f20264184797404f80060cbc164851b0f6a3f341d6831b0e72042c24480648093000c197852d0a3605b46378051063a249439c843708a201947d486bd08e2122c1ce878b081d007e0018513003d0116001875f097a111a020c0030a5a144c164832f1bde1ed439e8445062200ee12682c6806f))) (q (ReplayFast.packedGroup 5 0x1a0401384c1001a14d44358c1b122225f430f83ad075e25048028c7b0d260ffc10288f10519001e025800700a20174010807b00e60adc02f8098800f145403c80850be201ea002c0010445000e0e980018002019401b8001800600140038001001601140288bc30d960222002c003091a0004003804100fe00f2001c00700d600060018007000206d437186e7038e02440684001808e000c003805b00ce000401180070082002c0228013000a1cf40418069014e14840a68018800b06dc00840018006011c003805b0156019c00d800b06a603cc1c987b30bb6259c4b780a317022eb45ef80010faa1f44130870f00d200c446884a5000900c60038041008a1f2401f8093009205340188080807f001c020800b008a05a401f834f00b101a634b8d84807f001c02280c5007e14fc2128142808f00dc001ce2d024a001c020800b00d20edc0018fa1107206ec0c78caa80370c8c0058077000e0114020805b008e01a400d4065800e0104005805100d2025403b849d178500be022814f008201441db8069012a022c0328bc3093e00bc7448f8904a20fcc1b6818d02a10196038803100c9028e00580bb14a1004e1dd801280331f240228295003216f2050c041160a34dc045406780ce0c22001c78f0005027e1a48002813b0e240014099881e000a04bc7b50005025608e800281270724001409189b6000a047ca2b0005023622680028117345c001408992f6000a043c84b000502166d880028103339c001407d9f32000a03dc39d000501e64fa800280ef2d840014075904e000a037cc23000501a61f1800280cb3274001405d9bde000a02dcd7f00050166617800280af30240014055973e000a028c32f0005012e164800280930c1c00140478606000a022c2cb000501061c58002807f0bec001403183fa000a017c1f5000500960fd8002803b0cc4001400b9b2e001e0018007004a002c0d0803100f1002e00e800300160c8c003806f00490076001800b003a0c8c0208025801600740178025000e00543748046805f000c6988006803b000c003800b06460b246048103005e3bdc00e402f8006113400ec003000e0b2403a810307060492003c01d007e0dc4003401d800600fc0058323003a00bc0228b61124a1a5c783802d000e093401540078016001c017803f008a0c8c0eb804900061a545b080611e0e409a024c00300160c8c003801d008a00fc0178b6103ae000c02987b500c2249478389bd0d2e0162017c4a1000e00bc2508065000600fc00e800700160c8c20b81d700a61ed400183d505923934082898305320eb418084410a3e0de43618615016d011e529832b14d1) (q (ReplayFast.packedGroup 4 0xc26b800b039a092c2ed8005000e012c00685070486186400780111df232d40048e8d018a25f4097892d1226196446881a3084a02745ba8f0b0e7a09341c7817a80230004019400f9ae20012006c005000e1a5428d8042800f001c00680030002002c0e680051ae23be40628051000a08c401d808717990036028804b000a1b2c29084a1001608c401d804d1c2618e404489c48017070c002400780020862002c01500060004002800709ae003429a8b030072092a002c001001e001426b816b00260034000868b00821f24008800b0495004e000853509ad0016000800f02d6135c29a800d09de00141258035000d00460008003008a07342ed8cb5122225fc1d6894f18b10016000800500061a2c0e685db196a24444bf8977129e2de4383884f048e0d6c3d782a116f5003e02780078026001c0088051001d004e00980110572007441c804b002d004e014801180060004003814709ae092c2e586190002000c26b85351835002e3e48041008a20e402883b8800f00ac000800309ae092c003800b039a176c4fb87c900820004001804502d6003429a886b16a625fc1d6894f0c560dba005c0070f9201f402083b71dae0f2c0504007800205ac0a3891d0002001c27780010006092c0e685db0002000c028804b049605ac0a3868309ae) (ReplayFast.packedGroup 3 0x30002026c0034003800a00040048007005e014400080070d2a0024126800b0006087c03a807680170c340004009800e00dc00080510a3600ec31c8c35020a01dc5174007800200141ed40039e0e00b2000c007000205ac00480510006015c0de804b004a023404f806e801300140924003800e000c0028001001600240b584d70e9e0b8c398801f039a174448883ad00aa1ce40478732801700ac004c005000e000c000816b09ae1d3c1258063000e001400081d705c605ac26b874f00a6025c0108001000a000c12581cd0bb601841d687311221001e00280010435001600386d90009001e002806d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476229 : (runProg 6 (evenMask 217) (s2476229,get4 s2476229 0) p2476229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h52 h53 h58 h59 h61 h64 h91 h96 h100 h107 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3245,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3972,Z894,Z894⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u53 Z1869 53),Z2488⟩,⟨⟨(R u91 Z506 91),Z3690,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1317 u122 122),(R u100 Z2054 100),(R u53 Z2713 53)⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,(R u107 Z2256 107),Z2888⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3298,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z3994,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1685 65),Z2396⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3483,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨Z567,Z3739,Z567,Z567⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2107 121),(R u53 Z2762 53)⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,(R u96 Z1520 96),Z2283,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,Z4014,Z1009,Z1009⟩,(R u100 Z1731 100),Z2424⟩,⟨⟨(R u65 Z412 65),Z3568,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z609,Z3787,Z609,Z609⟩,(R u91 Z1411 91),Z2148,(R Z2803 u117 117)⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 (R u91 Z1566 91) 96),Z2327,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3359,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z4039,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1789 107),Z2462⟩,⟨⟨Z451,Z3627,Z451,Z451⟩,Z1272,(R u71 Z2000 71),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z650 6),Z3841,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),(R (R u107 Z2217 107) u123 123),Z2824⟩,⟨⟨Z847,Z3946,Z847,Z847⟩,(R u96 Z1622 96),Z2345,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,Z3976,Z905,Z905⟩,(R u1 Z1653 1),Z2376⟩,⟨⟨(R u71 Z303 71),Z3434,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R u57 Z2497 57)⟩,⟨⟨(R u107 Z513 107),Z3701,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3882,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1502 u32 32),(R u100 Z2260 100),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3302,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z4000,Z972,Z972⟩,Z1701,Z2410⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1184 u32 32),Z4133,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1926,Z2547⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,Z1391,Z2121,Z2770⟩,⟨⟨(R Z760 u32 32),Z3906,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1526,(R Z2299 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z141,Z3324,Z141,Z141⟩,⟨(R Z1025 u5 5),Z4021,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2435⟩,⟨⟨Z425,Z3582,Z425,Z425⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4152,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,Z1415,Z2165,(R u53 Z2808 53)⟩,⟨⟨Z814,Z3932,Z814,Z814⟩,(R u91 Z1571 91),Z2331,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1832 100),Z2466⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,Z1283,Z2005,(R u52 Z2658 52)⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R (R u107 Z2222 107) u123 123),Z2840⟩,⟨⟨Z863,Z3952,Z863,Z863⟩,(R u96 Z1626 96),Z2356,(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3263 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z926 91),Z3980,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1661,Z2380⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1903 u69 69) u117 117),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z539,Z3708,Z539,Z539⟩,(R u91 Z1359 91),(R Z2086 u43 43),(R u53 Z2754 53)⟩,⟨⟨(R u71 Z720 71),Z3886,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1511 96),Z2265,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z3306 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z4004,Z998,Z998⟩,(R Z1717 u36 36),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1196,Z4138,Z1196,Z1196⟩,(R u70 Z1941 70),(R u52 Z2554 52)⟩,⟨⟨Z584,Z3762,Z584,Z584⟩,(R u91 Z1403 91),Z2130,Z2792⟩,⟨⟨Z772,Z3912,Z772,Z772⟩,Z1550,Z2305,(R u52 Z3072 52)⟩⟩,⟨⟨⟨Z188,Z3333,Z188,Z188⟩,⟨(R (R Z1053 u69 69) u117 117),Z4026,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u107 (R u100 Z1774 100) 107),Z2440⟩,⟨⟨Z433,Z3593,Z433,Z433⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4157,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1420 96),(R Z2169 u122 122),Z2814⟩,⟨⟨(R u65 Z828 65),Z3936,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u100 Z1848 100) u116 116),Z2474⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,(R Z1293 u58 58),(R Z2034 u36 36),(R u52 (R Z2668 u36 36) 52)⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1477,Z2239,(R Z2853 u117 117)⟩,⟨⟨Z876,Z3962,Z876,Z876⟩,(R u96 Z1632 96),Z2360,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3294 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z933 91),Z3984,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨Z315,Z3470,Z315,Z315⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),(R u121 Z2523 121)⟩,⟨⟨Z552,Z3715,Z552,Z552⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2100 121),(R u53 Z2758 53)⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,(R u100 Z2269 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z3310 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1002 u116 116),Z4010,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1724,(R u107 Z2419 107)⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u96 Z1207 96),Z4143,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1949 70),Z2573⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R u96 (R u91 Z1407 91) 96),(R Z2140 u58 58),Z2797⟩,⟨⟨(R u96 Z784 96),Z3922,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1562 96),Z2323,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3341,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1065 6),Z4031,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2458 u64 64)⟩,⟨⟨Z442,Z3610,Z442,Z442⟩,⟨(R u121 Z1261 121),Z4165,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3835,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,(R u107 Z2203 107),(R u53 Z2819 53)⟩,⟨⟨(R u65 Z835 65),Z3942,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1617 96),Z2340,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1852,Z2484⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,Z1306,Z2045,(R u53 Z2704 53)⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R u107 Z2252 107),(R Z2858 u117 117)⟩,⟨⟨Z884,Z3966,Z884,Z884⟩,(R u96 Z1637 96),Z2365,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z3973,Z896,Z896⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1126 7),Z4062,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1874 u5 5),(R u57 Z2490 57)⟩,⟨⟨(R u107 Z507 107),Z3691,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),Z2061,(R u53 Z2719 53)⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,(R u107 (R u100 Z2257 100) 107),Z2889⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z3299 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3997,Z947,Z947⟩,Z1687,Z2398⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3486,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1164,Z4121,Z1164,Z1164⟩,(R u6 Z1923 6),(R u52 Z2542 52)⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,Z1375,(R u121 Z2109 121),Z2764⟩,⟨⟨Z739,Z3903,Z739,Z739⟩,(R u96 Z1522 96),Z2287,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u53 Z1013 53),Z4015,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1733 100),(R u107 Z2425 107)⟩,⟨⟨Z417,Z3569,Z417,Z417⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),(R Z2592 u122 122)⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,(R u96 Z1412 96),Z2154,(R Z2804 u117 117)⟩,⟨⟨(R u1 Z802 1),Z3927,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 (R u91 Z1567 91) 96),Z2328,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1079,Z4040,Z1079,Z1079⟩,(R u100 Z1826 100),Z2463⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,Z1274,(R u71 Z2002 71),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),(R (R u107 Z2219 107) u123 123),Z2837⟩,⟨⟨Z854,Z3947,Z854,Z854⟩,(R u96 Z1623 96),Z2346,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3259 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z3977,Z911,Z911⟩,(R u1 Z1655 1),Z2377⟩,⟨⟨(R u71 Z308 71),Z3437,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3703,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u91 Z1351 91),(R u57 Z2074 57),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u7 Z706 7),Z3883,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1508 96),Z2262,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3303 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z4001,Z978,Z978⟩,Z1710,Z2411⟩,⟨⟨Z368,Z3505,Z368,Z368⟩,⟨(R Z1187 u32 32),Z4134,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1935 70),Z2548⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,Z1395,Z2122,Z2771⟩,⟨⟨(R Z763 u32 32),Z3907,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1532,(R Z2300 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3327,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,(R (R Z1768 u36 36) u43 43),Z2436⟩,⟨⟨Z427,Z3585,Z427,Z427⟩,⟨(R u121 Z1249 121),Z4154,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),Z2632⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,Z1416,(R Z2166 u122 122),(R u53 Z2809 53)⟩,⟨⟨(R u65 Z821 65),Z3933,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1572 91),Z2332,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1836 100),Z2468⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,Z1286,Z2011,(R u52 Z2660 52)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2223,Z2841⟩,⟨⟨Z868,Z3957,Z868,Z868⟩,(R u96 Z1627 96),Z2357,(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3981,Z928,Z928⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z549,Z3710,Z549,Z549⟩,(R u91 Z1360 91),(R u121 (R u107 Z2093 107) 121),(R u53 Z2755 53)⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R u100 Z2266 100),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3307,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z999 u116 116),Z4007,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u100 Z1720 100),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u96 Z1198 96),Z4139,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1944 70),(R u52 Z2557 52)⟩,⟨⟨Z587,Z3763,Z587,Z587⟩,(R u91 Z1404 91),Z2132,Z2793⟩,⟨⟨(R u96 Z775 96),Z3917,(R u96 Z775 96),(R u96 Z775 96)⟩,(R (R Z1555 u27 27) u32 32),Z2306,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3335,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4028,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1775 100),Z2442⟩,⟨⟨Z434,Z3596,Z434,Z434⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4162,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1979,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3829,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R u107 Z2198 107),Z2815⟩,⟨⟨(R u65 Z830 65),Z3937,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1578 91),Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1849 100) u116 116),Z2476⟩,⟨⟨Z469,Z3661,Z469,Z469⟩,(R Z1294 u58 58),Z2039,(R u52 (R Z2673 u36 36) 52)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1478,Z2242,(R Z2854 u117 117)⟩,⟨⟨Z878,Z3963,Z878,Z878⟩,(R u96 Z1634 96),Z2361,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),Z3987,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3471,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩,⟨⟨Z553,Z3733,Z553,Z553⟩,(R (R u91 Z1371 91) u123 123),(R u121 (R u107 Z2102 107) 121),(R u53 Z2759 53)⟩,⟨⟨(R u71 Z729 71),Z3899,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3311,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1003 u116 116),Z4011,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1725,(R u107 Z2420 107)⟩,⟨⟨(R u65 Z402 65),Z3563,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1212,Z4144,Z1212,Z1212⟩,(R u70 Z1950 70),Z2586⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 (R u91 Z1408 91) 96),(R Z2141 u58 58),(R Z2800 u117 117)⟩,⟨⟨Z787,Z3923,Z787,Z787⟩,(R u96 Z1563 96),Z2324,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1783 107),(R Z2459 u64 64)⟩,⟨⟨Z443,Z3611,Z443,Z443⟩,⟨Z1269,Z4166,Z1269,Z1269⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1439,(R u107 Z2205 107),(R u53 Z2820 53)⟩,⟨⟨(R u65 Z837 65),Z3943,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1618 96),Z2341,Z3186⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3415,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,(R u53 Z1858 53),Z2485⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3675,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1309,(R u100 Z2048 100),(R u53 Z2706 53)⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1486,(R u107 Z2253 107),Z2859⟩,⟨⟨Z886,Z3967,Z886,Z886⟩,(R u96 Z1638 96),Z2366,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3974,Z898,Z898⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3696,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R Z1319 u122 122),Z2064,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,(R u107 (R u100 Z2258 100) 107),Z2894⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z3300 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1693,(R Z2407 u43 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1167,Z4122,Z1167,Z1167⟩,(R u6 Z1924 6),(R u52 Z2544 52)⟩,⟨⟨Z575,Z3749,Z575,Z575⟩,Z1389,Z2117,Z2767⟩,⟨⟨Z746,Z3904,Z746,Z746⟩,(R u96 Z1523 96),Z2291,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u53 Z1019 53),Z4016,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1736,(R u107 Z2427 107)⟩,⟨⟨Z421,Z3570,Z421,Z421⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z616,Z3795,Z616,Z616⟩,(R u96 Z1413 96),Z2161,Z2806⟩,⟨⟨(R u1 Z804 1),Z3928,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1569 96),Z2329,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1827 100),Z2464⟩,⟨⟨Z454,Z3633,Z454,Z454⟩,Z1275,(R u71 Z2003 71),(R u52 Z2654 52)⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,(R Z1453 u61 61),(R (R u107 Z2220 107) u123 123),Z2838⟩,⟨⟨Z856,Z3948,Z856,Z856⟩,(R u96 Z1624 96),Z2348,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3260 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u27 27),Z3978,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1658 1),Z2378⟩,⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1901 u69 69) u117 117),(R u57 Z2502 57)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3706,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u91 Z1353 91),(R u57 Z2081 57),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u71 Z714 71),Z3884,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1509 96),(R u100 Z2263 100),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3304,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z4002,Z980,Z980⟩,(R Z1715 u36 36),Z2412⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u96 Z1191 96),Z4136,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1938 70),Z2551⟩,⟨⟨Z579,Z3759,Z579,Z579⟩,(R (R Z1400 u27 27) u32 32),Z2124,Z2790⟩,⟨⟨(R u96 Z768 96),Z3908,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1534,(R Z2301 u61 61),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3328,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,(R (R Z1770 u36 36) u43 43),Z2437⟩,⟨⟨Z428,Z3589,Z428,Z428⟩,⟨(R u121 Z1251 121),Z4155,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1973 7),Z2633⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,(R u96 Z1418 96),(R Z2167 u122 122),(R u53 Z2810 53)⟩,⟨⟨(R u65 Z824 65),Z3934,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1573 91),Z2333,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1846 100) u116 116),Z2469⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,(R Z1291 u58 58),Z2019,(R u52 Z2662 52)⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1475,Z2235,Z2849⟩,⟨⟨Z873,Z3958,Z873,Z873⟩,(R u96 Z1628 96),Z2358,(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z929 91),Z3982,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u71 Z313 71),Z3458,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4089,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R u121 Z2516 121)⟩,⟨⟨Z550,Z3712,Z550,Z550⟩,(R u91 Z1362 91),(R u121 Z2096 121),(R u53 Z2756 53)⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R u100 Z2267 100),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z3308 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1000 u116 116),Z4008,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u100 Z1721 100),Z2416⟩,⟨⟨(R u1 Z386 1),Z3531,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u96 Z1200 96),Z4140,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1946 70),Z2560⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,(R u91 Z1405 91),Z2135,Z2794⟩,⟨⟨(R u96 Z777 96),Z3918,(R u96 Z777 96),(R u96 Z777 96)⟩,(R (R Z1559 u27 27) u32 32),Z2309,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3337,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,(R u107 (R u100 Z1777 100) 107),Z2446⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4163,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z1988 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1430,(R u107 Z2200 107),(R u53 Z2817 53)⟩,⟨⟨(R u65 Z832 65),Z3938,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1579 91),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1850 100) u116 116),Z2482⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,(R Z1295 u58 58),(R u100 Z2042 100),(R u53 Z2701 53)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1479,(R u107 Z2250 107),(R Z2855 u117 117)⟩,⟨⟨Z880,Z3964,Z880,Z880⟩,(R u96 Z1635 96),Z2362,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3988,Z937,Z937⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3472,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,(R (R u91 Z1372 91) u123 123),(R u121 (R u107 Z2104 107) 121),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z730 71),Z3900,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1518 96),Z2280,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z4012,Z1004,Z1004⟩,Z1727,(R u107 Z2421 107)⟩,⟨⟨(R u65 Z403 65),Z3564,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1216,Z4145,Z1216,Z1216⟩,(R u70 Z1951 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1409 91),(R Z2142 u58 58),(R Z2801 u117 117)⟩,⟨⟨Z792,Z3924,Z792,Z792⟩,(R u96 Z1564 96),Z2325,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3352,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R Z2460 u64 64)⟩,⟨⟨Z448,Z3613,Z448,Z448⟩,⟨Z1270,Z4167,Z1270,Z1270⟩,(R u71 Z1997 71),(R u52 Z2648 52)⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R u107 Z2209 107),(R u53 Z2821 53)⟩,⟨⟨Z840,Z3944,Z840,Z840⟩,(R u96 Z1619 96),Z2342,Z3193⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3417,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u53 Z1860 53),Z2486⟩,⟨⟨(R u91 Z503 91),Z3686,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1312,(R u100 Z2049 100),(R u53 Z2707 53)⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1487,(R u107 (R u100 Z2254 100) 107),(R Z2883 u64 64)⟩,⟨⟨Z889,Z3968,Z889,Z889⟩,(R u96 Z1639 96),Z2367,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3257,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3975,Z902,Z902⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨(R u71 Z302 71),Z3433,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z512 91),Z3697,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1320 u122 122),(R u57 Z2070 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R u107 Z2259 107),Z2895⟩⟩,⟨⟨⟨Z35,Z3301,Z35,Z35⟩,⟨(R u52 Z966 52),Z3999,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1698,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1176,Z4132,Z1176,Z1176⟩,(R u6 Z1925 6),(R u52 Z2545 52)⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,Z1390,Z2119,Z2768⟩,⟨⟨Z752,Z3905,Z752,Z752⟩,Z1525,(R Z2297 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u53 Z1022 53),Z4018,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1744,Z2432⟩,⟨⟨Z424,Z3581,Z424,Z424⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,(R u96 Z1414 96),(R Z2164 u122 122),(R u53 Z2807 53)⟩,⟨⟨(R u1 Z808 1),Z3931,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1570 96),Z2330,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1830 100),Z2465⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,Z1277,(R u71 Z2004 71),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R (R u107 Z2221 107) u123 123),Z2839⟩,⟨⟨Z860,Z3951,Z860,Z860⟩,(R u96 Z1625 96),Z2351,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3262 u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3979,Z925,Z925⟩,(R u1 Z1659 1),Z2379⟩,⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1902 u69 69) u117 117),(R u57 Z2503 57)⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,(R u91 Z1356 91),(R u57 Z2083 57),Z2753⟩,⟨⟨(R u71 Z717 71),Z3885,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1510 96),(R u100 Z2264 100),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3305 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z989,Z4003,Z989,Z989⟩,(R Z1716 u36 36),(R u107 Z2413 107)⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u96 Z1194 96),Z4137,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1940 70),(R u52 Z2553 52)⟩,⟨⟨Z580,Z3760,Z580,Z580⟩,(R u96 (R u91 Z1402 91) 96),Z2126,Z2791⟩,⟨⟨(R u96 Z771 96),Z3911,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1549,(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3331,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,(R u100 Z1773 100),Z2439⟩,⟨⟨Z431,Z3591,Z431,Z431⟩,⟨(R u121 Z1252 121),Z4156,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2636⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1419 96),(R Z2168 u122 122),Z2811⟩,⟨⟨(R u65 Z826 65),Z3935,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,Z2334,Z3178⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4047,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1847 100),Z2470⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,(R Z1292 u58 58),Z2025,(R u52 Z2665 52)⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1476,Z2236,Z2850⟩,⟨⟨Z875,Z3961,Z875,Z875⟩,(R u96 Z1629 96),Z2359,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z3983,Z931,Z931⟩,(R u65 Z1675 65),Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3469,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R u121 Z2522 121)⟩,⟨⟨Z551,Z3713,Z551,Z551⟩,(R u91 Z1365 91),(R u121 Z2098 121),(R u53 Z2757 53)⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,Z2268,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z3309 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1001 u116 116),Z4009,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u100 Z1722 100),Z2418⟩,⟨⟨(R u65 Z396 65),Z3534,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u96 Z1204 96),Z4141,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1947 70),(R Z2566 u58 58)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,(R u96 (R u91 Z1406 91) 96),(R Z2138 u58 58),Z2796⟩,⟨⟨(R u96 Z781 96),Z3921,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 (R u91 Z1561 91) 96),Z2311,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3339,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1778 100),(R Z2456 u64 64)⟩,⟨⟨Z440,Z3609,Z440,Z440⟩,⟨(R u121 Z1260 121),Z4164,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3833,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,(R u107 Z2201 107),(R u53 Z2818 53)⟩,⟨⟨(R u65 Z834 65),Z3940,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1615 96),Z2339,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1851 100) u116 116),Z2483⟩,⟨⟨Z473,Z3665,Z473,Z473⟩,Z1296,(R u100 Z2043 100),(R u53 Z2703 53)⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1480,(R u107 (R u100 Z2251 100) 107),(R Z2856 u117 117)⟩,⟨⟨Z882,Z3965,Z882,Z882⟩,(R u96 Z1636 96),Z2363,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3297 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z3993,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3477,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,Z4119,Z1158,Z1158⟩,(R u6 Z1920 6),(R Z2537 u117 117)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,(R (R u91 Z1373 91) u123 123),(R u121 (R u107 Z2106 107) 121),(R u53 Z2761 53)⟩,⟨⟨(R u71 Z732 71),Z3901,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1519 96),Z2281,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u53 Z1008 53),Z4013,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1730 100),Z2422⟩,⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z4146,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1952,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z607,Z3786,Z607,Z607⟩,(R u91 Z1410 91),(R Z2143 u58 58),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 (R u91 Z1565 91) 96),Z2326,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1786 107),(R Z2461 u64 64)⟩,⟨⟨Z450,Z3620,Z450,Z450⟩,Z1271,(R u71 Z1999 71),(R u52 Z2649 52)⟩,⟨⟨(R u6 Z647 6),Z3840,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u107 Z2214 107),Z2823⟩,⟨⟨Z845,Z3945,Z845,Z845⟩,(R u96 Z1621 96),Z2343,Z3194⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3422,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u53 Z1866 53),Z2487⟩,⟨⟨(R u107 Z504 107),Z3689,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1316,Z2051,(R u53 Z2712 53)⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R u107 Z2255 107),Z2887⟩,⟨⟨Z892,Z3971,Z892,Z892⟩,Z1640,Z2368,Z3241⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476229 ok2476229)
