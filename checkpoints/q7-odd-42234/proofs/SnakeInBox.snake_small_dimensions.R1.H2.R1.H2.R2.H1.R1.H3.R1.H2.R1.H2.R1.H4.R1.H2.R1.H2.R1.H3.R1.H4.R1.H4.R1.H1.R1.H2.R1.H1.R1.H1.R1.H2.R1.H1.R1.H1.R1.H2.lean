import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 118210990497987) (lf 130857454854310)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 15906480325) (lf 16980484269)) (node (node (lf 1270064574820999186) (lf 17046683653) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 9150449853405299277976) (lf 123709622509721) (lf 16980484317)) (node (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 12819325111) (lf 139103322218653) (lf 3293463))) (node (node (node (lf 1122437) (lf 3490121) (lf 1122437) (lf 1122437)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 12101532530700077023300) (lf 15638257865)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 12396576851988690042896) (lf 16040960233)) (node (node (lf 6241394717) (lf 15704342535) (lf 6241394717) (lf 6241394717)) (lf 33539064504349) (lf 9150593986187843240088) (lf 70927023841401)) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 140202833862875) (lf 3178789))) (node (node (node (lf 368657) (lf 3424599) (lf 368657) (lf 368657)) (node (lf 7449485359) (lf 16913301628) (lf 7449485359) (lf 7449485359)) (lf 58829174317131) (lf 61030211084363)) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 1744981) (lf 679987)) (node (node (lf 1319067) (lf 15435874321) (lf 1319067) (lf 1319067)) (lf 139101174472891) (lf 122060556427418) (lf 3260675)) (node (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 123709890961617) (lf 3309867))) (node (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (lf 3691421747) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 119307817394327) (lf 14227767301) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 1540278906820018198) (lf 70376865202232)) (node (node (lf 10625756950164750401552) (lf 126454038577176) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 35738356244527) (lf 68725718556749) (lf 3293453)) (node (node (lf 89464347826477860678582280) (lf 126456722931776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907571876035) (lf 15906676933) (lf 3211577)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 117661167575234) (lf 1908841)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 5436465223) (lf 61030076833871)) (node (node (lf 14698127515) (lf 11274616839) (lf 14698127515) (lf 14698127515)) (lf 11584834534455804051482) (lf 123709622493385) (lf 70927023726687)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689398) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 128108608430249)) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552431766) (lf 15101206733) (lf 16040927409)) (node (node (lf 85837127663781805736280084) (lf 10200743953) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 52233044189259) (lf 70927023808577)) (node (node (lf 8412526040113556504708) (lf 116560447045686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115288670369) (lf 17114603743) (lf 3162407))) (node (node (node (lf 630789) (lf 3359067) (lf 630789) (lf 630789)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 59930564976683)) (node (node (lf 12282159251) (lf 10200743941) (lf 12282159251) (lf 12282159251)) (lf 31339638497305) (lf 1531274456545771540) (lf 2040021)) (node (node (lf 1269911) (lf 17046683665) (lf 1269911) (lf 1269911)) (lf 139100906021021) (lf 53332555817045) (lf 3416479)) (node (node (lf 126455112851618) (lf 15302344762) (lf 126455112851618) (lf 126455112851618)) (lf 97322144410151951708749891) (lf 1013431976714764496) (lf 3391797))) (node (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (lf 3959873587) (lf 7315529805) (lf 68726792478797)) (node (node (lf 101715631349897) (lf 14630469637) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 122609976533143) (lf 70376865202232)) (node (node (lf 12953329817) (lf 139648178307096) (lf 12953329817) (lf 12953329817)) (lf 34638576148527) (lf 123709890978005) (lf 3244303)) (node (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (lf 7822338331541218279556) (lf 57731273482311) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 119861129461846) (lf 102266125508770) (lf 102266125508770)) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 34638441930775) (lf 6375989323) (lf 69826438291535)) (node (node (lf 14698373275) (lf 12885426183) (lf 14698373275) (lf 14698373275)) (lf 104466222637210) (lf 119311307448473) (lf 1720445434923434046)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (lf 70922862583869) (lf 69825498701903) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 3506557) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813353) (lf 6107603027) (lf 130857723298000)) (node (node (lf 14832345243) (lf 12482723857) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 50033349713947) (lf 70926889394241)) (node (node (lf 30239724216359) (lf 15302311990) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305052832) (lf 17114587351) (lf 3375401))) (node (node (node (lf 9887797121271134814212) (lf 3490139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 35737416622121) (lf 138555109113976) (lf 35737416622121) (lf 35737416622121)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 14832804037) (lf 2072757)) (node (node (lf 1826967) (lf 102264782405656) (lf 1826967) (lf 1826967)) (lf 139101174472877) (lf 51133398294557) (lf 3547567)) (node (node (lf 26940786663461) (lf 138550948364346) (lf 26940786663461) (lf 26940786663461)) (lf 111063963566275) (lf 1013431976446263456) (lf 3522869))) (node (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 14027432139) (lf 15906726117)) (node (node (lf 7969822186296669536392) (lf 1867781) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 999917878962077846) (lf 70926889492573)) (node (node (lf 123705863938201) (lf 109962437656616) (lf 123705863938201) (lf 123705863938201)) (lf 11732417495893935570990) (lf 121510733455565) (lf 3178773)) (node (node (lf 8560081976655523119240) (lf 123158724870216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 13208364209916567371846) (lf 3195197)))) (node (node (node (node (lf 73733) (lf 3375433) (lf 73733) (lf 73733)) (node (lf 3020251173) (lf 128657222615126) (lf 3020251173) (lf 3020251173)) (lf 57729259986953) (lf 15638257893)) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11437260579666835947542) (lf 7449862223) (lf 17114718443)) (node (node (lf 1946378261) (lf 14630469639) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 136904298930329) (lf 17114710206)) (node (node (lf 95119098552483) (lf 126455917625396) (lf 95119098552483) (lf 95119098552483)) (lf 70922862567457) (lf 69825364418639) (lf 3211553))) (node (node (node (lf 92369178402948) (lf 3490133) (lf 92369178402948) (lf 92369178402948)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 35737953558553) (lf 5839151171) (lf 130857454665904)) (node (node (lf 12684861589) (lf 14362001425) (lf 12684861589) (lf 12684861589)) (lf 95509714830349899919622172) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 12987084341976450695200) (lf 3522857))) (node (node (node (lf 112161730035844) (lf 3211615) (lf 112161730035844) (lf 112161730035844)) (lf 11879686313) (lf 128657491845314) (lf 13355938164155175485482)) (node (node (lf 10330428900450345598996) (lf 12482723845) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107974313) (lf 52232641470487) (lf 1135043460841767092)) (node (node (lf 53328528777241) (lf 117657945423896) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 68725987057749) (lf 3178765)) (node (node (lf 57727112224777) (lf 117660629778496) (lf 57727112224777) (lf 57727112224777)) (lf 46734412161093) (lf 6913024035) (lf 3473719))) (node (node (node (lf 3422740499) (lf 3309929) (lf 3422740499) (lf 3422740499)) (lf 33538661834789) (lf 14027432133) (lf 16980484325)) (node (node (lf 32437539397651) (lf 16643981317) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 136903762043093) (lf 1711438235534458972)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 140200686117051) (lf 123709890928845) (lf 3162391)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 13208364209366475784230) (lf 3309887))))) (node (node (node (node (node (lf 286727) (lf 3522881) (lf 286727) (lf 286727)) (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 1270064576834265106) (lf 17046741118) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1531963) (lf 136903762043081) (lf 16980484285)) (node (node (lf 3422904355) (lf 138549740404776) (lf 3422904355) (lf 3422904355)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3375385))) (node (node (node (lf 1220741) (lf 3162443) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 15302606938) (lf 7315234853) (lf 7315234853)) (lf 12101424440460528091144) (lf 15638257833)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 104465954168998) (lf 12396644407632502292496) (lf 16040960209)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 9150562459341049888920) (lf 70927023841377)) (node (node (lf 125906229469349) (lf 102266795671606) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389105) (lf 15101321435) (lf 3227941))) (node (node (node (lf 630801) (lf 3473751) (lf 630801) (lf 630801)) (node (lf 3154468903) (lf 17047519358) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 61030211084331)) (node (node (lf 12282175639) (lf 3211649) (lf 12282175639) (lf 12282175639)) (lf 35737953542185) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 1319063) (lf 15704342545) (lf 1319063) (lf 1319063)) (lf 103916399665325) (lf 120960977551514) (lf 3293443)) (node (node (lf 127005875314855) (lf 117660227125306) (lf 127005875314855) (lf 127005875314855)) (lf 5570617411) (lf 123709890961569) (lf 3178801))) (node (node (node (lf 1216014783430656006) (lf 3408225) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 3959857203) (lf 7315497035) (lf 129758144315562)) (node (node (lf 88520954912905) (lf 14228168788) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184567) (lf 1540282755446259734) (lf 8590925880)) (node (node (lf 10625756967207516209168) (lf 128653061865496) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 69823350956091) (lf 68725718556701) (lf 3326221)) (node (node (lf 89464347826477860678565896) (lf 128655746220096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840344261) (lf 1062977070777794724) (lf 3227961)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 126457260597442) (lf 66527500755017)) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 6376005711) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 12080021511) (lf 120409073885339) (lf 120409073885339)) (lf 11584825526706189451290) (lf 136904298930389) (lf 70927023726655)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 69825498701915) (lf 3522841))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 16712016101)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465886920854) (lf 15101206729) (lf 16040730801)) (node (node (lf 10805813403) (lf 11274616849) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 52233044189211) (lf 70927023611969)) (node (node (lf 8412526040113757855876) (lf 117659958689846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7121298999747529801888) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 368669) (lf 3391835) (lf 368669) (lf 368669)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 61030076801099)) (node (node (lf 14429642899) (lf 10201636888) (lf 14429642899) (lf 14429642899)) (lf 66524279119913) (lf 1531270608053633044) (lf 2039989)) (node (node (lf 1564827) (lf 92369177608216) (lf 1564827) (lf 1564827)) (lf 106115557138605) (lf 68725987057755) (lf 3449251)) (node (node (lf 126456052383911) (lf 126456320278586) (lf 126456052383911) (lf 126456052383911)) (lf 13356277955) (lf 8302034753247350751392) (lf 3424565))) (node (node (node (lf 663569) (lf 3359079) (lf 663569) (lf 663569)) (lf 3691405347) (lf 6241755205) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 14630821978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 122060287959238) (lf 16711884985)) (node (node (lf 15100813465) (lf 98967321215016) (lf 15100813465) (lf 15100813465)) (lf 69823216705591) (lf 123709890977997) (lf 3260687)) (node (node (lf 101716705222821) (lf 116561655005256) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 61029942616135) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 128654404575394) (lf 123159664394326) (lf 128654404575394) (lf 128654404575394)) (lf 57729259987013) (lf 1621361843598311496)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 31339772698647) (lf 7449731147) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 13422362631) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 136903762026649) (lf 1720445434923302974)) (node (node (lf 29139809902627) (lf 119858847760436) (lf 29139809902627) (lf 29139809902627)) (lf 35738356228129) (lf 52232909938767) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 16712016073)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 5704933443) (lf 130857723297968)) (node (node (lf 10805813397) (lf 12885426193) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 12765570287955625001034) (lf 70926620958785)) (node (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 869299194036617376) (lf 1843297) (lf 3408169))) (node (node (node (lf 1417373) (lf 3195229) (lf 1417373) (lf 1417373)) (node (lf 11215841098488869093392) (lf 139654620758136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 31337759301653) (lf 12080685108) (lf 31337759301653) (lf 31337759301653)) (lf 66524279021593) (lf 14832803989) (lf 1876181)) (node (node (lf 1827007) (lf 105563317338136) (lf 1827007) (lf 1827007)) (lf 139101174472861) (lf 68725718605901) (lf 3383707)) (node (node (lf 31338833174565) (lf 139650460008506) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 1013430876934635680) (lf 3359031))) (node (node (node (lf 3422724115) (lf 3506535) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 13758980293) (lf 16980484331)) (node (node (lf 7969822190145161576584) (lf 1867909) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 122060220711062) (lf 70926889492541)) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (lf 11732696719620923932718) (lf 121510733455517) (lf 3195157)) (node (node (lf 8560118005452542083208) (lf 15302459464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 13208364209916567371814) (lf 3277117)))) (node (node (node (node (lf 172037) (lf 3408201) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 57729796874309) (lf 128108608659657)) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437233557518980268054) (lf 1712209) (lf 17114718439)) (node (node (lf 4093878299) (lf 15033171975) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 136903761928345) (lf 17114579134)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241712) (lf 12913153249393756520526) (lf 3244321))) (node (node (node (lf 109961364447364) (lf 3539285) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488486564) (lf 15436906598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 9150634525732254580904)) (node (node (lf 10256777044238822162438) (lf 3441023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 66524816023607) (lf 5839151123) (lf 129757943038128)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 106115557187765) (lf 121510733373595) (lf 3195139)) (node (node (lf 88858040197222780681601030) (lf 139650191573046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 106390194929471084095471648) (lf 3162411))) (node (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (lf 12953460909) (lf 1679437) (lf 131407411765419)) (node (node (lf 10330428896601853558792) (lf 12885426181) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107974297) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 53330676293661) (lf 119856968712216) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 53332555767837) (lf 3195149)) (node (node (lf 89462576903014139050622984) (lf 119859653066816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953832472922519257092) (lf 7181459523) (lf 3506487))) (node (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 33538661834773) (lf 14832771277) (lf 15906676941)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 119311441764505) (lf 1711438235534458940)) (node (node (lf 2885984291) (lf 15302197288) (lf 2885984291) (lf 2885984291)) (lf 12953575607) (lf 139103322218709) (lf 3211543)) (node (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 128108608413863) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 15302557780) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 127558852591782)) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 10537361555) (lf 139271) (lf 10537361555) (lf 10537361555)) (lf 33539064487979) (lf 119311441666201) (lf 139104060407996)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 9298167940976408625308) (lf 3408153))) (node (node (node (lf 1351813) (lf 3195211) (lf 1351813) (lf 1351813)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 12101532526851584983048) (lf 136904835915977)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168982) (lf 123709085556937) (lf 16040960177)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 9150593986187708924056) (lf 70927023841345)) (node (node (lf 6641602578041397330052) (lf 105565330604086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 140202833862871) (lf 3260709))) (node (node (node (lf 237573) (lf 3490135) (lf 237573) (lf 237573)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 59930565173323)) (node (node (lf 14429659287) (lf 57349) (lf 14429659287) (lf 14429659287)) (lf 35737953542169) (lf 51132995510293) (lf 2072825)) (node (node (lf 1564833) (lf 16643981329) (lf 1564833) (lf 1564833)) (lf 103916399665309) (lf 122060489179290) (lf 3326211)) (node (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 123709890896033) (lf 3309873))) (node (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (lf 3557187619) (lf 5436448837) (lf 130857655943338)) (node (node (lf 119307280490633) (lf 14362001413) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 12617996332616565440534) (lf 8121024568)) (node (node (lf 10805813401) (lf 136349643374616) (lf 10805813401) (lf 10805813401)) (lf 69823350956087) (lf 105180088500219139439820828) (lf 3162383)) (node (node (lf 97318121824421) (lf 136352327729216) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 1892455) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 126458200121538) (lf 66527500754985)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 7449747535) (lf 69826438324303)) (node (node (lf 12550627475) (lf 12214255623) (lf 12550627475) (lf 12550627475)) (lf 11584834533905444192282) (lf 123709622493337) (lf 70927023595583)) (node (node (lf 11476983971) (lf 109963242962996) (lf 11476983971) (lf 11476983971)) (lf 35738356260921) (lf 53332690001999) (lf 3162395))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 15638241481)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 123159329734856) (lf 15906709713)) (node (node (lf 10537361557) (lf 12080021521) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 51133398278171) (lf 70926889590881)) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 869299194305118384) (lf 14967070935) (lf 3227943))) (node (node (node (lf 630813) (lf 3440987) (lf 630813) (lf 630813)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 118209782145171) (lf 11274616837) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119897) (lf 12544200348022960848916) (lf 2072805)) (node (node (lf 1826971) (lf 98966247473176) (lf 1826971) (lf 1826971)) (lf 106115557138589) (lf 51133398294605) (lf 3482023)) (node (node (lf 126456052375714) (lf 128655343566906) (lf 126456052375714) (lf 126456052375714)) (lf 13624713411) (lf 1013431976714764448) (lf 3473717))) (node (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 7315497029) (lf 1639370194860736556)) (node (node (lf 7969714099905612644488) (lf 15033171973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 122060287959190) (lf 136904768684216)) (node (node (lf 15101075617) (lf 100066832859176) (lf 15101075617) (lf 15101075617)) (lf 69823216705583) (lf 139103322218715) (lf 3293455)) (node (node (lf 101716705222793) (lf 117661166649416) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 57731273252903) (lf 3506491)))) (node (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 128655344107691) (lf 15302574166) (lf 128655344107691) (lf 128655344107691)) (lf 40136939708425) (lf 1621353597059530792)) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 34638307680279) (lf 6375989319) (lf 13503516619794991923246)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 136904298930377) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 69825364451415) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 16712016041)) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 5704933395) (lf 1071986469257216176)) (node (node (lf 12684894365) (lf 13422362641) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 12765570287955625000986) (lf 14167680482238152835136)) (node (node (lf 56628540153895) (lf 128655075131446) (lf 56628540153895) (lf 56628540153895)) (lf 869298094524989600) (lf 12987084341976450695248) (lf 3424553))) (node (node (node (lf 1679517) (lf 3277149) (lf 1679517) (lf 1679517)) (node (lf 11215908654132681342992) (lf 139654889193596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119860459299010) (lf 13355938164705535279146)) (node (node (lf 31338296188951) (lf 12214255621) (lf 31338296188951) (lf 31338296188951)) (lf 94300641436780481776779288) (lf 1761367) (lf 1876149)) (node (node (lf 999903581619568790) (lf 109961363914776) (lf 999903581619568790) (lf 999903581619568790)) (lf 9298023808194401697964) (lf 68725718605853) (lf 3227913)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (lf 46734143692867) (lf 7181492323) (lf 3408183))) (node (node (node (lf 5570207763) (lf 3539303) (lf 5570207763) (lf 5570207763)) (lf 33538930286643) (lf 14832738507) (lf 15906726093)) (node (node (lf 7969822190145161560200) (lf 15435874309) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 123709622509781) (lf 70926889361469)) (node (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 139103053766861) (lf 3227925)) (node (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 13208337187768711561254) (lf 3162431)))) (node (node (node (node (lf 303109) (lf 3424585) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579666835849238) (lf 53331750412361) (lf 140203773485287)) (node (node (lf 6241361947) (lf 1867783) (lf 6241361947) (lf 6241361947)) (lf 68723839311931) (lf 9150593986187843240136) (lf 140203706269886)) (node (node (lf 125905424130211) (lf 136351522422836) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241696) (lf 12913288357932669026382) (lf 3277089))) (node (node (node (lf 109962438189188) (lf 3359063) (lf 109962438189188) (lf 109962438189188)) (node (lf 3288719399) (lf 15705342058) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (lf 31339772715033) (lf 6107586627) (lf 811091)) (node (node (lf 14832607389) (lf 15033171985) (lf 14832607389) (lf 14832607389)) (lf 106115557187757) (lf 122060556427466) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 12987084341976450596896) (lf 3244331))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 12953460905) (lf 5436448843) (lf 130857723322570)) (node (node (lf 10330428900450345582600) (lf 12885991488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614297269) (lf 12617996332616565440534) (lf 70926621024313)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 68725987057741) (lf 3244301)) (node (node (lf 89464347826477860678582308) (lf 123158187999296) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 7181459491) (lf 3522871))) (node (node (node (lf 3422773267) (lf 3391851) (lf 3422773267) (lf 3422773267)) (lf 33538930286613) (lf 15906513101) (lf 15906676909)) (node (node (lf 50031738707987) (lf 16912449541) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405433594008) (lf 123709622509769) (lf 1711438235534327868)) (node (node (lf 6644080675) (lf 126455112319016) (lf 6644080675) (lf 6644080675)) (lf 140200686117047) (lf 123709890928797) (lf 3227927)) (node (node (lf 58827026554915) (lf 139651399532616) (lf 58827026554915) (lf 58827026554915)) (lf 98530627489893313900199942) (lf 131407143297191) (lf 3375425))))) (node (node (node (node (node (lf 548883) (lf 3457347) (lf 548883) (lf 548883)) (node (lf 10994736881380318609451) (lf 126458065109076) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 84672462880915) (lf 3244397) (lf 84672462880915) (lf 84672462880915)) (lf 11363464596172608667668) (lf 5436465227) (lf 69826438324327)) (node (node (lf 12550643867) (lf 10200743943) (lf 12550643867) (lf 12550643867)) (lf 11584834534455804051498) (lf 136903762043033) (lf 2089087)) (node (node (lf 87650737709102135901454371) (lf 100067638165556) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325175) (lf 1826911) (lf 3473689))) (node (node (node (lf 1613957) (lf 3260747) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023240) (lf 136904835915945)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101167352037526) (lf 14027432137) (lf 16040927441)) (node (node (lf 6241624093) (lf 17046683655) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 1794139) (lf 70927023808609)) (node (node (lf 8412490009117514285188) (lf 109963377180726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557105825) (lf 15101321431) (lf 3309861))) (node (node (node (lf 368645) (lf 3539287) (lf 368645) (lf 368645)) (node (lf 7449468971) (lf 138553901154406) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 118209782161559) (lf 139269) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 1531274456545771588) (lf 2040037)) (node (node (lf 1826977) (lf 16912449553) (lf 1826977) (lf 1826977)) (lf 139100906021037) (lf 1810525) (lf 3350935)) (node (node (lf 100066833784994) (lf 123157785346106) (lf 100066833784994) (lf 100066833784994)) (lf 6644392003) (lf 123709622460577) (lf 3375413))) (node (node (node (lf 270353) (lf 3490145) (lf 270353) (lf 270353)) (lf 3557187603) (lf 6241787981) (lf 1941613)) (node (node (lf 119309428007061) (lf 14362386518) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297257) (lf 119311441649815) (lf 70376865202232)) (node (node (lf 15100813469) (lf 138548666662936) (lf 15100813469) (lf 15100813469)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 3211535)) (node (node (lf 101716705222823) (lf 138551351017536) (lf 101716705222823) (lf 101716705222823)) (lf 125908377247941) (lf 61029942616163) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 57731273269289)) (node (node (lf 46732801122323) (lf 3309935) (lf 46732801122323) (lf 46732801122323)) (lf 34638441930791) (lf 5302214727) (lf 69826438324271)) (node (node (lf 14698111123) (lf 12482723847) (lf 14698111123) (lf 14698111123)) (lf 104466222637226) (lf 136903762026697) (lf 1720445434923434078)) (node (node (lf 93469629776035) (lf 116560312827956) (lf 93469629776035) (lf 93469629776035)) (lf 35738356260897) (lf 69825498701911) (lf 3195163))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 15302656096) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 15638241449)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 5839167571) (lf 15638077617)) (node (node (lf 12684861595) (lf 12214255633) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 52232909905995) (lf 70926889590849)) (node (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305118368) (lf 17114587355) (lf 3309863))) (node (node (node (lf 630829) (lf 3473755) (lf 630829) (lf 630829)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 58830516477995)) (node (node (lf 14429905047) (lf 11275378728) (lf 14429905047) (lf 14429905047)) (lf 66524816023593) (lf 1531274456545656852) (lf 2072789)) (node (node (lf 1564823) (lf 100065759117336) (lf 1564823) (lf 1564823)) (lf 139101174472885) (lf 68725718605909) (lf 3514795)) (node (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 1013431976714698912) (lf 3506485))) (node (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 7315628109) (lf 1639378441399271468)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 118761685827734) (lf 2072701)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672815) (lf 123709890977949) (lf 3326223)) (node (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47833655337027) (lf 61029808365607) (lf 3522875)))) (node (node (node (node (lf 106663500726404) (lf 3342663) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 57729796874311) (lf 1621361843598065704)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835947558) (lf 7449731143) (lf 16040943847)) (node (node (lf 2214830107) (lf 14362001415) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 123709622395033) (lf 17114710238)) (node (node (lf 10773096719422698307588) (lf 15302295604) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738222010401) (lf 69825364451407) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3473749) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 10256632912558071889926) (lf 3383707) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 35737953558569) (lf 6107619411) (lf 130857723101360)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 95507501207548606221221916) (lf 12765561280206010400794) (lf 3162371)) (node (node (lf 56628540137507) (lf 136351656640566) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 1679533) (lf 3342685) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 128656552321218) (lf 13355929156955920744490)) (node (node (lf 31338296188949) (lf 12214902838) (lf 31338296188949) (lf 31338296188949)) (lf 106115288719541) (lf 52232641470535) (lf 1745077)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 53332555767885) (lf 3326217)) (node (node (lf 31338833174537) (lf 116561118134336) (lf 31338833174537) (lf 31338833174537)) (lf 46734412128323) (lf 6913024067) (lf 3424567))) (node (node (node (lf 1812127763) (lf 3228009) (lf 1812127763) (lf 1812127763)) (lf 31339638579221) (lf 15906480331) (lf 15906726061)) (node (node (lf 1269787) (lf 15704342533) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 119311441764553) (lf 68726792364093)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 12953575611) (lf 139103053766813) (lf 3277077)) (node (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3277119)))) (node (node (node (node (lf 565253) (lf 3457353) (lf 565253) (lf 565253)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 57729259970569) (lf 16712016103)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579116744491030) (lf 53331750395977) (lf 139654017663206)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 8265118743802991411352) (lf 140203706269886)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228420168508112928) (lf 123710025195735) (lf 3359011))) (node (node (node (lf 237585) (lf 3408215) (lf 237585) (lf 237585)) (node (lf 4228259887) (lf 16644866168) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 61030211084387)) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 6107586579) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 1867793) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 999920078253801626) (lf 3227907)) (node (node (lf 100616656707747) (lf 109963645616186) (lf 100616656707747) (lf 100616656707747)) (lf 6644342851) (lf 12987084341976316379168) (lf 3260715))) (node (node (node (lf 385031) (lf 3342687) (lf 385031) (lf 385031)) (lf 105564995944616) (lf 5167996997) (lf 130857723322538)) (node (node (lf 119307280507029) (lf 13422362629) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 1540282755446358038) (lf 8590925928)) (node (node (lf 10625612834976674545680) (lf 15302066200) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 35738356244535) (lf 68725987057693) (lf 3260685)) (node (node (lf 89464347826474012186542088) (lf 15302393920) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 15906709733) (lf 3178809))) (node (node (node (lf 5570256915) (lf 3441003) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608782372) (lf 14832738501) (lf 16980484301)) (node (node (lf 1270046982634954770) (lf 16912523388) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 9150418326558640242840) (lf 136904298930391) (lf 1711436585126035516)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 17114341567) (lf 139103322218701) (lf 3277079)) (node (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 98531217785703672605851654) (lf 130857454854342) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf44538753116a29ba5a8c4a916a12e6e0e181f495bb0d4c56e4b9985be0a8a5cbc48300b216043414b9588fe0fa25c8c40717222e4e06784f2972300542038b8f838e18125c6ca2f09fe28525c5c47f07d52e26164803101b92e1e276842d09e52a060a1814f076121ee2bb8a808a5f1bfc453875310f6224c328852f0d852e161be871a918b145c2e847c9918a1f225c1c4ab0ba52e0630886e496ff0b3c3744b7d89f613ba5bdc40509dd2b9e0ba8ae696f323f436688f096ef09741d64b75858e2d0a5b9c2c70dc52dbe255843a96db0ad43724b438e661b8a598c6110dbd2cae0df82a6903f224440f4aef8c161b7a568c6230c012b361f68606957b0dac5a34ab986ca1c42558c1ad054d2aa637c88df959e229a46cc6990e2d231645587b29067163c3f8c3650e251d265a3873d956a136a1ccc8a110810ce654484da809322dc41e4045956223e45a18044808f018c1b8876b111a1fda022c0490166235455888f9015a0e6446d804512020df438c82a50d360b7c57788f4808b011c02288c7003a006c00c86e30e4e1c8447e86d111a22cac4708b13106620e43a4874f0f0a1f3c06e8287157a058c19c8799114a1fc21ccc049156223e400e801b00321b8c39788fd0da2234436788e1162620cc41c87490e9e1e143e780dd07320a1a27bc3f70be101264728ab111f202b4566804911aa13dc46d873d1202214e1be8b1c8e7b02b455888f911ca2b3402488d509ee236c1668045118e006c00c8001118a1cf43a4878501ba1b8c3938b728e7b007c00e801b0f9220cc55e828311b21b045a584cb05be23844668ab90dc913de166801b003213dc4808b310af60374399815711da16945b68adf11e915ee16686e289ef0b345604049956223e4166801d0036006413082830f921f3c3a4874f0f0a206c41c80dd0dca2ac447c86e3015a2b4446d80491202108e1bf8b1c8093055c0248045118e007c00d87210e4e23f447681630f321cf44298b6f11ea108c55488e08847007c00c84f50af613dc27785d30846237a5b7c60b15b6237a568c15d0e5223b45688b6f12012dce05d816316e31de44518796957318343088ab896df2b9447a4b6d8dca182c57988de96d70b445604b6985a21b8a59bc48b166d2d9e1758b0296cb0bac5734b318f0a1d2441986e30dca1ccc4768b3115ca13f447a860b11bd108e1f6849b08452ae655c88f49613007c00d8b08960b0bac5824aa9899e2aa42b3476f90be1d1e03187470edd2cc65788b3096c70c8c184486b90d622dc40c4b61906622ac4314b5f84c223425aec31906212d6e348870e96b30fb42794b578cf601623dcc7510f711ed645087b496ab1d2c37e4b538cfe1aea5a8c67b0d7529ce33f8a72969f0df457a474b8e961f2a5a6c74b10692d2e1ba82a49693070c3004b478b1e1c4a5a2c4050bfd2d0e1668acc96831c3c59fcacf10c12cf641c86fd0e9e22c2541ca8311692cee2cb868d0e292ce659a87fe966f12343874b3591561f22599c60b0dc92cc64708aa911d22cbe2cf84ec965b2b3c3884b2b8d9e23f23c4c8690f112ca634385f8964f1f4c45b87fc8f1b228c3c64b2589fe13b2591c71309321c42590c5a50e352c7e03181010ece1e3e452878e963b16c438d4b1b8e5a1b8a58cc7210dc52c5e26d84970e1d2c562ca8753116a1c4a589c01f00362c3a588c72f0dc52c3e25784ca8f6f0c7437e474d8e9a1eda586c6c30f8e22dc4494b0b86820c42584c559099d2c1e34d8718960b09741d54b0384ba0eca580c8ab11512bfe56787c695fb070c1534aa9803e006c5544a7186f229c257dc74910d92be6393858b0e252bde2c384ec95eb0b5c1524af389fa12ac2e84af189ea16942764aef95d62332576c7270dc52bae30686e495d316b42794acd959a2342573c25d07692b962d28ade95a3182c46f815d11da13f4371872915a12b8e229854495c315a42a047d18ea21f42562c2f715892b7e34d871695bb0d4402c4adb89fa12ac2d385d095b31d3c41c4ad790722b5643487ce95a722ac4194ad189da16944804acf916e22d2566c6d511e12b2e12e81ee959316ac2794ac78a961bf2562c25d03e92b0e1fa85f095831ca437147ad913e1eb255fc3070fcf1d4c3f34abd84c62aee00e801b05052ae646f84f7880a13da410c74f10412ade1fd84db093217c255ac841114222ea559c8f915631b1c4784aaf880a181240ac89f10292ab62ea86c2955712dc2c983fb09b52aa625884ca89ef13dc27747bf911a1efa553c263064609fa552c7210dc12a8e45b886a90470eec22f844907b6208c45188089543083c3324a9f8d2e199254ec7210e212a6e45b887a95330cb439286fa952f257404a8994952b0a5c2f98a938fb221c64488870837306dc0dc8a6994d20022548c1130a812a3e1bb8310951b02cc14c4a8b836a0a5a544ca8310792a1e241865c950b1d243e4828095071d4c4184a818aea016253fc76714fb014439e875a8e6f1cdc0044a7b812e29e600480510e6e228c3ac4a77801220ac451873694eb22dc3e94a738d020162538c33b062129be1b5871094db0cb437d4a6b880a13aa534c0630e7622943b34a678ece018a3a5c74b115929961e6865c94c70b940794a61818e13ba52fc1c30c09297616389a494b72694167896c94b3295c4d282c7130d295e15a82bb1315) (ReplayFast.packedGroup 6 0x1b0a3b6c8970d851dae44986c28ec7226436143c9900e0f220c3c79f030d04a63ca812880c71db4031475f8ed6018a028c76300a11d763ae80508e8b1d7c02840098e8a00223a1c74300111d063a080088e7f1cfc00441b9805a06e2672c6e31469325e3998b68965317545944c9185f63242632c2e118c902e601580b884ab01a412a425380d2094a0afc06702bd058e033816282c3019c0b0409b8036026a0cbc01d032d02ee01580ba816f00ac05b41bd805a06f20ddc02d03750ff601783fc87ff00bc1ff43db803e0f6a411c01f104500ce00c8032894701ac25144a180d6128201ac0190069026600d8098972b08a464b4027804e2e525c5c0271715029e01180a68153008c05443e9804e0fa2055c023015506ae01281aa87d7009c1f541a9804a06a20d3c025034d069601281a49933008c64c4c5188e631421abc02706ad338e27f84ea99c30574162839c99bf04f42c28cdd80ae0d6a66dc03701e52db61bb8b6c955b173c2e481750a4522564558895155932a650686cd140932960b783b498ff00dc21d4c7585662a325b6c25d16da28143638a0b18ea283c39086cd141931d65b686c714161c6c2d48a03194a1cb41a08a0c96db097463f8c7516da182447182f7075a0ecc36386cb067a05040b48ca899b332bc50548819122220266bc40509fa10d2669c03701e931d65b6860911c6334c19f833d00b209742538c75140933560d081f699a709746524cd184fe1f2e45087ca90fb22ac43e4cbf82560eba3b3c6e314151d6e661868d00c61d9c452875b19a232fa63fca0b140a31fc4d486d51766263a668c66b0cd20142667c14d0621333625b89fe999712a42e74bb78cea19dc02c47658eca018a5b6ccaf14162edc6578a0b18fe26a412e83ad06762db44c74cc9845a084a663c5a10e3533162c3871a98f30fdc63c4c0387ee300a661c55f19830cd437e4cbf8df61be419a83330aba014265ec24d04960a5a65dc091066a0a0265cc36f14fd32de09282808ec3014442e8760996b1654659c4b709b532c62a58a00995f1b1c50245c78b8e1aea23ec6b308fa1ae2656c147076532ae580883e995300ec18b8c9703ed329e2cf84ea8e771cec0044ca599120ec2651c58709e5203644f880c994302241404c9f905a202e452880a993b146c3764c9b8e5a1b7a64cc083025a02a264bc18b0351325601b80ea992706341874c91806e146c0794c8f8a961be2454c8ab11521bea646c1b70bb217ca645c3e30bc532260a08310990f18e428186ec990b1a1c3874c83841e0c3a640c16d0222055263ccc790be131fe16f8b4b02860b7c5814c7d896e280263dc57b12ad31e635e84e098ef12ac35c4c758d762d5e33e8b569023228c4084c7383860a8a638c26906d60c22637ca6f0e2231b61b189a498d707141554c6998522f12622c8ad10ca157c62286fc98831afc620871098cf15fc2c0805898cb0dec631c0c30549318623e84ac98bf1cc456a4c5d856e09a462dc35f052d316644a86c2952b175454a4c57836a312c2f84c55870e1c6a629c26304c2268a58ec38716392fa60a784f297932f245f4883c8ecb228c3b24c51879a115a627c6c317d2136a3bfc063016e1dac446877e989b098c13f4c4b95260a5a624c6970bfd311e5a684c6906b228441a4c41988222f240ec8a11039311608f85b8988717543438bf68fbb20143ee4c4190e217c2401c013010a200a61fc6850cbd30f617a83aa98771c9c36f4c3987ee30de26d85f1186b21c44214c3397e21c3a618c6f9115a2106450884109b530be0e08600985b1b4c2c14ad5865a1bf241cc83915aa0a02615c3630e2130a65f58298984f18b435d47698ed2018a612c4b70b1220f2611c6110dd1308659f85b890cf21a44334c1f8026044c4014c1d896e20f260acc150b71306e19186fc98330e0c38c4c1785762c4260ac04910c1304e30486de982306341094c0f8c121b92606c8df0df9302e37c8c0991be1c3a603c5b90dfa30165808862980717542f84c0184c209fa5ffc35d0e312ff63428718871f0e3c2dc4bfb82ba16e25fcc09505052fde0da85f295f706d436185f315f622525fac29717e722ec3ebc8a10fad2fc645d886f914221ba5f7c0c705c203ca5f6c0c701e52fae42288690fb52fa641f88ab11291d3e14187cf0e9e20e45ef433986722f7a5f3c2d3170120f605984de8ea720c40598753107a137a5f0cbe105012f9634286b497c712bc2634be180921f1a419c72b10652f7e25784c88c0f07143034bdd838a1812401c4570a891d463a8880297b7115c2a14bd98d0e17c25ebc58f0e1d2f565a686fe97a70fdc2fa4bd18d0e17ca5e7c4b90e6d2f360598bcb86be0a623e9c4b3096a29e23c1c7d3116e1e0a5e4c2690d852f1e38786850bfd1056270841501b51cee452873a94ff29fc0314bc5816613825e1c26105312f0632c865308c611225dfc09105012c3e04a8b0e977b0c6c1ce4bbb858e098c18d827e977318a42ff47598eb201425dbc2ad0dc92ed62c385ce97670ad43714bb1895e2ebe04a84c8975b0d741874739859a1b9239bc7390e6d2eae39086de97530fdc26d4ba7855a1b8a5d2c32d0e5e1bf25d1c2cb0dc92e8604a8280973f018c34a876d10ba223a5cec1fb040214d429980fb01fa111c2218a7886af0f3423983ea86ab0d5c0298354916b)) (q (ReplayFast.packedGroup 6 0x36b26d2cda51b5626926dfc097050936966de85271b4a369c49c8dad8ebe299c3c98dbe9b4f141c69b4da598ca244257bc8351b7a1c4c2c38711048e2d1c3e5852704c631346b58d2d0502370c0c980950f221e4c6d28da70f7e141c1028af709da3384063890d0e7d012e2c88559183622b43e588350a4e098c1918dad125624243b28a670f421e3c6de81010096025c142817b032d36b62938dac9b87098c6b582811b83023c0804dad8ab2306c45687cb106a098c1918b091b5a0b2c491894514ce1e3c6de8dbf8202025c14284c90326364a6dec4b5011e13226d6c559183622b441a8b091162219c4538acf0f96098c19186e3189a35ac6968281124625140c9808f1b3d360e6798d831b5a36da6ddc8710ec536e628d86250dd936de3638a2e962f166458b4497892e136a39ec5990e7a2d6a6d6cdad1b6b1b1c4bd4dad86c636b46d9c6c713bd36be31986ec9b5b36b41648daf1b631b1c4af4daf86d636aa6d6c559183622c443388a7159e22b43e5883506c60db41b5826306462aec6268d6b1a5a0a040c9808f012a36b449989111b3d36b66d28dab8d8e36a663289b09b4f245c49c8d9e9b4b24a44838d9e9b070d8c1b6836b06ba1bbc1818d8312f224ac484898112da25bc2ac8c1b114e22c456788670dc615ec156894b091a163c69789749b07360c6d1cce91469360e1b1836d06d60d7437783030ab2306c45388b1159e219c6d082ad05960b24491894513ca26dc4b28d83091b16e438785b502ae12341d783b30eca08c43cb8359022a057a6c1c35d1b0536862ac8c1b1162219c4538acf115a1f2c41a836d04c60c8c6268d6b1a5a2aec1408193011e1b8c49189451b3f366c6b9c5911ae5366e3b28d9b14cd36763108b449b371d641eb873a9b33086c1854d9785c20a9405680c7132236562c78d6e9b2712cc25a873a9b2301dc05d4d8f8eca299c3b4873f0eb2356c1eb4d8d831a084257bc7d511720a6438980ad15ed2ce618d8b389b1712bc50f4d8993d20d7c4dd4d8790722f7a6c2c0c716f714145bd4d838b1e34bc50d4d81861235fe07b85409afb1b3448e4d7b8d9a24fa6bcc3bf109135de3668a3e87af12cc1eb84c69aeb1b8c51f4d73966e16d26b8c6cd13bd338625985db0ed92ce604a8ce116720a02105c20b0cbd35be25784de9adb12bc3b64d6b84c60c8404b82809ad3051c1d84b1f848e2c7a6b3c99f1acb1b344cb4d63905612826b0ca370d9a28ba6afc3d3099535763668a229ab7156c2ab8a7c9ab30b2c696c2631a59355e3668a2a9aab352c6a9ca511aa31b1c5204d4f832606543e94d4d818e0b841524d4b8d9a1b1451f4d49896612d439b4d478aae127a6a2c9830d9a25ea6a1c4bf0e7d350616586e09a7f250448f8a7e9a7b18444f94d3b882216d269cc4fb1a6f031c2764d358bb612f44244d3382be16fa698c1b3035e29a224fc49f0b6934be06382a49a5b0c7c695c19504fd204640888089a5312fc25e8a6899e733cc366899f13061b1c6748a509a1712bc45d88bf106a0e64685876c9a4f1fac4268b9d060d349655a870e9a4702542a484c89a430dac5454d1f86d60a6268ec5d50d0e212468dc8b90e1d346630c85fe9a2f0db453f4d15815a0a92689c0fd14f11dee39d877b016d344603580670b79343e30f85fe9a1b28bc50a85891445342e43384db19fe16d2684c3db0012203a67fc3c509121324263808f0822119467f4d078fba0a5a680c263109133ce6808cf29a0b201454d8b9d0ca533d667a80fe9a071cfc3c84d018d8a290267fc3db1012204439b85d907fd33f642488b896e303ec07e815f16e202da67dc15f0e8a1e72413c15f0896209c3ce4cf9805e123c1ff8009102d33de4c9858913211d3e04a874e99e733cc51f4cf58f1e299a679c6e312f60b2c4cb4cf1896e137a677c6e319db33b416782c712d533b64b782cb131533ae67582bf0596261a675c96b056a25b2674c2cb0dc5339e6738ce9144216545094ce98b16163c5084ce79472287c2c48a2c98db09a414b4c59946a152c5144bd197a225b4169894e97a30b0415f894a972b28e42a58a2c964f083c5db865e96172edc32e48ff8baa2f42465ca330a96289a45bc8cb116d23ae1b1836b1349232e38988ab18d922de4de87f1134522ae1b58712914b28bc2a58a22914703341524891844e197a434c8690a96224244ec18b113922864d882e912bd227e32e822d0cc9227611481a491372c9c1cd48998e462f5a44bc8dd002d224e47f8016912323bc00b488d91f6005a442c8d3002d21de465801690d323ac00b485d86ea2c2a3fdc025172900f6010803c8073008401c403b804200ea019c065006500d60328034806700a40194035805200d2028c7fb00a100263fd80088eaf1fec3ab406390ba018a3a1c85d0e851e0642e87808ebf22343af4745911a1d123a0c88d0e81209e44688268f4b22343d2473f913e1cfa428c89f10ed1f8e44f87e28f47227c3d1477d913e1df23bac89f0ee91d5644f8754909722944424825914a20923b9c8a50ee51fd645187f48f77228c3dd47a991461ea23bcc8a30ef11db6450876c909322ac62c4129915604a2422c8ab10951fa645587e88ed722dc3b54187916e061a402c8b710911fbe40287ee8f1720143c5480790d221423cfc86910890f2644883c88d87227436147959136) (q (ReplayFast.packedGroup 6 0xb841d74e2587b21082711c1750a022fba710c02f0056138270fc1e303be08f412a4e1d8a7214cc07e80fb0a9a29e26dfc263064236fa70dc319075d386616582c313c929ae27e8a6a9c2f17c435e84da9c2b157c19386fc980b301437c4e138482092c0f04e1184461bea707c66b0df538360da8c6c9c1717640d785f29c1330142dd4e07980a16fa702c6cd14a9380e2ed873e9c030fbc6fb4dff847e0782022c185008937f63e582808e971d2c60d4dfb85922e826fcc74b050137de25c84da9beb34e449c4df3983630142da4b39858a2ce26f8c4af09b50f161e283fe9bdf140c5354deb900a21826f4c3630e25378e6f1853c959b06b45664de3829a150a6eac15f0ebe1e726e7c0ad01b502ee3bc80ba9b4f18343704cb784c632da6cfc61b16892c7e131828106120c1c0478b1e996f0c8465b4d9788de29f25dfc26306422efa59cc263167136160fc865e9a3f33a46bb8a50864b0c9437d821b060d33ce1b68a66848f09a468f404b809633cc12389a099771c4c1b686fd0df216d46b9832508d229fa123c247157f263c3698996848f2e5465d82ad132a156449688d112d633b467582cf05a625341238d97117622e445f88351602219c36f86fd0df218343088325064e26644c68d851322163c55f4d97929a26545a387131322161c06384ed0a0a2cc44c6448d88e212b2123c94d0ab224b448586ef06060d741b68247114e22c456788670dbe123430686110b1e26644c68d851321091e1b6835d129a1564496890b11a21bf437c8325064e365c43288bb048d365e1cc8d9699771b8c5cac45d13392afe5f185b908da33ea413c79d02bd11763638996848f35cc3b28dcf0f2e11a4699404b99e6012c123898508ba3792243c6d3141d11765ca8c1b1162219c4538805115a20d45168927120228e41318da309620ac416582c305921db44dd8a5312d22afc299853501f603f41e385b90b6a057c2438797104e177439b424780960c0c67986ef048e11744bc892b121225dc2a58ded18360d741b68363115a229c458896f106a2b3c4338cbb12e6378c4b7897912ee162c484892b055a0b342464cbb8b160ab42588baf09191176123804b19e60ac416582c908ba367c51089af146a25743648abf14061c4c2a78cba9b3f37b44d68a2912b61b2455f88cd1bd532ee46f8c1a88bb091c165845d196336dc51a445d848e0b2416182cb05620ab40258cf308ba1b2412382ad05860ac416582c919e6012c22e8dd506da0d7418186ef18b2248c4a289e51836229c4588acf10ce123222ec36d06ba0c0c377845d119a306c45688a71162201456788671962162c3878cbb126e245424689d69977162c41a826309621db429985350926192c1e380fb104f131c2dc85b508ca209a658c919127626b44ed895b091a2afe2c38da719cd23362ac8cb088bb0db41318a0b1452316449189450962162c60d88ad114e22c43b68805159e219c29985350e1e124c32583c701f61d1c3af88290f3a112c0af845d0b75091e025826319e60c8c12389791256233448489770a96162c6f68c1b06da22b445387cb100a2b3c62682810e1e1b8c4c08abf0d9225ca55fc4b1011e1db4299817d1bd1091e1238db719c9210645d83f71081091e0258cf3157e37b43718a290d92091a55fc2470d920d8c1b6836b06ba098c19186ef060623a42a58c1b115a229c45887cb100a2b3c4338abb189a34b414081930dc6248c4a28abf1976022c2c58d730b6a299c53e873b08ba12f42994abf93ca26dc4a289230b162594170848c91d31b8c514424784c60c8c6cf8ded11d2246449d8a010ab2306c45387e7159e0c1c3888b23048e2afa6f6c54b0b1637ae60d8da191be1c4a6cfcda1195e098c1918559183622b445388b10f9620145678867157631346b58d2d0502064c0478d9f0b1612c438785330eda124c32583c71bd6112c4148051120a00226f5c45d0b69367e0478559183622c443388a7159e22b441a836d123224ec6cf4da19b421d9a6f4c493078e29a26f3c0770201379650786d3148537862b2874510a91f260ca8d2d043e1f240f14dd58d9226dc6ea89649b872ecc46a4cbb99861d2c65d404b8096370c6f04de38d92260224fc55d093d37864b986d312f502de27184db00f602da6e1c04b1ba2370a6efc0890509377603784bb09bd373e53e8dcf14cd376e12d86ba9baf1a1c5224dc38096375c6e14dd9893a16f26ebc2cb1b5937562c3858f1a72286a6e1cdd11b85374e36489369ba31b246574dcf8b2235cc59b855d19f616f2022c6470409006600d8019008a036a6e6c3e50bc5372e6268d2d1b93064c53c4dc7897601dc26f4dc58ec222243364dc38dc636b65058dab8da628fa025c04b130a368c15882c3059226ec4f48da598ca25a26d1c6e31b07294c57bc6c71485012e6798d83009636dc57b4abf84c60c8c3af87650f26368c60d86fb0ac2158c3ac8d2d04362afc3e34da384c622b445387cb0fce370c1844af79b4625e2025c2630646156460d88a70fce2b3c18483070e221c4c123804b0ab2306c4538acf0e261644388832304c61f9c1838247061222c443388ad0f9620d45808527161236f457b892b12121d7c53387930202025c14284c902f6364a57bc8351b7a1c4c2c885870e22091c5a387cb0a4e098c57b82b105860b246d28929120e) (ReplayFast.packedGroup 6 0xb2c44b8025119d3b561708ed3818e2d2a768c0c70a022cba767c3830e3d3b3637d8ecb96021ffa764c2a30556031c180408b8116036a012c02105be18bc0124ec786fa1c6211ec24904793b160c0817904fd08f611e839a9d8709b425a88489d8301bc53c4ebf87aa29e275ec0b31add2ed60ab8bb49d77153c37e4eb98962153c2644eb7959e20ca75ac8bb106534ae1948d2a9d670ca413f8eb1843a0e6a757c69b0e3d3ab6398855918353aae3ae87a3032d3aa624a85f09a0f06d46834e918a0213b2010ce9100413a86196836504c20abc45d88c11b931f2c3eb875104fe0a5c0e88bbc9b431c942a785951b422b525dec32d0e4a0e6a46ec1951b910fce2cc83f309b5235e157835f17790086007800d0016223446b802111ba23cc3668ea09d4f1c4c591876e9d4b1cbc2bd4ea386b60c42750cc1711253a7e19680950ab20a043e588ad18bd105604a84af1cc20a043e387cf00921e2420a4839812a20e45d8475389622ec42ca875291f7036c3c1829a804323cc01086c711f53a7617c851b1b5d1fce6fc86fa804300843f944c5838e1802210c4c508413a6e3468764804701c407f40218046008448188d70e422eca74cc62f0bc53a5e2c587130a6a0d7474ac0f70621008e007800d0016008a749c5950fb61e7c41e4e478a32391a748c6c711e539ee60986b098531cb45d948e787761122471c0b3185220f2469ce7b0fb521de2588e90804300843f9c8d30daa23ca19bc7450fe60cda434c1110a8a196c18b402191ae003c006800b0042223415a837f0e3616a40118b1b11dd008e44986cd11e500861bf800f001a002c38d85870b5216bc2d88151028e239c01088770d8a1b2c3648893110a238c4348e6e8043008c01082f901d53a4604a8d989d1f0dfc38d4e8d86820c3a745c33b061d3a2625884c888cf11942338be29d0f049c0918bde9d0b14142764e8386ca0a5a6cec6971b3939fe1be8b06804b00840128e7e9d0316a438d4e7f84ba07da73ece3901b52e261fb80310c12025425787cd0f8e1f3c40f804915b21e242138ba909922e2424d85870a8e055c2e74e7b8f3e2f125f0c4af012a2f8441e4e7982ba2ec45b085b89cef0fdc62b4e7586f21c6a739cd310be939c63b588a69cdf12bc736c83d15122eba735c1b50bae0a6c05a873e9cd3015402986829ccf138461acc350be921ae1fb860f006217d443584269ccb18cc21e4d238962348a731c10b0a85398625780951072132a72fc3cb0819397642487d49cb70a64542ca850fa93966188822b062d05fe121817f0405393635f827e9c5315042a2813d08ea016268fc02f14fa347a6ccc3230a9e2b5e1408ad70991347e24a8a6699d30a64124829a87df12e41f784e09017070c17381f28c6318c403dc0370871006668f804b003201ec4058ce9147d202e18186ef06aa0dac1ae8ce9136e202c4b2851702ea0b8401e83b304620d6409c80c301d5202e4a288f906460d8c13185b305921d9c04a8dfb0f8e1f3c3e887e715b21e244598c1b0df6153c2b085630cce202c4fc80311712036c0b187970f321e3453e8de71b3101ee03d804b0606347c377801906aa0dac1ae89b11c5239344af4e299c5201ee02583031a3e1bbc00c835506d60d7403d8ce9136e39344b24e4782ea03d2713c13906b102ee09e835880f7012c1818d1f0dde00641aa832306c60db413185b301a200e405d857b012a37ec47d8923128a1f1c3e787d100921e244598c1b00f6151c2a7856313f228a45c4815702c617343cb85870b3e1d9450d83f31be130262cb8b5a8ecf1b4c50540bb8da61d9a03dcc090095006668f804b0176391c03d857b003228fa03dc36306d60d74713401989820c8c1b1836b06ba098c2d980d10af602546fd89e50f8e1f3c3e88ad90f1222cc60d86fb0a8e153c2b086671452202c29189f909aa167c5c4801900f6055c26583b10b9e0f4c35785e290172b3c4a28923081e12ac27e862d14361ac4257868509961dac38783bf07b616644058cf29c8f0d8c1b5835d00963964723857b147d39661b1836b06ba012c72c8e2799d2389c4f24e598176347c191836304c6012c068857b012a37ec47d89e50f9e1f4401c87891166306c2a3854f145230244fc8b8902ae168c2e64e5787d2178a72ac6970c0102ee1b180bb13ae1b4c4ef40bb86c60dac1ae804b017638a472340bb86d60d74369876701753026255862d087a17841f186b10d761a1412d805902e6174c2e885470b0e302460d4e29859235d2713c9b71c4e25923e4c611154902ee71489a8803333a44a282c90f9e1e2400c803108de2e2405d812102c629143cc860f0f9229f205dc0310f9e1e241648ce91712036c4db8157015a0ec4635825b034901ee01882c91712036c090816300f602ec3cb476785921d9a68fcd1f1aa31b146a84e53874a2d42728c5970e1d393e2ca8a149c9b05d417083b304620d6409e81390ba603d4255803c9c9712a42e94e4982ea0b8407a4e4793be26c4713895e9c8b096c1d84e43896214d2720c25b0d6d37061428dc1061538fe0be8196965b2cb44534e3d812a036a71dc08f1b9538de3f588bb1c6d38e63c588469c6f0c1c32187109c6b229c40285329c671fbc4594e3195b21e52717c1750b992e861628ba08edf1dbc2cd4e2d879e1022715c095171138a64ab8e2782ea)))) (q (q (ReplayFast.packedGroup 6 0x199c55f8995162a26644cb86d30d9a19c45ab898f133e266c2578ed70d0e175445d88b90eda2c0443e86f90df6194432985470a9e10fc18289931cc6262258ac4d5055a182422e899d1fce26841ae8fe502a617fc7e08d65133e0dec4c38ceb058209744a68c7702ea10241da83cf0632052c2a286fb13262c544534fc194ae3f046764abf967e199c22e899d1fca3f9c4d086df0c120d742c78fef133217fc1f68abf133e1b3c4c78749895e1d2255fc3ed1fce26847f28c31157d3fbe3338fe713420d747f289970da61b34338898f133e266c2ac8aa91dad2cfe22e899d1fca3f9c4d086df0dc60d7473d849b1fde26542c789970da61b344c7899f0ab216d459f8b469fdf1824255898d0c1618444cc896b1692261c78c8a569cf711744ce8fe51cf53f9e6b28fe69fdb1ea43d04feb82ea17427f3c99f08ba26741bf83871316305c4c34023804614da7f2c45d133a3f944d08d65133e1cbc396898b132a0dfc7f34fe98c6e1aea7f3cfe51d0226827f2c45d133a1c846b34fe384b60ed27f0cceb0dc91c063808e4118cd3f7e35986b104b612a46338fdd95ba1c1222ec6cb08b9032e06580169fb720d45f14fd9829e021a7ebcb4d0df13f5635c86b30936199c60285b49cbf397c0f6c1ed00713f4e24686b09fa322e45374fcf86d609a414f4fcd85c63f2e0a88153054901f603e80fe9f9330ac46f8f2e9f8f07040f94fc5909222e438a4fc3829615027e0cb49130d3efe11a830e9f7b237c6f44fbb96023cba5cfcacf100a1c4c3878533049a124c5cf4fb988a610227dbc633095614546d785c905f20bdc01c8e6508760f2c5c54fb5931209a44c34fb388ea115a7d8c5890b692f2e1578bca9f5f12bc7d6ce710df13eae02985849f53053c38d48cd919a280c2a78a2091df025416288ee9f4f04e41ad4fa585ce0c5c0c681c89f47098425780b3012a0acc54687d50fb62b4c3c4879f0992151c5da4a85950a2a327d0c40d087210ec23c83ea9f3f2c8427f85a51f3b053c2764f9b806e07da7ccc03703e93e5e06784ec99ff1af467f4f0d865a3c3200cc273003136662588d989bdb1c8c6f64e9f84e63a7a796c2b91e592f861308be09c3b12c470e4f0d866a3c3200cc1cf003136661318d989a9f00746a74e9f8e0e012a698c02d1a6137563058c3890ef098c43b4be185662f8269fc0671ba923d647a8d3e9a570b1474f4cf9858634aa1e0c3c119f12f662ea8bd89f2b1c9456a40458436011277cc18b1df13e4e1e984349f2326040e18a449f1f1e2c41d4f8d83220f4c2f14f8b8e260d7457a4f8984d20a6a7c3c36b18d93e161968c01855e30027c1c58b0a9616d27c0cad317c53dfe1c182a29efb031c16d82a69ef71c8c37c4f7986461fca7bbc09505660a027bac59116b53dce19186fa9ee30d9477f4f6f8c3218027b6c78901b9069e0c581a69ed7083c32f4f69837e0a8a7b3c011015102961788511014a334a7b2c58711b13d8e34c83790e313d86130829a9ebf00542044b9986fa2e627aec62303e93d6e1a0870498eb098463a4f59981a1c427abc5590df130c62c784af0ab230c272fce651cbe10ea6ecc5911bb1202e162880a9eab22ec1cc8d6e9ea707dc0fa818903513d46395858b0fe13d3e1e7840a9e9b0aec3714eb587323ad27a5c4b70b2a2ea27a4c3311e8f158c37e4f458ac20f642634f4385760a727a0c5330df23cfe21f86670cb93cf615c8095065a09845428f2c9e771d1c42f859c9e7302541434f3785be31ca24bc499092d2c5e0248acf162d3cd604a8f3395aa3cc65a68eb89e5f0c7437d4f2d86ca2a32795c4530a79297e30e8a5e9e531e5c0b0482d905a1282793c0d70b713c9643888bd11313c8e2578c389d973b2c1ce4f2184d236ea78fc60d0e713c7642487d515193c6e21d8e5f08793c6612e86b29e2f1d441cd4f1583920a9a1a2c20f0cc50d0e1a1834500b139ce55180491c2e136c34886bd097212ec7394e179546012470b413f867e042c09f4f13890604f402c4d43897a350a788c40509fa169c2754cf58a7214cc08e8cf49e1f12ac28485c89e1b0c8c19983710fea1d62785c49f0b6a16e424e811f14fd3c2612e86ba9e0f1c44591824114cd3c1678189e70e522952781c7210e5e27a2780c0971c522d845ef4eff84c20abc14b4e2982b6156c2dc4df7877237da005c00b1c512c9e0058b269617002c58540178016005a5abc00b16ad319e0058c66976f002c5db4b9780162e5a539c00b14e52b760058adc90f7002c43d40598016016277ec5950e1d3bee28880ec9df308a41084ef78b1e16d277ac4ab0c4210da779c4e1092a137a5dac4df176a0362778c2df06ea31ca777c2df05513bb628a8dae9dd7033c1524ee98c6a1bb23a5c74b154d3b9e35185ce9dcb188c5a44ee387ee3b8625b858909b53b7e2d684ec9dbb06b405682aa9db7031c69b84f30a0a102a44bc031112d3b662cc8b5a920705b41d948f3896e240a005c00b11e53b5e3438710956302b455849038b2a137a477c15d01b1225e1f884249127087c0f1488d82ae3252405c5591d3e1b045d740258b2a1c4a010c55917c5003e313880a801b12bc270400b801e003400586c7111a0094371800f001a002c363888d0d9a224c010872f0e5a1c8444b88ef1206233e1be8e80804b003c006800b0d8e223436a8885058e) (ReplayFast.packedGroup 6 0x38cc18350ad86460c744c550ab93921edc4ef4e0d8fae1b844e78981148a38344db50a9a15228dc39589e6a1531c9439189dca14f052c6288544a14b26c4160895ea1472fc476b50a19d8a074284fca5321161b8284eca4d1372291c621898298af0ac462b503184c640c284dc14909e537563908a4d141a287452389fb095e375284cc473079a0fa284bc9cf133a098c184509594a6292c4fc8a1b148a3b5c1fb8bf117b1424e131831b0611424650589cf1496286c522899d04c612bc67ec5d519fa3b5a847c6870e2917862f08998a11b29344dc899f143a291c4b3868718ea2fcc38a508b93760ad44d0508981ee2d8a843ca4d0d0e291a842c72f0dbd297652e89b7055e279252eca5714b9420e1fb8e9aa1031fbc361507f93be0cb44cb46e785761b9a83ec97b147628f44d88ed717e2310a6d3c98514a6268416589851492369c5295073a0ce294c8398a54a0f72b3c76b5079943e29245e989fc96c7098c5b1507781e203cc09980a88be717542f95075938612bc4e050738e5a28e282bd057140941c651e8a15147627cc1fb8bd8a0cf41c48338a50a0e31c843938a369f8341047e0506f99d61b826ebcdd7149541b651e868714751ba667686e8a0d71b7c52250698dbe294a833c7231469419636f8a3ea0c728c461d8a44a0c3295450e858f146d417e82c8a14a0bb28f42ea8a3aa0b7286c2c78a34a0b3163c51750578ab228ba82aca6d0df2275c2ac89dca0a711e41f4505183720a5a827c05908a22c2a30ac3430c2941360a78149062d412e02a805706b10da61b48a66a0930b34599504783661a2c2f9504588f211fc2e94f5d84ba3d72821c6b70d62089c317825ea0833c0c4f2872514a540fe0cd8fc6918b12ac462503d84e21daa81dc19f051540e630e86009a2703ec6895037870e40d62d4871ea06716c456f503186463dcc7198308a05f0e1c590502d818e40ae17082a8a053030c1544ad18d362b42813c407002d4096196839ca047033c810c37b0555407e16f8afca03b0dd4188501b83860b7c6678f36a0331ae4358823304bd405e3d1875c9e2f3c5c459501585b231ca809c2d915f940463978a469aff1edc18485471afd403e1be871c9cc7168c7314b4185ea05d407745bb968216ea74dc4af189d38963478e9a88cf119c712500d8c463c22805c37f0e313fb63938e9e9bab1a1c2ea8dd49e0f156478386fd0dc6163c1c6839718422d1a783c5590b1e229c4588acf10ce1b8c5a383930b713b062a785369b2f0d341a580588bdf150429e810b08a201620e8c32d047a0e6c13f8eb303a206f47f68196843f1c941b285ef0bae3b02090c32d0e4a200445688bb177a0e7454c8ad5043e3c1c0908d96a01340244a982bb129d402616882c11349401e2e981470b913b0619682af04c21c4445d88b911821f2c3eb8b010ea20a5c14c8ad514da3acc1408ec5024a11bc7604b9983862e62802c22b0429400e061815498671a1c61988fea00310243024fff867e0cf402c434984c222521a3c349068e01627fec44314fd3fee1ba82a29ff325d416789d89d63165461c422184423ac27fbc97b0c1a28ea19bc225066d3fd636686c714a13fce22e899d1fe31b5451f4bed861e0c44106810b00b115ce1728bec8ae315cc2b880589fdf08d40d44fe785ca34ba7e1c7231ead333e0a782a68afb054c66745798af215f402c4b6b947e277c5218b6b12bd084610886629f833c145284f9d836a183c2fa4ee985ee3ba27ccc3cf08a939ee2b785409cc7114402c856f021215025a2c6270c012abe3148aae967f03341554abf8a9e1be230ac10b06291786343899a877318dc7cc406f8bc201bc4c8845d133a3f9436f86e3055a182422e899d02a6053c0a584ed09e62cfc4a68505131a182c3088999132e25ac20385fd054e261c52b825d03ea07bc072819d077117862f0899500de264422e899d1fca1b7c30486e30c2a2664305860d1fde26344b58abf129a2cfe16882c113160dec4c34abf8a0a3c6452b8987110b054c69b46158bc22654037899108ba26747f28fe713421b7c30486e3168a3f040a986010bfe0dec203898719d6265c16081c1029e052c36986cd129a22144c7899f010e022404e8b571cf6126c256847b0a82264c7c18b611d711786037899108ba26747f286df0c121b8c30a85e113323f040a9837b130e053c16084ed0a0225322f0c45d133a3f9436f86e300de264430a86090c1618344cb898d12d612ac27e8e7b0bc210f401b894d05a2262c12e8c768c2b11744ce85a70c2a2664305898d09fa3e7230ac5a7055a11744ce814f09da13cc28085fd129a0a9c182c2c1130d01be22e899d1fca1b7c3718abf060a01ba1dcc087110901be22e899d1fce26841ae8685133235944cf8a9d11722c0445d8399106a3f9449688d10d2e266c4cb86d3167e263c37c8bdf17c61bf4257866b0cd2048c3ae8775101a21441dc841309c201bc069809887730f6c30a800705a60262182cabf0d0a11744ce8fe51fce268436f835d125a234430589970da61b344c7899f095e2a7445d88b9160221f459f886f106a1be426484c70dfa11b411281230eb21d7402887bb101a222c1ed866d0bb633841dc83bb0cb217e4182817e967f1b344cf86d3131e151c2a78993162b054c7e14abf88ba26747f28fe713421b8c36f835d167e)) (q (ReplayFast.packedGroup 6 0x22743318f5708a23efc2f74ab9822215147a786d31baa2fa455c4fbf913a3d5c02c813d06293d5e11a83149e1b1b54764c62d0c5e304c3908fe5130644644fd4e7b8bde39de2b590bc9c1f14047f54dd5822215147a784eb09e603142924d4d9f7e06926a3cf4f09e52ae608888691cf639648274897912e2ae42d1907295732ae473b4cb986ea40aa55ccab9112e161c31686090da637548354b7f8666383a55cc6090c5e18b444b85870b3e41cc36a86d30dbe23e44918945148a282c4c089f914a2292c4ce8a350ab21a1c619870f035e22ec45c88bf106a21bc58088671b7a45cc7ab8cc31a8e0fc43358a78912f1b4c316860916fe225c839906920e6418c36f8ec891cf1a1c61b48978daa2dfc8398609112e41a20c3c19304ca06bc0c3489795722dfc839862d0c5e1824293911d11f2248c4a28a45141626044fc8a511496267451a85d50d0e156465c89b706ea40b4436887310e22c0443e882110ce22f46618fc30dfa3b5c6b986690cd63c3402882451052353432c88e712ca225c224502d949629148b988ff07da06b4275902d0a4932e61588261036a310c619886d10ea164458087dd19863f0c14b86690cd632e288ec60916fe43b683986de9f57015c7d54ec9941627e45258a1b20b6447255cc6090c5e18b45bf8ab90daa41cc834907320c61ba4525905b0d0e44e255ccb7f0c5a18bc3048ec90a7a3d3c36a907309e613ac29280c7213e1ba4522898114a2292c4f2899d136e1a1c55c4ec996fe18bc30486d520e641a42a3907321da3b241ae86e9148a294452589e5133a28d434390b518bd3b2666f8311061e04c42c280570426324c76450ed8a8e41cc3748a451302294452589b722ce310a84ec7212139431684d85409cef18248344b7f96fe44da62bc23506b52dfe316862f0c1215ac2b7805916fe3f0486286d51f8245941ae837521da37543848c57133a1c844cf4c5798ae1c846758a47149a260c4fd89b9143a17541308e7698af29144c089f91496286c4db85d507ee315a5bfc56b0ade0164316862f0c122dfc86286d522ca0d741ba906f2129459612d8fff22c305b41d850c58daa18b431790c522f213aa862c56b0ade016412d8fff22d6170c280837521892dfe317860916fe1824317862d0a8e45d436a916122ee22b483486e922ca3fca8bbd1770dd229141fb89f8a2eb18b48ba91799e9e45c28bbc86f0dd245cc52951758ad615bc02c84f3029e052472c5173948a2f645255171822215128b7c9e5065a26728b6c8eb1b1145ae2b785c31c8a01628b4c5c50761459e4368b010dd2427c4ce91659f2a27928b1c973036a26a28b0ca1b19da1b8450d515f8be617dc1fb89f68477096c7ff823aa2bb3ffc189515b937e25c44fa89a718ba27528acc9af0ab226a28abc04b139145568548a5514721cc44f451538e1e22e45809151a0ae1bf2841c9f3140a28548418a3aa29f1c944ef514d8dca28fa88fc25d05be0eaa6eacdd51496447c522514b941612bc50d50d5a1aa27228a4d14714a627943958a34a28f451c394872713b9451e51c873313d1436630490d8a28b02cc7b05143936e0d944f2514193be1fc44d8513f9d7a254a89ec4af1751296e52d913b85760afc4b751398dd21c3c52589f9148a286c45d85d510de13da89bc1110a8144d62578d1ca267044418b50d989824362104c20900b144c61078316a0fb26c44ef836520f92dfe528898316fe279a897c5a10b912ae67508ab8a25b0c8c6fd512ba2162872881d103148d210651a89f914a6286c82d8841168d3ef67de87b6a25313ac1f68bd8a24f1edc46f8c2aa24b1bf485689d313123e544de4c5d836a3172891c6fd215a271c4c48c5f13794396856911113112fc684e8bf121c941e64e98a4f149226144dd8d8b04d206d42ea90790ec5448635783b2a0d741ac36f8a4b223f27e45058a1b223b1a1c2ea8f22a237294c4c289fd134244661658b80a22f0ab41544d899b12274a83cc87120f1430e4e5836313c1416e82d8a529b17362c5074bd797ae30ac4e890c3138d44564d082c713d1444e2eb8dca840b0c2c18482450409444619689bca21f1a6438e4cbf825e32fa886cd111279442e509855913fd44260a083b0a20f1f5c3f5510584d226da040c081002d440e2ac8a30a2030ad4166894ea1ff22e445550fd943a28344cf8b0f12cd43ee0878016a1f326f41b289a2a1ef05b45c150f5a0e6012a879c3230615082e084810f041601625ebc9e913b22f5c4ee50f189a22e2a105c20b002d3ed66298fb4a1df0dac4d450ed94a626144dd90eb857e1b92832c60920c9295e52b8a5d130d43a64e8836b1371439e4d8836b139143964e88a47149a26e43438a6ea1c727241b189dea1c327441b189e6a1bf27341b189e2a1bb16bc38d50db8ad22e2a86bd0d71391436636f8daca1af26c486ac35f13bd315e1308c56a1a726c415a8996a1a3083433150cf97a21b92853c153214d43368648a3714a21ccc4f350cb943a267c4dc8c7512cd432686389e50e6228d2863c72d0e5e2772862c2ff0769430e44c89c2a15f42b48578c1aa183273c60d899ca17f26144d08dfb12d142f62b78058a17728342578a1ca173282c4e78a4b143629144ce84af17c617541318e30a16f26845d18984a16b229c56786df0e22294a859c14f029642c60438016a15f) (q (ReplayFast.packedGroup 6 0x1a648af906b14953cbe4db8269148a3efc8c6835f0baa1f5452586991e5d46368c68a44a32b0fdc7dfcc5d15263e72350cfbf0d421c5a8c9c3b3075e096c1ac519188ea15128c7c6d5133d463662e89b69e5f0c7458087e91e5e0c1c3338d84a3170d7438e5187a30e27ca8c4c56d2309461e51d8a05227a28528c2cb150e3510be2d5871b0b56053c0a5842f0a89460e82b90aaa30325ec4ef8c5d136110be2178d46a2ff05cc2e7517d85ea0eca8bdc4531bc545de1bf91758b5e1c72895ca1d225627643db89c28183030400b47578eae203a8b9c989059a254268dcd011a3545ae36084c8a2cb2784163899890af0d8c18d82631bfd159e02888570acd450e15a8bc282570b1c4a6408b811604ac521513980ea026a81ecd49207a1cda83dc675216904ae045812b147d35a60a98d688d5b098c3b544338faa0a5a095c12b0d9e450a095d07b0e4e022c51785a3011641ec3938a2f228644e435685410a7a4594219812b1e9e1c1456e8149095213cc556443382da10ca8b3c4af1351459634083510e091ab6045907b0e52277a095c6ad025629ca89cc08b20f61c9c89c9143811641ec3908a40a27315b45174f6985be3da44518016a23b271c1318994a23701ac03385bea23327cc5778a3aa22726246f4898aa1db09741758d9707591f4e26784c7012e1f4a095ce770b9e04ac2a050dd85ea42f60ba83b4913f114c44f50b782da2d9285ac4510689427e228813b00b13f667ec8570a13b114c8b850958d0a2a7230ac61500b141ee0459064a0df042c2a0506b912a21b2834c5ad0ae1400e1b3900297db3ffc5f6506386862fb255ccab9134940b6017802d0be921ee43d85ee9e8f0cd47a341a78452069a801cf4914fd135e41288128787125426b83c307f93c3e0ba88c49d930cac1ce4e17895613f42e44e0d84c221226efc5691e1d31e61ba830e916b25ec5fb89b090b70dec1524819895201623c4c2cf05a2252a2efc9cb0d0e27322cdc5a30a81022e366808a817f02fc00b442f89e610bc2764467931a0ad44d341d3931e0ad44d4408b81161b543178a530c1242da045c6d50bbe22d4338862d0c5e00f43048ec9148a29444c089f9133a273c19190f504c638347e0859b0116119c50d83f70f121f2c1cc886f20c60b244b2817503a61c2426d84af0ecd074e15683f718f217dc05681d31bbe03aa3c4c99d139e098c3f588bb212e0c1c07b81f90cbe1a1435387150b0e0dec0b6815515c21744061852288cf26744e7826313f226042cf8ed1205a25943e387cf0da600c416487e70f12282c84b809501ee036c2a280ad1a8d022e4ce89cf14a20c8c4c0835d0e1a1c2c0458a1b08ce0ab4164896502ea0ecc1d7825b06b204bc2d1900288cf0fdc1318323128a248c47c8e1710621f1c40c82810da6282c6b5808f1d36119c889408b933a098c4c08945124623e42cf8ed1205a25943e687cf00620b2443887891c16022c2fb81ad204520be3a3882f0849022e1f683f507e213cc67980ad01161cea2cdc9cf21ea16cc4ce826314a20c8c4c08a45124623e429389b7036a0dac1588c6d0faa1f643eb8b350fd221c445d8aa70502425c183819300e207e432f86850bee1c541fb83f507e2166c3a0885a9c1b26744e782630646260452280191bfe1f2c706902d1436418c1648e1918ca2592831c3f7103a1f2c41a82630646251449188f905021b4c5058d6b095e119c04791130ed940b676889651cd737ec3b34e0d930226dc1588e0c9bff1fac45d83070e2230fe0fc8c3e9a830c8c13183069a0f17647354c4b85960b4c4a644a3836637fa212c425084e11942514bf1835a0a8a45ac6d50c12177c317862d116a41cc5f890b714a52fc65f88c4b14a2260c5d1899e98971b4c81648b59a82341c45a86df148a292c4c0899d139e006487a8323212a3b5c2cf88b90a821fa407b9096916b22d462590730ad2446c8168a51130627ec88c899ea05b1c845228a4b130227e44ce89cf14161a1c1918263205a1e14436917318060fb450d859f1da213cc4b280ad0062025416480daa05b2cd444a8dfb095e25947688a1a9897312c6a0ca53130a35044d04c4b9896341e52889831a82267a625c5470dbe291452590c1130226744e788a7003241ea45ac547116a2fc4529898513fa422c5c04bf19f6a2fc4675909d0e4221d45238983137243a46834bf19f6a29145258981133a26dc4e782b1188606d41b58c4a916b427c5f8906f148a292c4ce89b7139e1a1c19188b490833ffc80e422d867a08b418745df8bbe2102815d14314a53efe4208f57870a4372786ccab18bd37561c2871a9b4f27ec1fb8a1c90831b344204aa995521c4255cced112a5225e2a0853d0216113402c457182262a4472c83110a8a15c473b813d08ea1612005ce5900160c42219c5cf08661732420c6090c5e225c4208a5315721b540888da710d215041888e59027a413a6d3c3771f82369a420c62d1082375452289f90b4616b48398a35143629442c386d30afa282c18c8559095e1bf46558ba89bab21043048ab98b4643b2420c8970c5a18bc3048f0d0daa04445288a45133a2ae450d8dd50da615042a28a0b08a212bc42090731f8239dc1bb9164908304442a284510a82151c7ab800b1cc62fb41ae88409eaf0444106823b1cb2197c4f2835d0d0a42d456a4dd58222) (ReplayFast.packedGroup 6 0x265c4bd84af04c637ec3e3876b20ba236452190e31e9d234e4e48a3b014e109450282ad085e23c448e893f13be26c450a835f04d212bc4698e7305e60bec72f899712f627cc62e83f70fae3efc090905d11b2290a739c2ad142a12bc469895f01662a343ea87db10921e7c82e84e111b20fdc63489f291a7145428c89f312be0fdc4698a8c9cbf12ac46285c901d2399421d83cb21b531a625585c91cee397c35d86b90cee1a7a212c9c9014e10bc37685190a2a00ec2d98c6922c61094365845d0b8e28ec191826311e2247449f8a05171a257c4f98a4312f60fdc30782c91bf620e43e385470fce39cc53bc5410e1a4222212c0a7085e1bb463491630a32145401d85b30d96171c51d845d0646098c478891d140a2e344af89f3148625ec25783f70c1e00c46fd84d905921cf43e687c707aa105440f876b016210942ec8a768b8f09740fa81f703123fbc0d483b5046e171a8b1c37f198d31a60538c69085e1bb428c916308ba098c36590ad11e2247449f8dd113be257c52183631e9d458e1c38cc698d3029c21786ed0a3214542d98a051476277c5c689b112be27cc1af82b9095e02cc13483f718d1456e15782b312a543be3e38bf8814f029c46c905d0e361b2c6a8814b029e0dfc1c385450a823ed423a8457079e2b24877918313be1cc451750ef915a1db450284af142942063b681209e9f0b1404a8dfd9bfa0482053c0a7145d36068408c70814f360436580a722b643bc7a784eca1df45548d94d8194821b2c053915522b643bc52189c113fe275c4c78263063a0d8c5a388b90fd23602877c559233d029e36580a705ee43ba7a7c1490a81029e0538a2e97271a1444c412d9e9e2e4a053d15b0db6150405390571aa9029e36d8d550282290c07b8723139211748b182630646306c12e88a707661f9c1ae83088107020c09680a69a57098c695515ba2b61b2c8d3842f0dda27248aa804b05f641c28d3d1550d96469c8d9c50720e146c65a6880aa34f151c8cfc9c9148645546208a40a2b71b2c36d842f233e0bdc517915722b6290a8cfd12d04ba467a877d0ef145d467e4e49163945e1b2c0258a430db6456e3918d54a25b44848968584a243120c890512d827a04dc1da512188f61aea877ca411392439e02590798e46290a78ac60f12f518ee0668f14885f18ec362842ea0e3277c4e4899714862814517895f06c62ce27e4ce31098d226e44d8efe9b7736ec27b4f2f8a8214f47a7909a9e4327445068a55146e259c4f3899f21c22ce2733cf2f12cd38ee5078a1f107225a2217c42f0c7618ac51d44d985923982217c63b0c5610bc46c8a430c7618ac520863b0d9213625c4c2632259136631d863309b227ac315863511e224744f9893f140a27244bd8a15095e1b2c4cb826306462e244af8e6713be438c1618121106a1f2c3b68f45050235ac2eb8e3a97132e246fd4e678c6618d401e82f902ea146407985d1029e448268ac189002d31064ef905f1f79136631d862b085e236431a89c9145e1c8c02586cb0c7510be31d862b148218ec31584d9085e18d452189c9145e1c8c365804a97e30c8c22e44d98c761b2431d862b147618ec31584d9085e18cc30489eb148227cc502905d148628544ef919520e2438c25783f70e4a21b462088488bbf1c947e444d9885e18ec31a862b0c6618244f585df0d92285451d84d913e60b8c82e83f717e213dc439879f140a12bc68a84e097e30fdc82e9075095e34545f88e6689b31364873907893ef43bc4e045df8c1218ec319862b0c6a10bc4f586c90bbe28524f5c4ff165e13ac7a7919a8bbf0d741bd8a3b09b3135482e90790bbe13644b889f713d626fc4d384af1e42310a26cc4f710da21d443887dd117a1c5426c84af22b6212226cc9c11352458c134829f09b21d8a2efd075234e177c34384af07ee25fc8cf89b4a35f17844d051a793ee1a1c4fe5195a0da290a83aca090d0e283a217c63b0d9218ec38b871b085e18d431586330c120dfc1c38685142a28ec82e907522b7272413489b0a0eb456c257919520e9456e3b186c310e21f7427b915aa32b275c4f589a9232a25ca8cec22f046a0ec231dc63b11b2022a7f0d177219918ee31d862d233918ee7f091a70d9a18ea8d3c62f233b28fc0458c5501163a3c7f086090da2295c372513b943a1cb450950eb93721cb44d74fe181161a848ce8c55234e18247f091af0e5e1cb489d897921d626ba89dd13b134a3c3c867513ba19e3c3c89d86e4a35f26e487589829fc3022c8ce8c55234e18ec30486d51fc146b64e8872d138d46ae518872d148d46a63968a2ea34f18bc520919d0d421cbc31789df1d1e022a8d2c4a90ad62ab28d1c4a91b2d46765258dab23394686158899ca33b46744c0808b085e286c52285d5141612bc51f808b085e286c52289cf0c5a27e41fb8c55136e467e1348dbb1f3946763178a3ea33705242a2519981660af414d4e5b816a023c72d4faf8ab23eba6b6cd6d1435465e0978058a2bf26a44c38baf129d200e73b8e630a79021604288030a8a11d42a050d9828a053c079506b85d6066c1454a8788a22a1a832c25707553cbe5068a1d1762267a350c08b0b5e022c83286a1011616bc83286cd1826436450589cf20ca18b44fc862f13022914045860914a210bc50d83f7095e31544db8269036a3cbc4f291770d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc1b0849d148a10bc343867111b2294c39a81b910b2259478789f914ee44f242cc095161e3e3414241b991b2294c3388a0b139e098c2578849107e1d8c438876b1062251447c85471cee2ec412d89650d663c3c34289f907ee0fcc2fc8be31b7a31941ea81b9136d1cd645d89cf0646098c491894511f209cc29386fb21823d1c76c8dff0ac2345c679822304361e3c6e04687893a0d840538a0b139e098c50d84af109220fc3b688bb10fe1b0c3f7876b0f8e229c4188a3f148a248c4a288f914961cd4529868710b2235c52b89651e1e27e48d283f7227a0fcc270870d16c6350407b8077040207fc29f876908ae0edc39f4a578646098c04a8bb11bf60a1437885610ac6194c10c82011d55235e24e8361085e15bc73b8b5704b6230e34f86b290bf08d42f1485986461bec7a38ed71db219ac3348d168e6b12741b080a71416273c1318a1b095e1d8c438876b0f8e229c4188323071616cc522892311f209cc3838c55136e3ddc4b288591e1e151c4fc90b922ee1bf41fb83d50d0a1cd42fc8dbd118606dc39d485982ea31544db8a1b14ae173c4fc91770d560fdc1bf83b31f3a0bd44c0485791021d8a1b0cc4706c11ff645c8c2a86c3029c52283610baa292c3fe88d91f81200e3c887bd1bce08123fec0a7148a0d842ea8a4b147e17642eb8a51139e279418d82631416248c4a288f90ce223643fe8a5310ae1f2c40185610ac61672401c363224e30fc54247fd893a1eae10b88028f4b145c2558c7e8b3b1d643ae87370f46023c14082850586065a1b0c0a7139e279450d83611416098c52884af0d861fbc3ee876b0f8e279418d8a450a4e3f0462a89b714ba46341af8c0117963bfc0db8d4116c608640cb87a51ad61e4c6f34361814e294405389cf0636282c50d84af04c61dac45386fb0cce1db424e8a4504e60d8452983631bfe42421b0c31b095e098c3b588a70df61edc23785471e921f1c5d08965109220fc3b188710d861fbc3fe85b31246251447c85270e0e295c4fc83f7227a13840568ab70c1e0d8403084990bf206b42ce8223064a3004626835d222e26da2ceca7d0e8a01443cc87ab0f26222c0b08de70cda235c879820103750d862ce885910be29f43a3836106492ade424883f07ee1d8c4388ab71b7617d41258f3a94af12ac28b912e893b029c50589cf148a286c2178d7714ae0e2c51f86cd147e17545258671146a248c4a288f90a4e29441cf90730d323f821cfc559064617642eb8263095e1bf45a688ad114e22c441a83990fce219c01091b91b7a0f4c39b873f0e76178c3cb88090f2206441cf846519fe0f6c270877b093a379c1b48b6294af029c5228d770baa292c4e782730a4e340c6aa87070dde295a6bbc0a71416273c21790a9234e286c6bb91b696a7129c5a951b9812e156c26451b7946a098c2578a5120e60c8c2ac876b1f922e1441888a70f8e0f4c4db8bb10dfe259433391b7154e06442f18a3ea36f0ab4158898104ba0dfc8dac169076546ce04b84c8a34f28d450d84af1f363552854c0a7146a286c50584af139e279485490af8e623e6a854c0a7188e294265dc72319753d3e1968f4ea0071c94801475b8d1e1d6a5ebd0a917ad2a1613990ae8c7709845424011802218ea7f6c5b31fd93b062588ec0a0a30a6405a90509977344465d4b1f89322c7a785cd111e151d6e391875a9fab1c8c7ea4fd982263f625ebc70717ad087e016821e99ff00bc67f489b855e226a857c263215d35963688d6498631c8c61840198e0e006239ec3fb0e79449e39291269f7b1c947de4f018ab63c02837c57720dd08ee02b823a9e0f1c8478350478baa411a7c1c7231f053ec62a48fb09ef3098c7bc4bcb84c22f2a8cfc5a91d1d061e2ec8186a1e7098c879516d860645b215cc38b057129761398a5c9e2708e47894f9b84c615647388c1a9a670bd47cd439f895e2ebc699406980ce01a41cf4d03a29223e44918a45141628d450d899d13ca294c82d84af04c60c6c1b18de9117622e445f83990eda1fa44338d950bae176484b8e291bce371c6814ce58b1e3212623c0a71aed295e05390cd233e295c51a89dd132a0b1c6724a57988e27944f389e916361a6452b4c47988e26744d086991686295e52b83870e3d311e8668b73219a10bc50d8a5114a612bc2ac8699188e0f4c51f86710bc63be432f519f9416280c4eb8b75131d458e7389122a1b7417442450ad93fe275c4ab82ef135138ee71d89a0a11312b435d40a78d8a029a7dfc2810d5a1f1a053c6c7014d3e4e5018723141d34ae6958a0e9ce708045e04d2b93d2268452a89d3147234ac4b44bcf89762f3a5f9c3ed1f252d3660d8b4d17612af687e846b0acd2a1604a82b3150927de5078a03131e26a44fb89570e462af45f98c749cbf146440e4c69839a07ca40ec2fb0dd910961b184248573456c15c894c88431f2c40e842105091dee1fb84af0f960e643b6828509c2175c2ec808f0ef5311e623912298bb04dc0aa40a7814e29025e6c5150dda397c63449eb8a320be43764425863a098c7a742ef84d20ae45e642dd87da126c21a40a7814e10941568a0505ba0b8c7db82ef05f227ac7da89c9136228544cb895f13e602cc191841485bb029c16e84ff09da27ac469c4ab0286174216ec9c9084a234c16e90ad05ce0a3450288f1123a24fc4ef88a1142a) (ReplayFast.packedGroup 6 0x237c37d506993be1c9483e4fe193620d944ef4fa5a29e3d627bbc25f044e08c41874f2f846e06a244bce77112d3a0e50e8a0d133e18ec4b34dff941e287c4dd89a117c225a2595d167135521a61308f768ae3427408885712262005a2cdc1110702396473b859a839721a40e58e829287025414241cb90d216b443489430a06072c595494390d216b44a14a7fa0ea281a4a1cdff06ee3cbc00a88690016102c84d48f791ee24844a18a7e9eab23c448e893f14fd3cbe6ff837703961b146ff88691e5e3eac7f041cb9bfe21a40e585030b5a13b40a483770015072e36290691eaa37fc43486c70b5a21a47978fab1f4a420c1078c7f0356072c0c75083a13a005a834c8690b5a21a46ff86c505ee41a44348dff05ee140c6d75081933e26e4130899f1372259c83dc2b317f141a6797825d0c6a44b27f0c11122e2084c23a915c9f4b0ddc8344f559bfe21a417180cf169537fe4348dff1d0716b40534dbf8ab236fa73cc25f0d7537e62ac8df8956f1b2c55b4e398ab2261c6fc894e9bff1b2c6ff4dbf9b7e277a6ffc6c510d216b455b4df9a3623e526e0c381054936fe7ca8996965713b45958d77829234462a28fb30a81321e1738c869a0f428c5ec42b7855e0adc4b54bc3855e2f0a681c1a10bc52cae27584ed079e466a443c0c7165521a6434888697eb2fd43884c919bf21bf2542ce31175d21a636586db00ee3d5c3638a3b150a1b143638869140a340c51748698d8e28143638a2f0db601dc542837505c60a9405688690d8e354451e8a430b1e1c8c64848698d8e28143638a2f150a1b1c36288691476340e22e8a410ab223c448e89b11486340c130858f0e46097431a8d0b17263f52681c559095e23c448e893f132e26c4521897b04c2163c39182b10e7a342c737889912be1a4c3b48e9d230e420c42387dd1a0d21a654286db00ee0dd417182a317da015402b8675216a413c0e4880310d132ae3428f1899233d546424a858d962a1263fc20f02220c5483d8342867312bc19c4c61950e0162623c4a7086d31062c78559095e3e5473c88ad114e22c441a8399159e219c6de8e211b2a1fc4688877e8eaf39641094035806a1d5c1ed421f84c20abc10f8c0082b3156c0ac85b891df23bc71c8d6e810f15f472c8fa7010d30fe1528fa5055530061308365055e4202542c6c50db601dc600857d029a05440a98cdf062e39642a1835b00aa04e40438a8498031b1436d8ab700ed2f2e13089b0956f04442a0854508ea337c7d58585062a04ec7ec8a8594f6115c00a821294f7114c1078016906727fc50189d7141a26a4507883311be3e5253bcf5700ed295e2d78e8e80ef01dc7f9439f90da3e72138c7310ab212bc3db88ad116220d41cc876d10ce2c4c0108bdf1c4237dc138826f1c5216e439b815d0ee2026203bc0770b4610c44e78a451436282c03b852714ee28fc52b838b0b5e294c04586cd0baa292c51f8a351246251447c8a5120ce19c41cf4a778862273c5058a1b095e01dc2d78a531a9628d452890671f35295e21889cf00ee149c13985af1a0527de17b86390dd9087e10f8e82903b18d440e443180ee168c21848d78a2a2e0a443c6c7142920f601c8f1a8b8f0bdc2e38ee88f571b1c39ac9df1742257a218c07706c216bc3d582730d8a10c441e8e9d10061cd40258a1f14261c8c50e483d8d8a161c3638a411486415c517918706461c8c65586fc8e6b1b14363873490070bdc12e815319591cd65208a4320ae28bc4af8723169910c6362873508611eae1b085af0d8a1b1c8aa8a411486415c620477b8d723184359473585f21b1450685af1f26012c12e815323691a1e5d88968893b25a441e89ba886327fc5068fcd13ed10860a8814719210ea6162894e86c31b1c4e441b989720fe46274077885e029c522849d06c206e451f85d50d9a294452585d90bae286c50584af139e248c4a288f90ce22364529842100ee1f1c3e78ad907523c3c4fc877b1e8a03dc39a854087531f9c1918a1b12ca2ec42a3854101ee05243bd8c7116c627e44db835d09560a942e783a90d7501de5258a3f0ce2273c3668a510646098c50d8a0b095e248c4a288f908623c3c4fc91a507ee1a1c03b8f2b0a820fa407b85e3032236fc142808f0e7e1dec4188f450f561d723bdc7e700922d8c386913c80ef28fc29386cd14a20c8c13184af1246251447c85471cee1bfc10b8c65136e01dc4188f450e6901de3f3804918e2138403b873f110e200c026866c8d0f12bc45688a7106a0e643f38f45227a1cd453b443192ca02546fd8281050a2604156819104ba178c0fb86bb086200ea210ca3f0baa292c46c8a530ce2273c3668a510646098c5058923128a23e450d827308421f1c3e58acf115a37fc76c90c11e8e0d741b5801919e615844db898114fa0b7c12e8217075a2d441d9813500b1108651f85d5149623645298671139e1b3452883230bb2175c1318a1b141612bc491894511f209cc343885912ca05d478789f9234a0fdc7a2873d0e6a3cac2e7854107d2126c07b85e30322235c14290c1011e1cec6798b631bfe1fa43bd84211172179c53748d784c622b445387e718e21dea39ac5471cee13246de821714f51a1e41888350fce22b439a41b9814e28fc36680a714a2029c50589cf04c6286c2578849107e1b0c3f7876b0f8e229c418876d0646)) (q (ReplayFast.packedGroup 6 0x292c257899d15aa22b445387cb047a273c1c3826313ca26dc52e86ad18b60d7c2ee81d0847b01ec2698a0b14b2294451a8559133a279456a88ad106a36f450d84af23721f2c8b785af15c21ffc3ea8945124623e434d8ecf0e3e26dc52e835d04c23bfc3508eb31d8a08f42c68d8e95c3294403d8a0b0ab22c0456a8ff289a72f8481c90a318262b848a284af09a61b54371916518c615644ee82c71329318e89188a71bbe0e1c6314ddf93c617546ef4c63855a2da41638c631299134e37182ad231e134c8c8c38718c5463e4ef8b6912be46161c39068a073296451b89e716ea463c5204c13a28a304c34d918520721b5467751858d361b8c5a489df059e25ea570c07b13ae2dcc570898ea14745142d78383214546064f18c17136945e64ef9177982e26c252cc5af1d1e29648bac5af18a908a6114821294b339ec03d8a5914ed45c615d8b4294b31b8c3688a58a073070c81c5069818641a2006c02f0056003448b51678eca1cdc05a8ef2a2a727341af89b49aff2c043f48d7ea28b451489f4d7f863a35fa8a2c6e30daa296289fc6e3225f26c415d89dea10700ac3bf4efb93921b544c44dff875a0ecc7ff8d97047204d609a83589bbf26f4356898a97c327645b989910daa28524f8ca310c1627c2598cfa514752b8636a8a04959b25ec59889f28d431f5c1cc8297159a37c203dcae100f616846ef407b80f6134634c8dfe80f71b24367909b0dae16bc03d8c5109a214f203dc5af1d1e1b4c03d86c9147e134e89b899680f71b4c57090830b5e1b2403d869b225e00dc38d8fa9028a134c77d407b95c216bc36486a117c244bc03d9175029642d685a8544a26f15ec4af407b8a2201ea350c6210d4144ce7fb86e0a25f28fc7fb86e885fb46044e44257806e3c6a0ccc19903e207cc12b82fca22f28744b3899f13720b348a250d594ba29644ce4305a2020c144a650b9834207ba85ac3cf1a21336e17a8cdaa15311ac23285b4956f26c486a8ab6a13b00e421b420b9e5614f42a0845102122edc10541b98bae06e283ec101061541a616d82a495c316bc834907d15c1404680889e0a0d31b2483486cf2137295c8665093a3522902717c50d1c5d41a68348dab8d9236aa66ac25719a9424612c819f03ed2f9624d8be4a10716bc8c2507d82961c6a61ecc3d133d41a673d86d322313e9630589f29f272964371410f821e344275ad0090dc539ee34d8dff8b5e1c5a61ec9d12126279a60fc16918793036201843497c31c7c0a58d110a8a0f3c2ff4bcd94621cc44f048d383860b9c6678c72898b420c4eb43859eae002a194c3850ead021e19489968017002c053861f010e200c0a981111f9a234c34b91310989234e05380870016168c2d6811102a6187c4018fcd181a1b2c36285870eae234c2be83170d0a11743638319031a18142048e9d1bfe2f345f09152979b2f345064be19f261c8c50989af17c22572606c61f002a071c30086970ead2f6e606870e810f002c3628087002a168c08881530afa44c43658cdf19ba2f6a043c0a700161b143658c1f0d2e4184827810b0b46021c00b84531bc6337c2be4c8193ce0d944dc4c7593562cac26d4c1f801604440a98756810f05440a980868eaf1d5c18b4ab7942a26c463a895e91fb287c4d089bb18ea25a244bc9eb0a2a10ec4fb80388d0f283c3438a1e865328145e5873480172adc0538e7b001600540888d108017029c55b8e7b183e005c89b88970ad6002c7ff825b06ee2a04640400b956e029c73d8c1f002e45c41e7800b014e187c55b8e7b183e44dc2a3905f0d8a1b2c29385ff0c0a1a1408886c70b660c441ae8381038e397c75a88fd229e0ca2718c2611c610ca683f8f588017029c30f8ab71cf6307c89b8547002e225c82f86c50d9616cc293831904623c4c359868522e21b1c08883cf001618141ae8381038e397c1948fa511f939ee34b8e7b20c3083433b865ea0bf409c6714eb594aa26e44f383650651307e0898c1f15213a0e2fe86b499bb015466e4cc793ba26bc77f8994956f1b148518377156d307e8c88c1e97db418451b8a1d13ce26e475a84da979b418450e89b912ce2f844cf4bcb9796265a419c833131d234e300818d2265166e5028a151486417c6f84431a132198a053c1cb086216846638385014d0ea615c83a88863072c36d845d0b3610c42cf80a68b37072c2cd859f09fe13b4469859b0396167c8bc8ce28b37072c2d1859b03961b1c7db859b179a1b1c36581cb20d23a0c1bb8bec9d07281478a8a4320da41f25f6ce8317d941a62cd86c70d96171c0e54bcd8396168c17183752135166e0e585a30d8e1b140e59091179a166c84e8f15148241a4521509d8b36072c36390910d961b6c72f8d5521460d7447e91370a8e4272851c111001542764ef907f232a1c947ac4bcd8c662f322cdc59b0395426e00581490549424636386c5039639ec10686770cbe1a145208a43022215c42a0831506ba151c18c8fa49cbf18d472f4e8380ae15ac2f7483d8a2a27dc4f5883c957b175432948fd941e287c4f489bb134225a4196863a8653287447e8a55128e279c4dc899f12ce3a0c63a832b06521f545698abd1ccd3a0e4f383651d05420e4ec913f13493c5678a89f2a0fb41744f98a15095e285451d8997136209846dd45c78c6a171c72f803a9e2b3c5451d50758e26) (q (ReplayFast.packedGroup 6 0x39542ff8d8d1f320d1c2be906ea3f71a5c33a86b508e21972883d107060d47e633a84a90d6147de3388a42a3eb3ffc8f9c377076147c60e186231ca947be17c85070dd92a2663e8a1f0d0e2a2424e51ed941e153c51651eb9416153c51451e98b9e17342558522a3cf1fac42688ad06120c1c29986ff030a0f1c231821b1a2547965288bdb14a5478e16d8d2e9e17162c8e98f0aa3c3169438e4cf584d609b439f844719e92fae0598a8d17d623ca8efc0ad15e147762588faca38b009455a88f29527310c54991c4a3b727a403b89da8ae700dc69b81470ae547662a586bd160221147bd91d78c8a14ca8eac02b005a3d8448651d38e1e093438951d185ea2c0a758c4b11d61239e2ca88e6a39f26ec77e89aaa39b0c6c39a8a0485fb1f5c17e51cba152131a8e4c031105d471e338865ea38b0afc0da8f8696df0dd415545098a122dba8e1c60d0dbd47061e98ef4a37f1cbc5b951bd9ae646ee69f85b898ef097431b8c769a4b23cc2ca8d24a36f20d469151b584c222428d8c5490b1239ba562c63515893d4628a8f50988f0d941578261188d3d463198b6e897312e42ed8848946f455451b8f571ea146a627e840509e1469e09e858288f311e423f85cea3031dec8c09018a34b140c202919b89d60544277512990e244a25bdc0c516f52cfe52f840703862cfc00b80cf18d53c9e25885490dc63c9c264518f91761c52763c4450d1219424fbc51513ed37f603b89ad13b6289c34c8ec684f724ec03b894882472c0456984b11d761be42638225024611b43ac874500a21ddc407888b231e466c04c827b1bfa3a0c424519b800e0f6a8c7cad30962131c236884507aa19b46fe809900e601c442486451d8137f656984c708da36f46fe8736a313163c2c489bb00ee26b2792cf2509ed4606256805704bd45f6521807714453096612895ea2eb07fc1834f819f0220fa8b6c3cb171d3d464b389e713722954515815d0b1630847a850f9942612bc50147498b1e1d226c5c5951be131f66c58077017b31f405e89fe9b1336248b690f8a2cf26f439289d0a28b3ae45205111935a0d944ed4c7d817a31f285ac9e70a9e275a84dca1d0e4a2762592c5a716493e3e7c780dca0cb16942e447f39ef244443f94fa79cb23e9c1884c6f98de43e4388503f8c3e27aa81cc191050d3e861f883f514d13d5e4668a2b146e15245064e838bb619b26fec2650cda34562ee8848988f0cb46fe4b05879e115a3bfc747102e12bc6b784db0efe001c1ff46a188060f8421b40df85ea0974699816901be08d41da40df806e029412e82f51eba34cc0e080df02d201646ef83b5029e04e407540df80aa015c25381a907c62d5c7418436814b0bd401b80a5160a1a84314903f04ba3d74699816901d6027c06f84031a290ee612e83b8960b029417a80a102de3252350c0a5006e0bd40b480eb0c6e097469980e105120dec60f40e185ea1a8206fc2f5006e424402c8037094e10dc1ee8016814b18dc052408b80ee022a05ec4b1095e2842052c0bd01be00dc06281690daa02940708439802a3e82070c0df05ea05a466980bd018600dc0a78c6905122c1205ec62905ea00dc81f80df017a053c0b4801719a6100c050843b087211e46cb906500b1037e17a8037207218a481f80df1b2e3d5c05e80170806311a06fc0df207218a417a8037207e038414580bd029e005c1d5840303ca18127abc0df207218a417a8037207e0f747ab8016a07318dc81c503b9b2e40ec02c503985ea00dc12e81f51a66062463281cca013066c0df81f29eaf02f40b48c9498e731cc0e18cce9e5b09cc22e4ecf896228b273dc0c509d9372619683651f2a04846e488b298070b14196854f1071224616283651e5a16be3eb81208b57268c7b989868b43273c7bc899c88670d740ba917c83a319dc44886b280ef07442d088d900ed01ee44a843280ef07442d085af0b563d5c03d8e7b00ed1b76059829b0bda13822d5c1d10b4216bc2d586dd03a245d48cf91808dbb0744767909b1eae07442d08e7b1d9e45d42d5807b0dde1c5c38d90390d0a12bc85a919f06ba40444de89a50baa051413488490faa21b48b386dd2012300c8a25167951a1b944a9860b228b23144ea50b58e36467c4f081450dc6402446290a38dbe182c4ea509ba33e276281cd19f13ad3b3e2d5917507161cbc60b8f931d671b544d84e858cd219ac3ae4ae187061c6a564c96f05a6254a2d5c1d10b4216ac2d7cac9164116ae2d58f5713a201ec73d81d10b42293452385d5141a28742579175137209a442487d50b5e467c4f345af85760bbc37289670c1605ac46289fa8b5707442d0918889a30c6c6b5859c83a313440e885ab15c1074603d81d11cf6029a0e8c5af03a1377e0b4917c94af44ec50d41d1a13607422d7ca5700f607447ab85af15be01dc3668d8f945e1ccc4ef4c6386f22c1a0e8c5af03a201ec56f80a698b71e7c2704c3d8cfa1ad2609cb010fd2460c61e4be1818a3a120e8c5af11b216bc0e88ae18e362b260a7814b216a2b2253bc10102f60c2a52cc18d038d07462d788d914ae0742350c3b91a6606240e6458d93560ad44c844d38eba1d6439f9167016a33a211ec7370e7e1d643c881fb063e41f20e8c07b09a629dc0e884d31fe107462d78a591d5e179403d84d3143628d44f28a0b14a2156457087ff0faa) (ReplayFast.packedGroup 6 0x97425586370d7619cc33c868114e62e5c84dcd6922fd42062d380c5235141de1608b18a0e307140644fcd86c2273a77dcfcd170925464a8905f0af626224a8cefb12a21b8c1638c651379417e36a89c882472b4c0918eb8a04f27447c7c6cd13913cf616f920c9e7314142b94f3195be054c58347af8f5e06f2719cf731c663502797c2690e7e1cec3b4836922e93c862808d369dbf10442634ec79f1e1322401c01b1005134613184d0963f35ac58f45af855e16ba5f6c70717d931061c591cc8e571cac62048e78baa239a749c6db0031398e00a916c9cb7098472d4a938c1a2a4a6f7c2c51e71378e2ea8ec6822704343ab41058d2e2c2a00bc105002d04360868016819b033400b409d813a005a04fc09f002d02a6089801680db01b400b4013802602a26bbc95712b63aec4b34d2ba16a276a668c1570b950d36175834c94c700dc5314cc7932228444ac809514f532068408a0c98270b143a54c0d81123ae25aac0bd145626e486589671d2628725a2c54f0ea52cbe6408a5483e707cc4c34b2d93b612c44eb4ac58b62375253cc59513560d944ec4a618ab22eba470d0e92195228e73b8de2912313b427984fd081508ce1f08c0c824f120c1d783ad026e08cc02c411f823e049c2dc4011807a00443659076873f0fdc25b85d5112a0e7a442c54b1e6116be2d78efe90670e0c74048038a6a14cc08c83bb14f11fce45c87128a3f163c391883115a620d45678b1710c631148e991ba89d30de41d7442196aa09fa204c121065a33421e7c2e90a0e34dc530840911460f3a204c50711090d361a683aa879f409c2748c6a8573179410ac6c9014d07d615c894f130e0b144d241f393160d944d041e5935e46244d5410f8d92002e053808503e6002c342810e8017029c042807711a6079400586c51cbe0852087c6270c0217fc0e08403002e108408741f3814e189c0f98b49010a397c03b80a7010a0ea40f981e50c4e002c36291550d96290c1e7858703ea22da1e7c07722aa290c6c486010bfe06b41f68409079e147c07b853f0a8e20cc3f988bb11721f5c5808cc70e9244aa3f9ca431b12485a28fd1551b12304c41f859a83e7079404280a700ee002c36286851cbe07cc10a43a98a0e031476f4215a2aa290c63781f591722c048c18a4083e70bec0f5c0c315f9079e2cf92051aee2cba0f2c0850d8a029c31389eb05f6097489688030a8205040a591d0810b029c31386c50d96021417b825d03ca079c4fb8803225a15040a0814b0765079e77485c70a3d0796053825d05ee3ba431384ff0a0644b401d877b158a16b42fe90c4810b029c0f380850b5a37ba042c6cb03ce0ea4042803b03ca07ac03b800b04b208540f9818e810b00ec0f986cb014e079c31381f503e2021400a85ad03531bac6bb84ec810b029c0d48f2f00ae422427f859f165e021482f41f3814e1b2c3f981e683cb029c36581e70c4e07940f987f383820ea6053807700161b149199027233613fc8aa907083cb01dc00580a70d96079c4698d890c4e1b140f28b450d0a1bb427f91551a563c84596918283cf1b2c053862700ee002c36281e700760ea417381c3001e2e6c731822f03510ea64cb8d8914863ed4520909b0752275c4708937122a27fc4ab889113510ea67da89df0752257c4d8832d012a2e8479e87f30f96286471b89c2a137459c84d87250646275c4a9863b1349079e362923503ce453c52041e78d8a1b2c91a80a70c4e01dc00590710a2a12ac37688d303ce1a1463785a3148222e42e48b010a8e44920f3c60103ce1ae291ac07715ed48ce2d6810f8026043a918c4070bfd48be18c8312a45b169438b522b84c237261618dc89e6723347995229975e257a913c9d7175e254a8add15b1465488e0838316a2b7488c50442b98572456c4c552258b163212911c963144e348c4cd4ffd888a3ff261ac3f7186a2ea2910c57f15b9487e1af8e5ca43b2b8417483832411486e51184b1140948661c38e80a42f28bc50a89df0e562d1a90ac37f0761484e0988310a157274c13189a08193032400b4ecf9d9e283a847c36b211d393e7278a2285fb0bf451d4f1793be272487190ab063a3c5a908cceb19da25ac1668c65129508b62418f1304590d461a88c66a41f1adc7f1c6851eb10d461a88fe2a41b2e14905c37d24130544152505382ea145c2e94cf78bb221240c085f48fdb0c343f685369117264467b858f00ee2682337c88b0cdd40a621490528fdb201c3f64c5b98b61e52800c2e52051398e00a90009bc7398c6f14e359c6a1be272ec2691cba31b223bc65f0cca11dc22a507b8e2e054c38c4f39865a3ce2827c31502960c3a7ecc9d91316269473789529f4f17545194e6d932a284c736895c9e631c8c2c58c0a845b0c44116813100b13cae130907a95233cac54880169cfb39f46b74ebf99323e9a53dcf31157d024e2588eb9098e3d14049808d1d7d21ee33890610cba197c8278a7b152221ec09d8fd8a40f152c71a8c8e87bf100c1ef8434a24f294452989e5224e273a902c4072335480e0a185caa403290c517858b14452f5675c854f17a947fe4b482c1137547f627984ed080a14925f4c15317d147de85286e2a0df07040cdc19b1597188c5654347a3ee1a5c311834714aa47c44dd8a531e32305c4f443478d2e188c35982590d62197c32e847100b2)))) (q (q (ReplayFast.packedGroup 6 0x21dc01884c906c220ec5a5878b1b9d01ee3048f091fed01ce4d8801101a228f4334866b127e23c448e86c90d9628144cb8bcb00e61464283851b145e415c50a89f319c601ec17987231e62290a179ca05095e415c517861f127e23c448e8e371446048c41f88631be216d41f68edf0bfe147c34d8a4280f712bc157873118be3c0445687d7073233843b685dd09a501ce30f86ec80231b6c0398011103a01ea008c0730db61b2450280a71446153c401801113be0bcc45ac32d1fe50046401919514860ba436480a7144628140398a3b20ba3ba474e8f1513e600447588a1490070ba4039881d17a50bce52191950e4a2f6c2c38d371c9d01ee4bd8ccf147e28ec82e8a3d136222d40da82f905e6277c4cb8bcb1006290c03b86c91446281490d876b00f6229c2a7835d18be1c6c2d48a2e9007277c4d8893f11e224747f085ae80231b2403980c7103a0042289c6c9140901ce51d905d147a19a4335893f123a146428385130a3628bc82b8a15140a029c4f98ce3095e0fdc511905f242a0ce441f884300e62b4c4228871004214cc4018641030217e25e9cbd30c12327478a4bd38d9228140538a230a9e486c51d905d12f6333c51e8bd3035a06bc5fb85190a0e146c686905f142a27cc41f8f23108a2ff6320853297ef3dfc1b086c9014e486c51d905d140a28f4334866b127e23c448e8c650d961bb44ef89970c660a9c13186ad13e602b406388950f8e285441f83ef09a12f4e36480a7243628ec82e8a05147a2fdc63286cb0dda277c4cb8633243a27cc1b090af04c628bc44a8f9f10da2f4c50a4bf78a32141c28d8d0d142a30d44f948b5947e1b24053921b147641744bd8ccf147a26c40da8bf7148622d428c85070a36343450a89f31e2a30d245ac6cb0dda2f2c304889500f621b41ae8bfd11692fde51d89b1147e1b24053921b20ba25ec8368e871d3a3c545fb886d0d962f2c4244e8792f626c451f86c9140a029c511854f127e23c448e89df24563fca71bc0770d960e140058dd980960d82671c58f1a1a01dc5214ca38cce139c51f84ab13e63c646678b8112f5139e27386670d9627ac364899712be281465189f313ee3edc77684ab179e1aec1b083a50af9328e50286cb132e025450a840f0b8e333c4bd8031179e0d8463183851486288c727854f1cfa1d4c05689b105c62d2a5e7c97b199e28542578a3d0cd219ac49f88f1123a21dc1918263144637ec41c80770f8e1f2c3788563148629f458b8cf31c6d139e37785a71946101c0b68ce3018a053c273895f0ba217342548bcf147e1b2c37686c9132e374415681a9012a288c2c191a71b32484c1b04bcf8b4e338c06780c5179d338e3778d15148613b4592850109ea28fc4af8ce306f62bd436c4d1586fe3aba671d0771361328e2d38ce3147e13cc2758501019e2f3e4af815113620b040a78eaf178f2c645214b7d96d2257a135c26b1a29047e172811e95d311ec256482792be0314203893f11e2247437782ad023e26c44138a3f0576434c4ef809f02d242c4077814b21f6053408684fb0a02288c7ab8eaf1392281483981231486480487f48278a0e117477482af13bd0e364af80c512be26c43048667104e28fc15d838d13be290c34d8f18904f141c277438d92be0ab44d886090cce1c8415d90d313be09741c690bd093f468c35d438d99462f1c4af8b7d20ae281449f88f1123a22e40918ae91445047e0638afc81ab28f4334866b127e23c448e8a2f0e46416406a811f0abe1c3c7128758823f28bc06a8559140a2c6408f81fd858e1b5c4cb411f945e1c8445d88f101aa157c82c88bf10ce443451e8399081e1b7c7d28a3b123a182445c887d0a9611bc58c8ccf055a277c12e811f01a219ac3a2879d00a220a43ac8e011c4a057c2de8dd9082e3aa426d86bd179e07f45e0411f80762e6c8fb40d596321c8482c8a2f071a22ec45c88bf07322c0443386df0dfa443424f85b50b72105c4788225072e047c271874501aa209a1c6cb19199e1c8482c8a2f0cce1c4c3878685071a16d42dc849b07261b7c30489df04ba1ad21c6ca2f0e424164387923d0e26474c58c8ccf10ca218c41a8b010dfa28f41c689df247e38546618e871392265c36b8b6ca47f19a4754523d8d1a28f2754ca3d1b5319ac7aa4ccf999e25ec6d48a3f057e26c46328ea8a4773fdc91ccbab14853cb628b8b829b533cb46d45215817a1e543cf905e9b53333c754897b132e0ac46d4505f9a1a461a7c7c6cb147d3aa64bd89df059e0b0c7f94ccf92be25ec16482d31767117451f4b979b2e0ebc1d6817304b601625adc16d24291a465ad86911d51274666782a292a33e3c1b089cf13a22e5c82f8951176548de30e808a92a30d844a889ce976726241b089cf1766268a919c6911585402e34c900aa42f1a5c72a81d11b1947363118f18972f46b43978721137a467c4e947038e062e5a8ddc547170546a60ba91d0a3370cb475d4fa99f5213b28c4c69b201545fe04a8f32a2eb0b8c376516d82a62b7a8b3c1890349329e2028ca69563321445d839910de138c5588b28982b152c60a512d8b4a3ea45784c158b1230547714aab87ee206c41f8aab105d38c67188bb0939705d417083b2937f26fc59989ca89331a6483d4241893209043b24c9f87b6327c2504b4f86fa2d3c0a18b66a2570df416f83ac972f) (q (ReplayFast.packedGroup 6 0x30ea287c3cf147e1a6c521872116e50f3e24f8a15019e1a6c52183cf0d96257c4cb8b25145e02141b08381054a0aac17185fd13be13bc6fc84f91409127e34d8a43093e200c26e914f0a1d200e24f86cb132e1a6c5218685145e41643918899117622e445f88350732219c88686c9145e13545028e37095e15645308b13001a048c511450f893e1b2c4cb869b1486135434283dd0d9213744ef832d11a60f7e207803d07be030c28c82e902d603ca26ec6c91005127e34d8a4307ba127c51f43df940a257c5e789c9070a288c727854f17b50f764f983dd188228545fb862109ba100c2ff86850d36290c5c586cb185228bc82c8bd30e4622641b088b9117e0e045808867054a0ba4171895f13be36fc0ae8a050b7a143c24d83de98533d4461480389717100c31085ff0d36290c51f872117ee142666786e289bb27cc26e8bf71b1600e44af8c410c4236e44cb8b8b1be628fc7438509140a2f3c4e44e878dde424c2bd4df39ea20d840428a2e9b732fdc66786cb147e36e416b8dcf9622277a6dcc6cb147e0f745fb8ccf054a216c1c38f030dc5362e3108bdd07ba362c04f82db21660a926c5c3dd17162fdc6678d8b054a0b8417489df162228fa6c5cbf706f636e44ef8a2f0e620e1c8ab4b8b8c422f741c0811289bb27cc1ee86210cce13745c584ab1b160b6c1708db9055617f43584db9985228fc28b84ab07020d744ef872f132e0cb40b58153070e172c5218547224a3d6445387e7147a27243218d409b172e2c6148a3f0a2e12ac1ee8bf7199e188433382a5054e0dec2fe83871e061ad40a9816b0702290c12785cb0a8e3c5a614c2e91b712e2e1ee8bf7199e28bc61486cb05d2265c152808507020d8226ec3ed13e62fdc667895f09ba30a46208a15145e1b2c4cb86c91715327625b854b1e1a136a5c5c08506c228141c284af0ab229845118831106a01244568d8b18be290c63189de89bb2fdc01c84ab09ba2e2c51f85150d9239940a3904507d52e2e25586210cce2e2a26ec4ab17ee00e4310866709ba28fc5c5c6b117ee333c34d8bc689bb12ac28a86c917150f766208bf7199e0f741f68403193a277c061803902922c4451f86cb132e137428a84ab0d9205445c5ce651716172226ec0ad142a28bc0a88d111446162425b854b1e1a137264ec3dd080602b46208a1517ee333c310866706f6327451f8dcf095605b40a886b10b9e1aec757868504b6290c73b87211a4a288a6e7ca2f02a23abc52187230dc532761bd82e320e20a8a1eec0ad188228543778bf7199e18843338bdd0186050c0a78151019200e42ff86050d0a1a6c1508a431b9e0f74517872319390f763108f510956142477a83dd075e47a435d8b9704623ffc05d4dcf948602b450a89df0e4a373c7a88d749b9f290c4ef8725193b34943718a23147e1b2471b4c41819e2fdc2028ccf09de13f42818c29945e2c6c51f4bf798e60b7c4ef82e7147e1cbc5d3449f8e42103c3718ccf0386127c061900120260dec31ac997058e277a24fcccf055a257c01d82d11eba277a06ac61112f626c439086670dc6305c86989df01aa097424f90b689a3417437785b3010a28fc84986670ab230a42bd8f9b18362dcc64e89b112be12bc25888b113be2854511886704ba031c04586df09a21ad424d85b50b0e2e1c59844d180ee1a7a042c4d10c3e1b2450280a71446134430f8085199e21dc28fc01112bd134626889df010a333c13985b30a3e257c31a80771d0e288a28fcccf17a647bc50a8077144646245fb44d1810a333c4bd832304c616cc3988dcf1446152c5638421115a229c00e822303261f2c4028a3d123a24fc3348c410d92281428f84d1088e14cc2c38adf2401310613180110d9231026e7c08504e616cc03b8bd28c6b021413985b317a502167548a431d62285404289df1b9e043c51140859d52290c7588a150e4618d4333825d23de1aec364849b140a02142ac8a230b1637ca754c63504c6199c03b8a230a963aa439889df04ba3c64364869b140a41741bf84b1150a377c4af4ea980ee288c31a86671d52277c78c86c90d36281482e84b11f353aa603b8a230c6a0c8c13183031b9e3b7c50a4dcf9b9e3aa4162895e9dbf01dc5118ac7114e2014456854b0cce12dc2c4876d0a664174322869b15a21acc77281ad049e26c48a9889a9d6316cc39190591d6215642894eb18c6a0c8c3338bdb1f7a1a1478c89de9d53373c4af8e8790ee144a6e7c507103932763778ccf212644ca5fbca2f0a96265c1918263060612dc5fb8c9d13e63a74364895f1072281264ec263096e28f451d8ee3112a20fa5fbd05d145e277c398916297a7439c51748038d96265c50284d305c60dec80d8c65054a0a8c4af80cf029207145e7875706c1134e269895f05f201ca269c2f3145e28144d884d313e61b2c5e5851f20ae265c51e866b11e2247404a82b3175e20c441d8ad3159e1f4443182810de60c8c1b08c63070a290c7858a228a3f28bc90d807720f238da269c2f320ae28143658997145e3a748d2895f142a338c73742f385e6187c27342f3a0ba00444af86c9140a029c511921b0d96265c04a82f317961dac4188eb885e71b2c36482e305e63bb42e38f1485e728140538a230a9e486c008895f147641742d982e31dda27cc8cf8a43232a3ac45c686cb1dd2265c667897b012a) (ReplayFast.packedGroup 6 0x26c426983f700e6417472f895f178a20fc0f3c6cb1c1a265a042c4d307ee01ec4ef8085193a127a008c01108b902162c7858922f9004626983f700f6277c03981e70022257c1628085145e043c5118dd1012a153c43b833906c21654179408589a628f40f382e707ee135403d89df0b661cc40428ce31562290a042c08506c2134c1fb807b13be01dc1c18a23198a3272179c8331485079e269840f00f6277c039905d12f63c540f3802d036609444af8031147a24fc1798a2f0916290c03b8a23096e2aac424826310660d82245c3f717b21c944398871104222f476c91c885e701ec4ef84d300e64174398815d182a288c03b8a43232a3c92128c0730021079e03981e70a3e01cc2078f15199e25ec26983f720ba17d443a87b9123a24fc439882110da2c0403d89df0a1e00c443581e1091628f41288da92392157c62f41e780e6103c78a8ccf12f6134c1fb905d0bea247449f88730f3e21b459a8b0100f6277c19688f10a1e30d470086c1096e12ec13f82811446237409280771f2a290a03dc07b147e1b2403d8a3f0d96281403d8a3f00e6029c51184b10a9e079c82e89970c06290c1798a2f09a20d8460d82631ce113462d48e7485e701ec51f86031486265c5028073014e288c258854f05e6134c82e84d106c20de473a8423142a05440a68c3f136239bc130895f189e3a741fb89f28c07265c502807b147e01cc0538a230962153c17981e709a628f40088c85150648a2179c07b147e01cc3018a431006029c511858b05e5200e03d87c88c0701ec51f860305e70bcc517460380f628fc2c38e750c05135e5e084d707f90f7e282803702d22fba03dc1e70dbe01ec0398ff70c12199c12e88c280f73a3c1ef8a2f00ee288c2a581e700f6126c1bf85870b6a051c4318b010dc61bf41568e1a80f7079c039866700f5200612e857887bf079c03983df0c0f333c89943df89a6199c12e85791f4a0f7a2bcc4ab1fd101ee03d86de89cf155466044d380e628ea1efc1e70dbd0f3e2bc8e2e83cf079c51f8073079e3fdc1ef43cf8dde079c51f90930e42290c12e807302da0dfc1d982ad079e12ac1eecb310dc90f3e377825d03ce28fc84986670e42290c0b6837f07660ab4039807b0dc9079e36480730022257c5028073014e288c25886f30de20bcc517872314861b2c4cb84d1175e0d84418883b06f239d440287d1198a14d443480f71362054461f40d584c22c34434407381aa28fc30f80730d36290c0f387230e4a28bc27389de83cf0f3c06a8a3f09a6181c06a8a3f07ba043c4bd80730d36290c1e789b103ce3a844cb47c98d9228fa303c3dd079e26c4039869b14861a1406a8a3f14de17ee38f836087bb0f3c06a8a3f14460f74269c9df0d92134a1eec3cf136201cc34d8a430d0a035451f83650e2222e458081e7132e0cb475d851283cf03547c74073879e26c483d8a4301aa28fc30f86670d661ac4127849b03ce0d841ee8a2f0e4617ec36589970c0206b403986ed05f2277c7f0832d113501ce06a8a3f079e1bac03945fb9486035451f849f12be28bc06a8a3f0f92035451f8f8310ca20d4691851287bb035451f81e706c2187c33386b3049e41ec52186c90d9628141c289971446153c1ee895f012a3ae441a88ad1f2a0bcc4ef43dd81aa28fc3658997079e26c483d8a430c3e27ac4ef8fe10c021c9419685fa83cf035451f861f0cce1acc12783cf136241ec521836b07ba28bc36589970646079c4af89eb13be180439285fb835a226a0f3c0d5147e1b2c4cb83230d9228141e789b10c760acc50a887709fe079c51143dd81aa0f7451f449f8d96265a1eec08508b90e362d4871681ab03544ef83cf22ed066e60b89de81ab127c34d8a430e420f741e789b10dc6035466782c113e6037c4af40d5893e1a6c521872107ba0f3c4d886e30dbe434c06a82ad199e0b0450a838d104e17f40cd450982da1aac25491f4893f0f74333849f145e328c35844dd8b52345224fc3dd0cce1cb478c850887bf333c37243dd8c46333c60743cf87ba0f3c2fd8a431dca25ec667849f09ba17ec52183dd0c0e25ec66783df093d143e3348a3c87bf181c66785fb1486277c392850f142a0f3c1ee86670d96187c4cb832d10060d841b18bd304c61b243598a05049e12bc5de83df10021db431f8a3c90070f3c303866710052e2e2a7833890070e0430f8f770d651f26511871f8d920e12303c3cf1dc917ee1c38b068a1f0f3c303850f148616c438f450f8a1e181c06782ab0bf6070c15283cf07ba103c3e482e3164a46023e4c607019e0aac0e1897b054a0ab424f83dc8c0f0e1c521860706f6277c1c38a430e4a0f3c1ee840f0f92070c6679181019e2c946ba47c9879e1802303c6230c0e187c51f46038d960d8404289968a1f2fa41e7860312f60f742878a2f23c2290c6678d0f093d143e1e7850f1a1e28fa287c50f13be1cc41e78603199e25ec61183dc8c07188c0e186028c0f2e2c1ee450f879e181c28780cd24623b94304861f199e4532287c37b09e616c452183dd203e0a944bd8ccf05c6127e3e48a3e879f127c50a80cf0a1e28bc2d384f30d36290c1e78a3f0e42127c50a80cf0bfa2e9c153450f8d36290c1e78a3f093e285406783dd1006277c287899720262e2e4bd8ccf0f91200e1ee83cf147e127c50a80cf0d36290c80f897b0c22))) (q (ReplayFast.packedGroup 6 0x1e443de8101008a43ca463c263109224ac48288c700822cd419187a31c7e31345dd82b5126624bc601873f0bb22f4a601c5d717a7406c4a047bf9602153c13d87211ee61b6c02d803f0fd22cd41918263059600641408d4116c6023c261810110921e4c3df8044877b0ef46bc481188da11ac37f43ff80ae014c2c143bf877e14cc6f8845f091e0f6c40883fe976707247be4ba795d62612586c6c7161a39dc5e9807714a6300c3668a55174e19f412c8bb31e061aec16f837b0b8a0eca5d9c0771766294a586c6cd00ee294c5868a3900ee2c6c52a4bd380ee2c343668a5317a6305683986e297a701dc4c28a5318061b3452a86d517a601dc4d08a5313d241045b94c038c32300a5d3c0770af2300c5d38e04980701dc57b808a97ef46742f14ba780ee15e43638a530dde29245868ba7176641cc73b825b0cfa1aec2558bef966627f25d9cb0d0dc52e9e03b8579161a1b4c0538a5320821b8a2bcc077161a15e43638a53174e28e45a189e8974f01dc36a89a10af21b1c2b68fc114a62dcc4f445798daa01dc5d989bb00ee1b1c52986d30d9a29544d08261161a151c5558ba71cee2f4c12d867d0d76261435985790b82068428485e313a6009c19192051c752e9e36386cd174d2ece03b8b0d17662bdc4c28a530d9a2aac5d38bd380ee2c3473b825b0cfa1aec2558bcf970227f25d9c6cd0d8e187417a8b0d00ee0d1c12e8ba71cee05d40d0867d0766429c2f14ba780ee29545298b1b14712df60d08b570bc502fe0558013017e0a92586c6d500ee1b1c52991151342422c1668da495cb2bdc4c282cb14a52ac64dd82bf13092aae30c808a951b188c0454a8396023d1a53cc26f0ed5226e3d38196912f070c0f7486b8e8a1d743c9873f0776008a419c23502720162262c51b05b90fae4ec83eb09892076387881d0e21209e727895f13623af450a482191be2afa40eca79222110f625283e308790b765f183d30b6a0b746f848039cda280a2e9c36106463242245c0c516491206312851501d212ac74e86c7112e00e4201843d21e243da1f5c59513b50bf61c0830e81d318cc255848b01d2015c2408e7881d30fac074816b11ad03a624586c90a2a18cc37683eb05d212ac36281ed0d8e43c473183cb014e3d448d380e905fa1742245c6c907d6145431986ed09561b1473280e90ba61744363848b1006406434b85a30b06014c7348e78900718cc25585150dda0fac73280e90ba6122c36385d10d920ba436281ed014e469c17ec5870afa4064521868505f9122e02b84831cf10bf66c482fd231d0fae25586330a2a00e47a8843d0796122c36386c907d50f061e085328f930e1c80a47a59f0237c2301c831009223ca28fc3ed1969144e191886884171a5c2d6820a8a1f485c285c6970cbd13e61998e111c9913463b28e251ca10bbe2c4858f23b50ade86386de83e725ac22e899d03e626644c3860d13160adc37241f38a1613e422e899d129a262c4c384d1132202cc17789890a1e26840f987292389143e287819b1329143e4c582b71685134622e899d20661342285c4f908ba26744a6898b130e142c4c8850f0e66265457287291341143e22e8eb51339142e3ed879f183a161c2ca8adf134113e622e899d132601dc268c4d11341134e025838506c113464c587291d6907f62aa875c83db1b1c740837f2432066c3628a410d962f2c4ef80771446265c0f68f9f1ba2134450a854f1806257c40e8f3112f6435c1b086c5148241fc4cb89df13620abc5e588f1123a24fc03b8a2314760bf40fe905d1eca479a268c0771446486c25b912d142907b63658e81070e066c1b08e810a32142c363845d136207b44af82b31f6a0d7454687d5132e2cd41bf89df0636021a24fc31b0c750946503887712c1024e2a7809283fb06d490f41ed8b661b1c5c6419b8b52375203dc8ad0eb501ce2a584b7240e192c7d64011833628fc008825112bd00460088a0503361f22008c01113e6066c51f863300e6199c0f6807b09561a7c358407b833628fc03d89df03da290c39280730982029c511917f093d07b6068801113e6066c51f863300f6277c039866703fa1cc451784ab0a2a3e7c35d86ed03da3c6a0fec19b147e01cc26080a71446153c03d89df1e6a066c5d941238a9e048a0cdc4d1145e01ec4ef81fd14861cbc5b9899709a6257c0cd91851361134e03d8c9713bd134600889f300f6277c39784d10a2e2df2268c1fd148600444f984ab0b5201ec4ef872f0ba205ac5be41fd80f6277c39781fd140a2da44af801113e601cc36f86e3182e18247fb82ad058e26c44cb84bb145e3c1c79c8a14897700dc80484ab0a2e1e9421e83cb013e02fc07841fd80f6277c39781fd0dc503561328196810b169c7cb4011881e01cc0088a3f166201ec84289de80230214511801104a21b2c06a84b10a2503564d8899700f6277c196895f00e6417406a851283cf3b2c37e40118022079a245c4a908fe401a008c0851446004450a807b13be13e428384ff140a257c517873122fe11720f3c011142a103c0f3881d1a6e0ba4063803d05e7051c07941e78d96265c0428a230022285403d89df12be1b2450280950a9e3ae441a88ad18be3e545178f9f148500460088a23010b01cc10a4011802226c426983f700e6417425b808512f63e740f3886c810b021451784b70022) (q (ReplayFast.packedGroup 6 0x3d5c61ac25d13951dd638c877514152aee00c82d48eeb1b4c0224075808a2cd41318323050a2c0437e81251ee6313438c87bd0fd2130c03a8c3504360c2c29681010f221dd455d4c3580ea130c092846f00361d143bb8abb81360b343b34045966a098c191828516021bf4092801b189a1c6402284c300ea30d455d809a986b2c0419186fd1ee611bc3de87e904c61dc43bb878d0e8a086c1858c298a5a0402022cb350646313438c804515770b3451f404584c621245808f73002218f459a8323050a1bf4092846f003631340be87190f7a1fa41398a3f123a290c6e282cb21a6086c192921123e20c2c51d80710bb2175c3a087430f261ddc3e0804511db3aec04d48db8b663782022c36d008a41f2465cb0106461bf42aa8f7308de1ef43f48263186a3034424469d8d3a0e321f3c7bd16020c8c7b986fd0aaa0f9c74248a59c06212227ccb011ee618f446543e788de1ef43f4832304c62bc461a884882fb0f9c58088a51ee60c8c37e80770e3205f48f584f911971b4c00844f9826a1a641c6417d91b6232c5808323114a1bf47b9846f026a1ef43f48b3504c60b1c5dd884915760a0465b84f902fa1d746e288950bb6191c183830b06ba01c439f891f0d3640d246dc8cb16020c8c45286fd1ee611bc33380770f7a1fa413188db1222276c42488ed15e2278c32f81f91852462c1834c298b5204d2578c5dd0cd630a2476c6990d36278c44a89e091972c0419188a50dfa151c09a80770dde232c69589db096e27642d284f515e2050c2e648cb96020c8c45286fd1ee611bc09a85b300ee1c643de87e9166a098c46591eb058e2eec55d8281196e088c2618de10eba245461a48cb914a04d4260912d026a16cc03b87191a5a2c0419186fd1ee611bc3de87e9166a098c1638bbb157632dc1118de10eba12dc48b8c34914b04d403b871916020c8c45286670dfe151c4658cc11a1e328c25b8d3511da331269ad22d09ea1a8c8324bff97fe248a687c1350b52343a696ca29096e286a68ac3ad209637fa687cb010646229433386ff0a8e04d467187169983232c5808323114a199c37f8547026a01dc38387190dde31f48f585a50e5e34ac6608ce382da3b9a660c1350e0e232c9168c7c984728142a78a22919704d42d4813504c6229458083230cce1bfc38b85470d321a6c35185a90b9e059c5ab90da914b04d403b871904c62294465869b19822914611889500ee28a4258912d14153306465869b114a04d403b871904c61cbc671814f06fe2784660889515e23312671ce810269331665184b713b1308e6118a2899832784596889494d3248c47c8a68994728a439789da97ff1cbc4884a979ebe071a476c72f1435232e1c68134914b1c64191826307ce14e434c87e9114914e6525872f13c50f9e8cf81358fd20c8c13183e70a7204d45198699114b197c0fc8bff060d04d659a832304c61c641f38a35026a25e41658aa7032634b44528a2f11da246c03b8c410f7a2c0446586ff0cd230a442484b10da6280a465c6ef152d14e61f3813512f22cd438c8a3505962a9c0c98d2d145e23b448d8077114a310437787bd108a1fa4580832304c6199c3388b570dfe232c08a85531a6a1d746898c35061243cc44a884906ba46ac3278eaf0b0e14e209ac719114a1bbc866837f0dde1c6445290cd07ce28bc59a8a35026a01dc580832304c609cc651828107ca199c37f8a978da63d5a1f2c25d07ca280c6ef8a9699470ad479e90ea826b0c8c37782730606064462682cb056a0b3490890eb12ba09740d0837d225604d48e84ca18c5e3c621f3c71900ee2294620872d0dde433413183e71942292a611ca1b18462912650c37f0e362c1c52285b11846286a1f3c719114a1bbc80590cc87cb18bc12e85e30d760f9c1f284ac992f18bc12e82df03ed3106514872d1441229603b8b0106461bbc37e8f570da62292614c7e91a6a191c6144c358a5a350c0bd90f29853344c1854c23896e2252606c223202e38fa38cc6c9001f003c57b8c0d0d8e1fa458083230dde07b47ab86ff0cce004434c871906ba36146a04c0da46a003e3648b01001e37446db87ab8ab21c8c60d400f9ba21eac60680a7166a308c30f86c70646098c4f586ed12be145428989431bf600ec4d88191001e25ea611c32304c60ab417c8281012a36c23d5c7ab1b6530366068c1d8d8e288a606cdd10f562c041918ebb0e460c8c13186c7145e277c59a8ad304e630744d882e31dda171c4bd803d1bf6257c28c8c0d1c913076434895f05f23a7472f803d12f6391c1588ca08f572c047ca87e906c62d8c08e8a9908de098c39283250f7a2cd43d58abb0ec22224336863d0d8e0042601cb011f2a1fa41b18b63023a2a64237872504c63a7c42485b30a5a15923d5cdd107162cd4580832304c63ab460187ab1cbe36da601c2c31b692f4e4a481ed12791ef6021803f00b601740208f550f7a1b4c49b49058e5a2b1a3decb010f7a306c3df89450e422e9439689491266467c49e47bd8f7a231e4a287bf80ba016c021803f00821b1c7aa47bd8a9e09ec49d8559127a2cd419182630e4215ec49487bd095e130c49c82811da20ad449747bd8f7e24ac13183230a9e09ec3908b011ee6199c36d893b166a2b4c3de808f050a064449f92371abe178a3dec26310922c0413d87211ee6016c01f87e9118e) (ReplayFast.packedGroup 6 0x14342808a0b143612bc7a2874511ba1e4c1de87770a9e0402076c323160221143de8719008a0074296800309861bbc0be9073032a2cd413180bb055a0a0404487e905c226dc638811906d635041f789f903f201c451f817515a610c43b384c101da28a48f586ff0fa63712076c7e101d91f4e2588f448863064c0ca8923160210c437f821b1b5910c649186690c8e36b46a7884881db073c01e80ed147e064458081510b9a151c37f86670bc60f4c3bb86690da610c4525477783260654491801d15a61f4c6d643ef947e05d449184ab1e1e145c3168b830da6161c2a386ff0cce1aec12d8e770b4e28a405e8533173a118c6e240bb8e3205f4022852d00061bbc2619073039e05d43de87e9166a2b4c1918263017626dc63882b10502022408c8071120602b412387db0f3e0fbc0a88f0e87df073c48180ad124600744fc803d01ea14342808a0b143612bc1f78f4511b902ee296871909861bbc0be9073039e09cc18180bb007a05d41bd89cb075e030c12d8e2701d502ee0ba86ef0a2e2e0c1bd89cb075e096c05d45558b4e3c3a261c7190006248c2968045003a1ef43f48b0106463dcc37e822308de15542618d4102f62ae40e78dc50c8e157e022801d16023dcc19186fd08de088c3de875902fa1c64377826304e60f9c42490f51a92236a261c045003a2c047b983230dfa11bc11187bd0a5a000c2aa87450fca1ddc38c80d107162cd4131836b0032303416a82811092130c89c45558e321fa459a83230dde098c1398303022a157c08e8cb7146a0c24156817506ba464a001c52d071601140c887190fd22cd4580832304c609cc39086fd0006157c2aa811d196e228c184921106ba097456389cb14422a34699889713e21b7a001cb010e423dcc19186fd08de0114111801d0f7a1fa413187450eba1e4c3d188cb1d3e073c00181fd83fa001655c800514ed2ae60228b011ee6088c19186fd08de1ef400e8eaa8007000c0cb48cb808a007458087211ee60c8c37e846f04461ef43a287930a5a1fa413182730b6605d44518c0d09f2212490891d106ba2d8c03f8c288a5b14b438c86ef20ce232c58083230dfa2ae45a086d30e321bbc8338c7a968315642bd895c95731c64377852d20ce44dc465cb010e321bbc29690671ee60c8c37e846f008a199c00e819102fa1ef41318c59146a149c3f087ab1986282c4658981181a09744248ab9136e0b7c0fb803b1b9a28fa55cc045003a2c047b983230dfa11bc11187bd0e8a1e4c3f48c7100fe040244bc2df112d232e13981cf21e914b638c852d12ca232c38c8323147e2cd41318e6a91971c642968965130223b44db82b3119523b616f87e291970c8c13187190a5a2cd44b28281012a36b2296c5b3166a2c0419187210dfa228c29688a5996e13e2296c273055a44043f1921089f3098c3de8045003a2c0419186fd1ee611bc606884904461d843e085b30fd22cd414084c31bc207f42968003122a13e410248a3808a2c043908f7304460c8c37e846f003a1ef43f48b3504c63a4c1658b63050232dc6e288a3098623b20fec04516023dcc11183230dfa11bc00e87bd119607f23f0caab147d01160be8719166a0c8c3778c4d055a011482090730fc222944b282b3059226dc3f18980914b05f438c826306462cd46268285011201143f086ef20e641041568175114a260448182b1018626da452c6ef02fa1c640229073208205d455c826306462cd4626828501121f8400d87bd0fd247441ae8d4116c6046403881848437006c2b084c3114a1d720c2c1f902ea47444918b0115a6054c0a78f0f168227e428685011416286c25788491e8a061410d873f0bae12e45228a4b15771a5c8e3421b8f221d74080821b0a9e1bfa55cc17d0e320c8c59a8c4d008a1f8451f490381d603bc28b803c91db14b46f047e384ba0dec48147e18dde41cc820827305960b3439092110eeb422c4b4807586f630d2022cb3504c60c8c142801b189a1ef43f48b011ee61bf4237812500ea1dd43a28dc50f261ddc02282cd1092191c185807111da0402022c7bd16020c8c37e8f7308de2cd41318285003604943ba8dc500ea05f438c87e914a601144db884906d61f8a022c2630e320c8c59a8285008a2ae43f08965012a1d9a55cc17d0e32294c3de8b0106461bf47b9846f166a098c142801b024a1dd46e28075189a0ab41b182c319fa26046398a448fc30344146817d0e32294c58083230dfa3dcc2378b3504c60a1400d81250f7a1dd453e87e11b8a01d462682d511472c047b987190fd2098c42480190fc7191c6a04775966a098c191828516021bf40928f73189a05f438c87e904360c9418580710eea153c4a181010f221f8c4518a5306d60d8c55d48a3966a098c191828516021bf409287e91ee6086c1858071064a1dd42a781010f1e250c2ac84c106ba19ac10b8075189a05f43de86ef04e60b2c5dd82b524222b1c55c895d12c6228c6bb4ab989820d743778303194630d44f48d2b21be244455c91f119e6276439e90c299471564260835d0dde28e4519891b23e233cc8818fe70e7a442a563c2730596484415a8cc08eeb2cd41318323050a1fa45808f7304360c2c038832506ba011437e8125189a1bbc139877505962eec15a82cd2422026c3b8878d0202149c5638ca3198326bc4d291a92201328e369895713ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac07280b712920494001893481cb24cc39780e4816f24f436680b7128d06961bf91a8830b1c84072417d89524032092c4ab0b52200412e816d16b63c4c2e741018e06200207cc2f50771039636689468177070c7ae400380062cca05bc003163501ae00186e280cf070c5684003800624cc16380e48007000c6bd8946800703e449682b5125e0b3449480bb127a0ab439681011292000c2c7817d127224dc769855912620c8c0924003817624f407c892d056a24bc39681011292019c03585bd017624f439682b5125e0b34494838b055a0194495805d00b6010c01f804110ca218c430839900062b3c49887130e1e3bc4769837111ea24e43fc87810dbe17ac05b417d8b0e163c6fa41258e5a019c0358e070df90406032892b04ba019c0358707170a44ac13d85870632152c70486fc817701944958101125e0ad416082bb125a24a4499817504ba46a405d835d0632365c1a784a9128e0dfc4a48721024a054c2e741258a8e120c9074101820224a416680e4823b18bc5a8410181f224b4163893300ca01d449540658f7e251403282cb01cb03e449640658f7e251402d804100ba00fc021806515d623d2034d19d0349019607c892d00ca25146bd894705962c6c49e86e30e421cbc4a484dd1265019603286c5128d019607c892d00ca24f4072804100ba010c02d803f11ee04040348933023a0492032c04100ba010c02d803f01ca23dc080817d00d20194499417d80d224cc08e82c91252049481f893c824b374c2ac8c052235047630f811d055a0ac416486ed125e24a428c8e7f127a1c8c4a4411d80ca24f43918f311291019630f806500ce27ac3648929126e025406e878515a61ef475c8931070a24ea034c32d058601a4398872517a501a676680688203017402d8043007e1b1c6d440e581ca03e636a893e81cb03e4072805d00b6010c01f80411eaa1a5c33885e30da6312453290290d6103e60e7889d01f206ac11b850a81f3073c44e8aba81db1a5c339865f0cba1acc35881d108e2097c56e80590e0a04c4547921681cb187c4a280ed0da224b41658b8101c903b64a3861f128a182436f87210e5a252434e893c81cb188449a40bb85da42f2022c4fd194d001659a817d017600145728a43008a35ac2434045966a0c8c131817d0176001438c8a53130a290c02281931ab2249c00e87bd16022b4c07280ed0eba350c42480f90dfe153c24340f995e23712076c5271022154c3698a0f1d9e131a072c0e5166a0c8c131817d0176001438c8a4304e61bbc87a804503222c045168aab01da03e437f8561090d03e622d8b0d0cce19a42f18a4f0da645ec50783e90b463c3c85f40ed82fa02ec59a871914a600144c28a430646098c5728281008a356449387bd160203b437f8487003a1d8444487590326352404788491d062372076c045003a2cd40be87190176294c00289851ab21ef43a287930ec21f0413986ef21ea16cc191826315ca0a040c989270fd23784047821b02020812072c71904e61bbc0be80bb14a6001487a85b3166a0c8c1318ae5050201144c281931ab2249c00e87bd160241044f48f730dfa11bc09287451b8a21541f3855f0aca176c2ce400582fa1c6405d8a5304e6073c072800501da410488a84f8800b03940e7817d0e3202ec5298045003a1ef43f48b0106461bbc1318a3920e624147b986fd044611bc3a28793000903b60be80bb0e32294c13980ed02fa02ec59a832304c60a0452180f912d2025424340f982fa02ec191804503222cd4131828101f227f404480e5039e00743de87e915a605d417a91a906ba35040a7817b043203bc0cb850d0a021e9c5078c7d1e8a1d8207cc25d0c6e34cc4b480951bc903960be80bb0e321fa459a83230dde098c072904120e6097407c8281177e04644b48433061103e60be80bb0e32039482086ef20e6294c13980ed859a1dd2072c17d01761c6452987e9166a2c04191826304e61bf470a811d196e28e418482cd222a422c1ae8c3512d102ee0be8719160202ec82080e5039e03e47a380ec81cb039458083230e3205f405d90410dfa2cd41398fed19da3a7c45188a481f3039458083230e3205f405d90410dfa1fa459a82630606073c076811d196e0c2416389d70da6438a076cb010e3205f405d90411ee60c8c37e846f008a088c00e87bd0fd2098c3a2879301da0d8c48881fc81db01143f48d4102f62ae2072cb010e3205f405d90411ee60c8c37e846f008a088c00e87bd0fd2098c49189e506c635045b1817b023a1d843a287591112215407288491a922ae40e78c0281cb088c323866c8177011400e819102fa1c643de87e916022b4c19186ef04c609cc181852d0006130c83981750176260412e82f523a242f41ae904b1a822d8c0bd821901da28fc0cb862f0f421e9c699815301f21d8440880e500fe03f451481851416158426641858ad238ba072c17523a2097417a862f02a61e340fb90bd0dde0614080813901ca149c61685cc81f3248c08a80f901f62d5c39b8a290bc60edc1f4856916290fbe2868501229503b602287e90e3205d44c091d106ba35045b1801d0f7a0c8c1318a3f00e20464044818481771bbc0be8719098641cc00189230a5a011400e87bd108a1fa459a8b0115a60c8c131819501760ab41708281136e31c41b5811900e235041f789f901da) (ReplayFast.packedGroup 6 0xb620284fd087500ae1028923123a00ac00689270d9a2c64492402b840a248c16581a2801b003448b80292066247a006c915040a248c02f890d01f2135400688470fba00a448f802d00560a741ae8b0680bf017c05b9219123502de10289230052247c5a18e7f1221017e10289230052247c02f8911059e0b1c48487c91215017e1be8029123e08144918f3712120b4c6328906805f16c438b4029923a1b1c49180e5122e00b401780b7124e088c483825f0716402c49085d504f60ac4486802912120bd412e805f0fb221c42fc85f50d0a182478c847d123a19e41bf8dfe80bf24340728917005a00ac14d826903fa243a014c05f005a00a4015860d205a21d43dc87dd03c2077c10e82550f861fd414e829b04d20dca158c2e106fa34ba13dc0e5122e214c07c890c84bf088c4838923016e249c07289171222097c15d82c7121a242c1c391e284bf2444491825f1686246a12fc9111246039448b80b7124e00b4015802f0b4a40bc0cd890d121e0d7c7a187d910e209ea111c923016e249c111825f12222d0c48d80e5122e248c05b89271642248c05b892706ba0ac41c3890c8563248c12f891101a20a34158891b0e663ad2158c02b124602dc4938223005a0a743ec887101ca245c01785a504f71c5c24c8685124217542fc425f81ca245c05b892704be16c405b871b124d097e05b837f124d088e16082cd05a20b4c486890b12222d3c48441fd8b6239d205bc0b7121a07f448382c115da246c12f82c1123a00b4015802f04f6182c48982b112422ca443a87dd04450ac638386710d9a1b54400890b1e0a15ea13dc91d0d9a2a9449241fd816e24340fe891b15da03e615a80f884bf2bac48442239ec2068a0fec0b7121a00b4015802f03fa088c304860d1212247411b825f053a1f643eb887111762ca449086710d9a1ac484a892484bf0d741b291a9122108de48682b50345088e016802b04461f647e7890f046e0ab415a82bb057e242c488890906762b9a11bc02b005a2a947b089250da2242a111c02d005200bc3a68871165217dc490891d0d0a19c435b86b1049e18bc48482bf03c107f605b849b095212ac489860b03fa2434016802b0fb23f3c48782230e4224943688fe5056a4752111c6e70dc2244415a82bf02ea3ffc4858b65121107f63058029005e207c21340b783fa244c30580b71876246a05bc0e5122e02dc10dc5010109082e172888683fb02dc07289170a0a07f42b9890883fb02dc072891715d60ab41678d2f06f6244205bc907016e24240d5c2d315d502de48380b7121615ec39087270e52249448d89110202412448940f9816e242a072c91d0d8e03e448c84b71c42248c48e80e50ce224842ea86d50416242a0d1c6d5121503966be892503562474306890903fa249c07c891901ca068c3698914841703e448c8d7d124a07f449384b7005a00bc41f8843109200144388261121e17e448686851831068e26a800d0a9e20fc5698b0117c60f4c2f181a312162e945d880051222241c487825d06f2377a0fec0f9123212dc015802f0b2a139441f8ad316020814491891d0daa1b4c485891503fa1c842a786e31d7209f437e41ab8356248c102c6c7123907d600187230a96323c37e85330a6a0894231811b1b8906ae36f891d035607d40fec6cd124907d636d872117fe467c49341ab92361b34396892481f301dc49382b9124606ac48d87270dbe0ae449181ab123601dc4938727123a182c306891312121b4c36a890b0dc615ec5ba82ad056a241c488890d006e097407c837b192e06240b480c3183e325409c80be835706ac0f4cd7d124906ae15c892300ee249c26a802d005e1c845778913030a245436f800d0dc618344218909123a21c459489210ce22004099c6d502650616369891c82672444163890a81cb2474072862b1245039605b890b0c121b94165891d0c5e242205bc6d5123902ae4458994813b083c106810d020e113c02c406b9b7a02d4301406580ca209c5b6406586c2017445d88b90fae1c64470403f80ca00fc17b86270d2e36bc624825d085a1ae2032c03f0d961b1c313869704ba171c3bd405d94de0794387404398360c8c45687cb128500fe3138c490d8a3cc436488d30d9611743638af70c4e0fb401f81f5008639540d6805d0e3e01945978b5480cb0194035895313b2275c4ed8d2b0ea501ae1968f710faa2cd404340659356253c4d489ad012a16545c5405d86c23624629805d13ce26e44b38a0d093e287202ec0030e321f548568f8723aa269446a8f4f129d010e01f840711a61b243628f310c4e1a5c72a81c101962c9402183850b5a082c87d8389150e31742c240438d8a032c59291550d2e469436581f50d92117457b8f57146e010c02e801716162edc7e9405d8ef6093c85880ab00aa04cc25681550d620d743339055115a22cc41a8751177a2cb491340438d921b2c22e86c502a6053485880891d7e314c2e9403f87da234c798862705f61a5c30081ad0382397c01f92310a0e0ea406284ed029a051c85880f3013a07a458591fb1f3100fe36286c90d8e2bdc01f89df0d92117402187d5107e3dc402dc1e518e9010e364845d16021c647ca83610e3e2332020c81d070a31ba01fd0bb17d9000e463805d00b6010c01f80411eaa01ac0c2806b01ca02dc4a4800309ba2502001c0651256)) (q (ReplayFast.packedGroup 6 0xfc00542af966e1fe20e5c2ef0f39011602280a6831306240e441ab8d9206ac0c781cb0e0e1ebc67341cb95ee01dc2c3818f03561c5c21741ab8d92161c0d58e8f19ce063c0e5838506c21b2c134c03f0095085604780970ee906ae2c3871f085e236467385fb0e3e10bc2c388d919ce2bdc144818f0dde0c0c1b1821503ca06ac134868517ae35fc45c42158b0e2364673818f0d96012c8f8821483570a242c3871f085e236457b8ce70356079436580ab055e0854181818f1caa07440d68d8d1f0e142c3ea86671f751c5e6ea8716903b0dc43de471786c2117413187168e3f1c7c31e818f0d921ebe3638e368e3f161c673871f1baa0d8238fc58719ce3154365818f06063ed438bc63d0d921b1c56f80bd119a004482e8fac8c5710c43d7442f946628642c7858915ee01dc60e41ab8b0e06ac6ea871f19cd06ae2c381ab19ce187c21741ab80ee18ac686418f8dde161c0c781ab0512455439888d91baa28cc1b0831d103a2f342ea8a3300ee28842c386c90d961b1c38b88cd223a0044342852e903b1bbc56f91548357063c0d58af70e4636da0d5c5871d1d063e37785870f4e295c86690730e5a01dc51081ab103a2b7c0c745ed84ba188c3bd418f8b0e2e148758077031e0ad44ca86d51a19063e0c786e487cb0dfc6ef418fa35618340c7829b86fe09746ef41ab896e1cb4377829b21d60df473a8eaf0bda46b48d581ab132a447435682cd06462bac3e3828104fe063c0c8825d05be28bc68a83e483572d3c0d5818e85370b0414d826904c246b44ca8a7118c60cec0a091ab16ca2bac0c7429b85360dfc2f6ceaf221e3e9c8d5429b81660b0478e884918b60d743ea8eaf05361b942f691aa918f059466948a58282052407948a38186298a179c15105e5222636a8a22910f28a44ed8729243228b225dc637097521ae310869b203121561718b4b029240723c0c83507321e02429c89d1a9906560ca82b0908f0edc3de47ad870605440a68c3e83770e243d681ba905f0fdc473481d92b616244ae414382860a923bfc1b10efd0736205801503992046028880e8ff30dc46b147f5944630944d842a1854242c23f2c0ad048d1f8688989a08fb3292c4cd82b513691f4e00886f88f930a7438947bf83fa1daa3dec66b0cd20ac23d3ca351436416c2c4807714511e4e6758981234226da060c0c109d91e0643382dc82fb1c8c432817c8eff0ee41c4442d885a1e4a3bbc991096e264a10fc2af02421f5c10f4775876e0ac23b7c37105611da661182228007000c5344767800637123b2c00319f50036006800310d5048e006800302451d8600680031d4d1346006800309a101ee006800300f51d7e00680031e5d1d76001800d1ff90906001800d0481011e0068003008d16be00680030b5d1026001800d08111d6e006800324551d66001800d19e91d1e001800d11b91d1600680031f41024e006800301251d0e00680030efd1d060068003188d1cfe006800323911cee001800d236908f6001800d04791cde00680031e751c660018e848e07000c82846e78006420a2cec00d00061672370c00d1a111b6e00680031e9d1b16001800d1801087e0068003043d1096006800308491a76006903c8acf000c2b34603800600343b745f5801a000c80145d3800600344174369800600341b44573801a000c6894121800600340904565801a000c712433780060cda2afc00d00062e7a2aac00d000634122a9c00d00063872296c0031a3d141e0068d9289f300346a444f78006356a274c003001a372a261c003001a2c7a252c00d000633ca24fc00d0006353a238c003001a345a227c00d1a7d10ee00680031b3510ce0068cba886300343a14009801a0022216c00d0e81109e006873a881b000c0068d2687cf00340018d288773003439f43b7801a1cda1d4c00d0006299a1c4c00d00061da21b8c003001a1d921a7c00d00061d1a177c00d00061d7a031c00d0006018a161c0030ec1014600180508577000c3ae42b9800629f2158c0030eb10a760068d0a852b000c6984291800600343ad428993ba0bbc4ec427b9cbe3a74074425f87ee0ce211bc60f09ed088e001800d132e26c45e588f113be25ec6e48a40843b34f44bd42058a2e42720fed105139d039631b8434805703942aa802a83bf05a406280ee805700ac072850509de0314072402b81ca07f4368802b014a10140ef41fd8b622f820f4c0c501e5077e36d90730daa44ca072c6d10056039437141a385da05a40ef40e5834603920efc33b09d1063e0c7898283471b5407c9092831f1cb44bc41858d82163c5a3829509bd0396072802b0da21b6c60a417d801a474c62291bc81cb0bb40be84a5030a039482984750906145c0ba90450ba2015c0d186b1086a0544077818f0d2e103400a8210831f0a24802869f080617f40c7809e834700ac607418585da05d419d8377075d05f66cb82ed09560392099c51702ea46ea015c02b057e3aca07cc5a91e1d039628b81751fd6054c1d740b791e60a44012402b814a1b544bd402982ea3cb2006c185123a003410289230052241c2bd81a2801b0814491800d124e1c840f44029805624240068927040a248c014891f016e1c843938729124a246c488825d21ba2b7433f817c816f00ac484820512461b8c48e81330052247c1028923046e017e0e1837b2001) (q (ReplayFast.packedGroup 6 0x1f2c75c8c1d070a2e241b041378d8e25ec22e895f0592025402289f300621304377800b03da2bdc45681ab026e26c40e38c1d184645143a9883b142a09ee3c580db039702b459241c78d8e25ec22e895f0592025426080a7070a0d8430f8f790cce143c00841ab8982002c0f6845d115a3d1c3f586c711e22bdc4ef919b1f2a2a6460e856100220e1431e836121c6098c1928766826f117404a86c709820b8c09b8c23070a0d84007878501b602b442d413788ba306c37e836106322152074c69703950116363800b0a2a07b457b84c1026e0d8413d86330dda11740078323107e06ac07482e711d601140438c1d07d636840a38958810f10bc05340458982002c0d58045010e30720d5cfb70b4e071a0a3c263084a0b1400f8e6111c904de00584c10dde06ac1c2851509561b2c0e381470b9217441ff8141026e051475141478d960e142be814719ba469c46b41c78c6612ac240883c835713041c28c1d0016021c2d38fb6810f002c0f681ab08ba09ec3658af713be153c2608f95065a22b43e580868357145431986ed190e0b8c07440fd85c60dd442a82a505460cf40a48c11062d002e365800a81331cc43db400b8d8e002a017c8051c85002e22e81ab01fa0264005802f038e2b14629402f805e41720e3c00b00ee30742588db70ab21db44568ac506c20c8c37f8011005f1a6401741ab8d8e28540d581c70d8e026407e800b00ee30742588db708ba0bec51d8ee3107e2f2c4ef8135112a0d847b18a3c85f727cc74e89de83571b1c50a845d1b6e1cc40d5800b00ee3074258855918be1c7c64e88ad114e22c441a8399100a219c01085330a6a3ec469d90a9091e0bec25090af10561e3403243c790220f6a0e3c45d001601dc60e8db11b6e348c418804901321b1c3fa8a148133026407ecf310015026604c86eb038d026600580991df636dc2ac80fd07060d8436586c708ba43941318439115a0f1a21cc7cb0e6903f6134800a8133071c28d80fd0356002c6db8559098202643639187107e2c041e34099801602645f88360878f1bfc24c801085f728546f88b1319fe3ec2134cfcb0e35071e005809906c21b1c07e828d00ee307422e81c70c661bb415688771141071e0058361026a20fc36381ab0982461a07ecb1d001502663d68ae080e7156445d88b9117e20d44338b0900e500fe25888ad114e22c441a880510ce132429a8bfb1c5201c404c400b807e36dc57b872309821564363845d00160d841c28c1d0b1603f44ef858b09621c8c2ac84c11f2a0cb44538bdb159e20148e985330a6a124c1d4878f00ca3cca087c58b159e1c4c8e98f75008d03f62608361070a3074258828d0716215418c8ebb17b6229c56788050e26474c2998493008d002e22e803f1b6e2bdc39185590982003c3d588b9114e043c402845d04c61b1c3658af700961dac469800b20ba307431e858b0a6614d42af91d3078e03f47ba85d9071223c41dc410f8d8e1b2c26084b10096002c60e403f8d8e00fa032c071023203fa01fc065021e307401f8db715ee162c25887230ab2071c45c8b01108a3dec3e986fd0a6614d4231863d0236089417d41c79b6e2bdc2c584b10e4615643878685038e20c441a8805115a14cc7bd8f3f0fa5071e6db855915ee1c8c2c5870f20da18f48e984b113e628ec7a28f75098e0ea41ea88251096112c2999207100e19b445882250df900fe6db8af7021e30742c584b100ca1c8c2ac85e50d9609a445688a7159e2014299843f007e00444d888ab110a474c2af84930c960e243b68b5f0eb100fe30f803f0d2e39540e38aa11bb109a630f87231ef61f4c333803f0d2e3954358848d038e0634330410f8d9636dc57b8723087209a408744398982134a134c4c11b6e2bdc391838506c209a405342fb91e21d9a15ec399104d061604a812280e716e40ae812280cb1b1c6db806500e613040538c1d09622bdc3918559030a26c44bd895f057a1b2c0258bcb132e0d8404a8baf192220c418c8acf100a3a5a0c2caf70982029c3778e9d0d961da2039d1a503561b1c17d862500ca36dc57b8723098215643658e9d00960d841c28c1d017a10e462480110fa6331c45688a7106a0e64567915f22b61c3c0c2807288730fb420184390022395434b81c7031a11da21cc7231862331a17dc6c700ca36dc57b86ef0ab21b2c11140659b6e2bdc39186ef09821564363845d04e613141c28c1d0962140c21c80650f02146c17d8037007e1f4c4538acf100a229486c8e971cb23afc463835a887310e4032c5031b6e2bdc26084c5070a30742c5845d04e61b1c31c87230dde156412e8e9d1faa1a1438788bb0732019221cc503098a117413986c70c721e0428d82fb006e130421c8c691fde1fec82745039b6e117436385590a061e0c45c8b0118be3ba44ef47839b6e13042628385183a1b1c57b87230b16140c7749140898b11746db8af70e4613041b0800f117213143c1858b183a469405347838a062bdc77488b6898b36dc22e8af70f5622b441a84c1001e22e4431883f04e618e43918559035622ac595915f098a26aa3c0c27315ee36dc2ac81ab1fb2317c6fc8e39114e3adc4ac471f89823ccc60e471785321e0c06d448193ee1202332c8bb0f0222fa2fdc10d0621142e8e983a88017029c8f8800a8397485c6248fb90cc905860e58160885f) (ReplayFast.packedGroup 6 0x307451482e9181e3f7a245c0050fe5120660e8a2908c612043908a2d09161374512448b983a28a423184810e4228b405e837f02da2d9c575897689031014231447784ba0bac1d644638da228aa202cc1d145209f637180bd911230745148993058e0b2c15a82cd12ee256c05e827d135a276c202845d8a2205a44514405935a276c202805f1449101660e8a2913de310457741bb849206ea1b9c35d235102f660e8a29059a256c15a89ad059625dc16389db017a086c60e8a2918821b7c08f8a250c160f7c4f740bd983a28a415a89ad059625dc16389db142209f45108c41017a289477889c5000a22e436f860917322d245c98a2c84fb307451482cd12b60ad44d682cb12ee0b1c03a89da817b02f45088a01183a28a415a89ad059625dc16389db0dde28846208f5704fa289c2ea8373115a22ec37e8ce5063228b412e912a84fb30746208a211452284416389db04fa0e641b986df0bd2136c8058ce684fb18f460e8a29056a0b1c45688bb0dfa09f413a8bdf10621dac36f85e71bfa22645164373906a1db413b8bde85f330745b98a2885df1b444c942238da6283c17782f918fa088a17cc579080a16b486242238a4e2bdc5298969060a26844dd8a1f0d9a2954225822305f21f52111c9bb12d2287c0598af714a60c144d0822306e5112e41f82f995a62cd45d882f910d10dce4dd896915ee294c059849d1de62c6c39b42ef8d9a186c3698a0f13423b3c57b8a5312d20c144dd8261012a28b42258a5523da3a946cc8ad70dc627a44e9831920e612ac177840519ae18141f083771926367408942ef934225a457b8a53060a26ec50f88fd151202cc2c9822306e60bbc3fb444b8faa2b4c75c8e04874707040ce8439074607c221cc19d0c3a3f1a219c6970d6904fe0a892028147199c5ab8f7b191e16ac051816f0a8e04fc4d6442f8d3617b21ffc5350a6601c422384430e8d0fae36a91f6866f219445688bb188a16d437c86fd086611a419b43c7960221147a0438591f2267419186ff115a229c3b687e7097a12fc6a082010ebd0d863b6840c867343246aa4325941612c444a42fb8df61bfc820807723d5001e3c48ac88003001c00083c6844b1be437e8f49044a11b43b342f98dea1b8a17bc4a921da365c0a28b6485d319e451142e389fa0b8a173c17505b60cec1ba83ae85c710143108bdd240a0334277400b8016354215ec6a5206909ee40091a90a45088e1308ce883db31fc54841d18886153429941cb85ea32920e3c2d709520dec5cb41ab89561c045c141a984ba437207ec84d108a20d44318f2681eb056c60340a78aba19a47bd4049a3a6011a005c6c90015011655a8cb480830d942d7400f98120dc2005ccaf001607b457b80410e4a1b1c4ef86c70016011400786cb0b8d003e00580a70a321b1c26081ed15ee03f4007845d0092004450a80f5109a22b437f831906460d841c28c1d0b2a390c07b8a8e801f1174005851900921b1c0208045098216cc2a785630ac21bd460e838506c2003c13187850352285447889f3147a25ec4af84d9012a00c46fd82c907aa036c3e380b10fce1dac2ee823c835312bc5c640f5906a28545d8895e814f0124363800b008a1bbc26086cb014e30740d4905d01ea265a0d4c0a7183a153c07e800b03da2bdc36380490022187c22e89eb22ea28542ca82bd109a22b472186ff01ee0c641918a8f06c1029e00581ed15ee011436380fd0092004426080a7070a187c1b0845d22ea003c191883f03562e3c00a801102da168c68885cd0a7606a20d5c32307da38b40d485871be228520d4c5450a7a03dc2a386ff114e1f9c09bcc71136103f6024800b098213fc07e80a70b3e13ac30f840703521bb207ec45d183a002c02284ff00921b1c37780fd026e187c37689eb055a1bbc00580450d8e27cc4bd895f006202548a2827b107504de17b86270dd903f636585c720ba307436584c101eb03d409b8bcb04c603f41b041378962257c3b5809510624512074c99b012a258a024c6c7026e002c0f68af700821c9402286ef098203a402489df01eb1464053803d05f205d4079815101e9012622e800b03da2bdc02281370dde03a426080a7183a28ec4f9895f12f6025401882c9228a20c441d80490f163d2c06d81cb142903a60748045001607b457b84c10d2e187c72a85ff08ba1bb41f681d10a3213fc7168a9f1b1a0e1460e854f142a165419c809512bd03a60e382e3026e011400584c10d2e187c72a91f90bfe29640748f99153d03a634b861f05c6395452c865f176e05cc33b83851cee03a437581aa838f002c0f68af7229e01020d5c59f0b9904de365800b03da2bdc0208725008a171c4ef408790420092020c6cb008a002c0438519026e071c0d5861f0dda0ba4173800b03da071c04385190356187c37682e9098201143638137007a088c22e8af70d0a1a5c020801111722c040078abf06c20e1460e42e78c022a5c2ff41ab8982002c02286c7010e04dc01e82230a3207b457b80a7183a06ac17482a281eb03d42e685d107fe04ec40c42a382d6030c07942238a3227ac0ba82f901e643640a883b30d5e3faa0e3c00b0916021a0d5c54f0dde088a09bc00b1cbe021e22e86c7008a13040058137010e3074258854f12be02542648835115a1bf42e3907e826f117436384c112be25ec04a8137106a)))) (q (q (ReplayFast.packedGroup 6 0x354c16389e685f726e48ac86f88017002c17d46958016375a19cc00b067109ee005827a870b002c1c2432580160c9233fc00b0fb119de00590d48cc3002c3c9463980161e9a319c00b0f7d07f600581fc8c4f002c8fe40038016000a1f7c00b07dd14e600585388c4b002c893461f801647a21a3c00b068d185600591e48b43002c2d04199801606622f7c00b231917b60058d6c8117002c04545e9801640aa2f3c00b22dd171e00591488b5f002c5564593801629722c0c00b20e515c600590968a6f002c87a452580164302291c00b2199148600590668a3b002c820450b80163e42282c00b1f81134e0058e188033002c00c44c380161472180c00b06010e5600589808727002c4f2438f80161482197c00b14950bfe00582fe862b002c4db422580161b62107c00b13f1081e0058a1a83db002c29140cd8016149204cc00b12c901ce0058a44809f07c417a803a807f002c01f8a3514a2282c2ac84991b060e2c839804f0b0e162c05e80730d0a449c2b8811106ba15142a08f5908a2196c7d5861522dd01ce005849920e60e2c51a8a51141600fc0278d830b1602f42c3855900e622b445388350f961f9c04c9127019a03d60058ff0819b002c52889cf063a12646c18363146a162c05e85870716267487a90971016130c07b896521aa1514571820b23e2033479c8d46813307b41038a9101ea02647d584d30621081e7b58b27041e418408583151e2617ba04cca9101ea3eac04c41ed83da31fc7d580f50a8a114404c906281eb042c28580a881332b8c2824073801628d424c8d830b1602f42c38a511416156404c8fcd10f628fa027c00b1416156424c8d83071618f47de8fcd00e61fc4387871323a626dc342835d044a018c1c783a90f82223c34a80f5009e081c197916f23c61b545b5432f8016156447c86fd180e22b445388b102ba20d4433896521523f9c8f184c7130226740c3850681eb002c3f889b70e260d748e980f511f20ac419786fd180e22b4458815d07261ed443389650b6a031c7f391e3055e0aac4c0899d0c1e06b40ca42259ae6218c58086f90dfa199c29b40738016282c2ac80f511f218f445c88bf1602219c37c86fd0b6a0cbc2348766807f002c51a8a511416156424c8d8311f241cc31e8a1b0f4e12bc07a8fbd1f9a00fc05e82a1065e01cc02a845b08a20ac40828a450e7a0e3c45d88b9106a2c041128020871f474c1b842a1895e156437e8c07115a229c0ae883507322b3c58b84c909be37743f891d30dcd01ce005855911f20e2c8b7832f20c60d743898749117622fc41a8867004242a42da841109120a8201fc4af0ab212646c1863d00e61c4c01f855f114e21841c786fc807f002c2ac84991b063ef47e680730e260d7477e868523a612bc39e83950e561dcc51f803f0ce21bf429bc49316b901f603e85368af7267c2a589948af31b8c163899681eb0cc407a407999e212dc03c8dc70f2a201c29a455d9c5a17fa09acb0100ee02f48728905138e04d44ca42578c6e095a28dc5171e3514660058077017a286c25b87a714a2316429944638022118a28ac00b147d144636a835a8707099c1c642bd857a054462a42bd87060aac15e8113031a0c5c0a68c548a1f178c36a8852857b005415e8c548927124c32f450b913e3182282c153029e151484f90b082cb002c528896713ce0b4490c90cd0dc503ce01b82e50a2e0a8a078c00b0a0a276428889d7095e145c4ee828913ca0b9463989e10daa262c078835d070e0e044f49147137a1d242f585e91a3503c617282a4817f00dc36986d50a1640040df80c301e603c40b280be8a1700dc86c4503800a20fa27fc3f7096e313a277c077017908a645d807b1131062e0c5822889a704f41ad44c58f1a0ac2231cc8f0df6265419689dc808b011401243959812142a143c01b003a0a1a04dc09b05090e3622384430ee90a8615c882c832b0d9c2dc8d73072a0dc40ca81dc81cf031c69b84f3080e0e0469782ab18d6039c08682a08653099c1dc40bb85be02ea05eca23017a355a17cc65d091a1ad20bcc179032d09f62b28a6e817b307405e827c85d31c9c67242bd829a0ca213eca29188209f205ec2e9017a0af2174ca2b05d20af617c89ad057a307444388e885f30be44c98c1d1452118c15e838c88c70af44ed8c1d14521cbc23142f9983a28a415e89db05f21cbc6ae8a2a85f30af417c89da890312ac435438d9e9a276a177c32d0b5e098485042e9857a276c60e8a29058e0bba15ec2bd05d210141c68a2a880b1a8c352867f14e62b742c0909a871b0af417486a5183a28a42028721145a16a46718f1316b50ba615e84811326307451482e913de20044bb82cb1aba28ac1c6860d144a1a6c58c8a2c871b3074514848113260ba44f7880107190ba61748a228943332c7ee42e9857a307451482e90c16289434d86cd145a28ac390827c85d30ba46ab411d84ba047224ec4ab0c5a1ac2249c09d0cb90af66ae8a2b057a0ba605e8c1d0dca28a215ec4811326357451582bd095627bc1748c1d145218444bb91a912b615ec390903514590af66ae8a2b017a0ba460e8a2909261b8c39086e5145a182415e86b88927357451580bd05d2307451486b10c1240d45528a2c871b2e8c4bb42e9983a28a4240899305d20ad41bd89ac85d33074514838d145a0ba458c8a2a85d3) (q (ReplayFast.packedGroup 6 0x3f3415e831482b7056c28a86d5172a098458e831482b7056c6aa42a588d211bc2368ef716c22f8a138c0510cdd056e31c820700f20ce41c98cb102b63f347f98261065a0c5415082bd1b05056e35f826304e101e603c80c79f9a098c7f940798e3636ac66c815b01a20e2c6588ed505c20dd431c807909de360c6a58d530ab20a940638399117605f203cc5150d9a32c46d58cd90a92056c76a8639040e0a3406886bf1566354c15e8d830b02048c41f8863117201e46b791d31ae61b9a0adc15b0e370c541308ff289cf182430c873482b7145436a8d4b1aa61454658815b03bb156427b415b83ba352c5ca82631f9a0af42c08d8306ea354c146809907161b0428a8cb1065e056c2738baf09ef1b4c66c44e784c63f3435f8cb1156620c441a8acf153622b437e829106321c3c1878587065707e4124c659047f10fc17941dd9a962e541318fcd057a16046c183751aa60264360851519620cbc55986670a8e1b4c66c8a61106220dc5698835159e1d3443188ad1ae61bf47a38291063209d413c87bd0e224074187837102620504124823f0b0a447c0c5847f072a178c30481dc82b7360c133826504c6354c33586c11566162c0ad838d0a66211443188b91ae60126024871282b7354c36084e7066a229c30a8129900a2ff2017c02f1061040e139839315663b5c3888b230e261c6c39980730d1e056c2c582b10f1e13dc39480970656040c09487fe8e671c4434787328aeb15d402c4735988601ca399cb2307511cc60c5904e8e573a54721472987262e54559871116461c6c342868f02b60ac403b8ec88e37159438846e982220c42073c59f01cd164e1a0900d15d21c12240c2ad059234bc04c40c7815a031c6ca820682b7056c3b74077972a164c2698ee50729019e7f280770e362e5424080671f251206394899500ee3f9438d8b9512d612044c686110e361ba45ca47298e362e542d9808b13162d0c5ca407780ee265a136c5d50d122b0a03bc6cd00ed01f6422826b112a09b41c6807c80ef126438d898b172a267c03b8b10878f153c25883c68e3b17742ed8ad3108a2f7c5f181d11c8601c400f471b9fca2e54371871b0e561ca45ca82ad060a198412e80370c6e34cc7a9837f046a0eb238dc72b0c5a1ca45ca871b0dc60c14330825d01c11c6e8cf8b950d360dfc371871b0e391cae394919f172a263457786e3133210bc3304729972a0df45c28b072416266415682df15d625aa38fc3052352198238dcb9501160ab4905830505361982380c4b11ce23aea37ac2f5076a04e407746ed84c63efa2c1c1c513a102fe4c5808b0cee0b344a980bf0436276205fc08b19da02fc4c582cd12a613542c189d50a3718dc28d45ad82e215ac2e54583811619dc90c80bf13c22bbc6b885048a87162464e407d8d8201f228ec51d2249149e293858288ab149c22a44598a4e116205ec543017915062a080bc8b4743ec05e40a9815202f22bbc577017914ee29d80bc8213042405e410b821602f2088c1110179113622680bc8aeb15d405e459f8b5a02f22b7c5a3017915b62cf80bc8ad715bc05e45698ada02f2274c56b0179114e2b480bc88a3114c05e401b88a202f2006c01b00190ffe00d83fe847b098c11e4287850e13a210fc365043d051e18d814688970acc22546eba1f2200a370c4b7105d010e13180428db31b946a946cb827a484a364c4b711cd12ee88b8d5288cb119464f41d18962074210ac01b042910d61638ac6840b081421a42db85b612ea314c58b23b1007600e874681bf18a406f401f803e1b8230dc2d710b5049e78981268467186c11946c785d640ea350c61b0d411ae634d8f6e8d5f370c559434789320d1a2c6c58d040d18c684985148b8f40440394579a2ca01ca2aad1731f99151687583148a7f46b47e6453da35601ca245d13b040d119e233820e872f434c28a41d383a63362144d08b1b0509be1e5902881e748441ca40f187c218c205fc2ad0cee33b44c582cd03d6254a045c67719da022c16380bf13c203c40e182cd12a63b9408f869b0512445480080f304de1a62078c0670b8d02fe04580f101160b1c05f90a285e714f405e42b78a7e02f205fc67701160b1c16689530186022c05f80f181e6148a05fcced0cee022c16382cd12a60ab436f89df01e202fa137c35d0702122c4de408b9316265413791650e660b1c35282c705a2022c4a6426f8cee0b1c168894d018633b41568afc826b151405e40f3858e35c2045c98b055a19dc676808b026a09bc88a872901e509be01b82f318a904d64c58517132a1ccc079c6cd0af1022e03b8499222a262c34c872f0cee33b404589951e7215e44c886d31e0e263a03bc08b00ee02f44c586990e5e0b444a6916519da19dc09a8aef131a3ce40798990826b01dc05e857b132a266c4c586990e5e0b444a6916519da19dc09a9115244a162c45f8bdb10ce0e5c2dc4135817a15ec4cd898b0e5e0af409a883f0d5e262c3979123114e20144c48995017a175446889910eee02ac77091630aaa14d41fc826f0cd219ac2b940f3932a46bc15e8135107e0adc2f58ee0811745944c586990e5e0b444a68ced0cee03cc352407793161a6439782d1129a4594676867700ee445435786b90d4a022c28dc0370956146a35cc9910e5e2654783898f0da615e2357cf390d4b2bbc4c64699933e) (ReplayFast.packedGroup 6 0x35542a586691fe601cc2ea8ab31d1e108c2c382071f92313c0dc876b07ee20c41ed91b9101a1c62073c3390bce1c02048c07b1e62360a03dcff30122145430c832f00f236ac03d839504163f341528cd901ce12c40bb81110b3e05ee09a8fb30a8105de2cf8b9081cf145430c8395054a199c383815919b232c4073858b1aaa061c33586690ab20ddc0bb8835115a1bf418c86e882ef156453084c7099202641e98b7b0a1e083c0bb83d50429039e1ca82a50a2a1c1c0ac8cd91962096441888610f621f1c0ca88bb117233843b688450bba1914073846f0ab609c2073c273072a33646588baf0a6602640738b7b0cc2083c0bd91b9098e36f426485b5083a007410a841b1125065612c87c70f62218441885150c3209cc1ca8cd915661c3c38991d30d0a18fc320868d1b3e18043ca820f02f606b440391b904e23f245d785b90b6a14cc04c841b01ce113c3308194854b1454383815919b232c455982070c7212bc1528259106221843e391b904e22f8c14e85b50e1e474c15784110c7e313a138cab30cce151c2ac8d5304e23d6c67c839284b32b3c3b5863f0e1d082e28a870702b201ec74f417b8cd2355205cc877013101ee28a870702b2145404880b90daa2e546d58cd900f232c41978ab300f605ec10386391aaa12bc2ac8229053a1db431f889882f70d7459f831506d63f340bd81c103b7044c3ab840702920534279417b8c3a2abc3028407009e0674089404f84ba013c56540cb8c3a18142038aaf018a032c01d819d03e101ee28a86d5172a33646588d550ab205e403d831506f6070c0678eee82f332c455982070c721f2203dccb10ab2097428a86670daa2e5430e8ab302f21a1431f807b0d6a367c91886010eda12b40e084b108f6168c2cf854082f319ac0e78ab30e223d6445d831906460cd43e58fcd0e320ddc3d18c1f01320acc795817917e902e604885150daa2e5430e8dab15660e4c05c8ee5062a18040d680411fe902e619c83930a2a1b545ca85e519b21c1c559868501720c542f486770e2222ec46087cb0ea20bbc6aa40b986720e4c65881c314be0fb405c8fcd07022cfc80082ab040e18e404c80ad11dd02e61b18b390e92026408f8206812336ac03c8515065e199c05c83c302f61b346a9866b0cd232c466c87070d2a0ce4197807303b614543668d53041618bc2ac88c304b2084c21d83191eb20d742f48fe701321b54048420b8a2a15641c987070daa3fcc2f38df91eb2026410585e8887706bc5d68f58835f22d41c9417b8a2a1b34333851500f236ac05c81af065e3364039870702b2076c1e186d5172a0e2c0e786951962354c0bd8315069f0dd416f8eea82f71754559843b11723b5c7ba836f069e0dc41d488290f7a3d1c19a8097115a22bc3e58ce10eda2204142850702f62f0221dc5590cd219ac5598ad3160222547a387bd0e320ae427c885108763b5c7ba836f075110ee0db8ab3117622fc4378867191a2ca430b84170826133c2df80950ec90f0e7e686670a2a01e46d580b9035e0cbc03985d50d2a1c1c66c8cb102b21b346a985590daa2e542928f9b064622bc25a84b317b63d64440859106da09561a78003105239ca0d7c32f00e61c1c66c8cb10962162c68e833904ba064e31788c2817336ac66c832f00f232c41ca80b90672061e28a86d51aaa3fcc2f3866b0cd2156437e84d3084222b4648819319c2085205cc7070a2a02e40acc6cd0b0102e61c5843b1f9a0e5419780730baa1a546d58cd900f2145465880b9051a0dd40ed84d51daa026412a84b10966061c64288bb117222fc437887d10ce05640d78c331652183c1e18061093e135a0d7cab3035e13e43de8d5487870cbc0398c85117e219c45d886f0cce2ca41e184890b6a151c2ac8f5b1aa50f0e1fe834f102d061e66c84b3096a0a341c58fcd19622acc2c88295030e011c1c48ed7102a22ec43788ff1652183c1e1418799b212d45598cb10b2212cc14a858703b63b5404c8375093e061c207860f0062033447f84eb10ea0fb43dc86d51a0e2e5424084a2893f07e41228e8d061e354c18c85591eb1061e2c384b10baa061c594886d10fa196421f81110269061e25984b515660f0c40986d5084e2e540c38481032643ba12ac5d51a3a1db442485870b16164443f88bb10da3b5c0239047048a183c32c843f10460bcc2a38fc883b7081c31c9134817310ec7e68395065e01cc2ea86951b56336403c851519620c540da853706ba0dbc0ed8afb186623fc25884b5096612bc2c8886d10ea0ea41c48003166a21f43ee88250efa2f040fc817b1d162e543308f611e5602e20edc3150a2a01e429b836f072a01cc0da838b1b5633641978cb11566183c2348d551fe615642ba81db012e0cd464841db8cd219ac3de871905860dc43aa87c50b223dd401982551a3a22ec24f87b503b515d604a85d50cd215646488a85066a12d425987bd003a0dc45fc8aff1ee914de1ca8073062a06d434a8bf508d31b54330443b8a2a1b3438385150daa14da0f3c8b902bb00147f9415b836a4662048c39302ba2acc5ca85e7058a301c0f38c910b220d9c048876e820717d476b40c78aee15d203cc51509ee35540ad8d8300f20ce41c986c119620cbc559866b0cd2156406383031fe609941338c5f115a229c4588835159e219c8dc81031ae60d9c21d432d84c2))) (q (ReplayFast.packedGroup 6 0x21646fd862f07290a96260831915ba12a42bf85cf0b9205d413d80991bf60e52113c2270a2909661bd83b0844f1b34020866700f2354c113832f00e616a42b785a70d3e360c1038ca1093a0e54107860f0dc1089e0a9856f029a054457a8c6b172a1b4c7e5875718ca336415680b91f9901c630486190c5a01c4039407d8cce010428a8079044e01f2038c5d500e1089e7ff84a9057a089c0b685ce844f3ffc1ba8227074a4822113c4a916a21adc30c869e80fb01e40208375203a0c3c03e825b0426324c0dac149055501f61ba916080e330e410740418a2a1b54020807900e201f428a86cd1aa613bc6c1827d062a0cbc3338b9504c206c411384e90ad63ffc02c825b054a182430c862f00e60e540da825915290a9635d837722d1089e03e8079036e01c20fecb5916510786317843a836f04442b7854083632e5418a866105660264090c377235103d62ed83388083145418a80f50cee01f427785e9065e360c6d58cd91fea2e541308393156619ac33485e7024201043a087cb19c23b1404b859c8237089c827407d80fa355208cc3410e0a319c12d8fdf0a121aea03ec07903fa05b419783151b5601c41818cd909620044335854f0232360c0db82a515661ef43c681fd00f2199c03e811b15a6211413581b10132078410385950a6a14cc07f86451d85078637785a703c106c666c8ab30792024c107411b80f216cc15281fd07160cbc3348ab30cd60ae43cc83151b5601c466c81191b0606dc1ca87bd04fa058c37787850f6620fc45c811b041e06c410385a703c202647158ff2864b04340aa41e186ee383c28084a90b9a1b2c29341b18962165438a83f306de0dc208dc1fd00f20cbc18a8dab00e20c0c66c84b1002219ac2a781191b0606dc1ca82a515661ef43c683250cce09f403e85e50e3221443aa840f095611a430986bb049e0f2404c803321021b5478781e1040e2e542c381b104c21d7408d8532879333642a783151fe63c443a9820680fb0cbc18a83030962153c6c18395156601cc0da807d10da23fc3078349841e0c9e34f849c864b2acc30c84e700e601f443643098956309a152c011036e36ac66c854f09620c5436a8ff30cc2098419a8285812e2b5a13ec07900220cbc55986670d0a1a5430c86b30d62096c254856500b204543de41fd836e0e5408c8d831b5633642a7831515660e4c3ad8ff2836f04646c180111b5633642588071062a01e41978ab3036e18fc36a8b950d8a061c1c941b7802204646c18dab19b2153c377807100f21b540c385e90a0a179c7ac41878c5e09740b68b5123e9046e66c854f0cd219ac2588667109a211441a87cb19c21db445c85dd1dfa0854379811a823301c40cd807880f72ec45ca40719b56336418a8079065e2acc7e681fd036e352c28a8d5300e213bc26e854f096201cc2ea83250ed61e5443687c7100e01ec08c86d5172a0dfc28991a90131046666c84ef09620e540da8afb0bf2182430783ed041e12ac0c3820480f71a24345864100f63b02038c32f1a96354c334866b03fa3f346d58cd9062a2acc6c1836b00e2153c18488bb054a1bcc1938a6f16461ef4347837080e3360c6a58d530a2a07f47e68dab062a01e41978349079201c42ed85dd0c7e191c33386690cd6336455981e7023229bc3f586f30de220d43e5811b042a3fca08dc61919b213341e985e31fe60644142407186d62acc361876d0fde22ec08c864300e23f1208cc36b061a0c1c08d86f304fa1ef2038c76d11761b0c3f7876b106215bc334866b19b22acc321820103fe29bc37986f118e211bc535820f1f9213241ea811900e2211a1e4c3491f9a0c546c1836b065e352c6a986690cd614540db81fd1b56336403c85b30cce01cc34a85d519fa22547e2876b0ec61b0c37986f110da20c43f78c71060e192410081ff08de135430184950bf206d41ca88010daa083c5ca83c907aa085426443c9899a0f2410a446f99b22acc103859907520ae408c84c88837365c2548e0e869301e46d58cd9062a360c6a58d530a2a06dc0fe841b095e081c2b68349026a1504274856b00b22c1412d8a8109e50d2625782070ada0c547e6836b06923fca20dccd91f9a0dac20d443b89ce0e5220ec2b30131106e25782070ada354c7e686d51fe6412c00287d5069204d458283c389d613cc28080ad01320acc14c43499f9a03dc0a48b6309da1fac28087cb0a26026219cc5dd04290c262588ce10eda177432386450ae61fb2152c7eb11760c220dbc0f50cee2e5418a8fcd07260d7c6d58cd9065e352c28a8d53000a1ffc45c833909de12c400287d50cd60c6c18a835f15663bfc0d686b900e617bc2ea81b70d5a1bb43e38097054a3e1219ccd5307260c545598d830a0a048476b87cb05dd0c26184830701f6190c0ff82b10e2a165c1b842a5832e1e8c38c427180e60fdc5e2883f0daa0d245ca425986ba0ec41d6817505fd06e62d88d38812332c466c8549096201cc55982070c7217b47e481b9109a1dac0488e431062103c26483db02322042073c54909622a12048c639041e13fc103407b81f6207203cc07b1b060cbc03c809101cd082e2998deb0b7106566588cd90a9212c403982070c7217b47e481b910ca313c7d883f707f611920c3c3d31f91039e03985d509de145436a86d31aaa336407384ef0a2a1b4c66c84b11962) (q (ReplayFast.packedGroup 6 0x1b4c17e82f319b23f342a7874b1e6214120d7c6191aa60e4c2d481af0d6507166a5851500fa0104038818b027e354c1c981c51a31071e03e804100e2352c28a818b027e354c1c981c7038b1a6c0d7c5050d36360c3428ff305fa076a03ecd4b0a2a199c3698d5300e21b542f38b950c32178c020839300f231440d790371ede346403b8d830a0a0714137807d0d6a3f341278363000a1ffc1cd41af9a96145436a8b95027e354c020807107261a1434d850503c617f40d78fcd070206d418841af835e360a0f1cd4b00e21a6c2828d830d0a199c28a86190bc6314436a8b951aa601041c98bdd00fa076e7e681af800a1ff203ecd4b0a2a1b4c66c813f1aa6009c020857d0702076c179807d040d04fe6a585150c32354c0138071008201e433386d319b206bc36a85e306aa337415e8d830702078c09f8bdd03b61d5c103807d022104fe1e5826f0bfa0fa4155842b027d078e30c8ee51a323ddc13786b4838f3b947b786d522cd06be02080711a96145411a818b0daa06ba03ec54f00f906be1aa835b0702488a0c0c595227904f626a85051aa6360c1c986d50bce18547ac83670c05040e45688bb0205024e25885d5106a21bc3b68093098e060447f84131651009e6d58079004e169c01380790b5201e402080710726009c2c3813d040e151c6c18d4b00fb0cbc66c80710726010403e8d52827b151c277856904fa04f46c141898082486403c40278082009c0b3cc551b0504a653c869c80a7015c0298526804f36ac01385150d9a354c1038cd90a8e01c41c9804100f20cbc03e827d02523e547f94129808201c41c9832f1aa601f438384af114e04a47e686250c7e1ab47f9413d9aa63ef47e681298702044472c407d8e4a12bc55985951f7a3f341c0807d06320cc43de81291172211474a85348253474c268407d8b2a1c9403d86fd0252229a013c5150d9a01040388547019e009c62a80731aa60cbc6c185050d2a18941c082ab035a06bc37e88ad10de07f2013c041019e36ac03c866700e2354c2a38393065e2acc013811502ce04c43de815506ba0e041c38fcd1b06141418e85651eb1009e30c802704fa354c2a383930a4e11fc2f186d51fe606440c58c571e4240cc17e80990a0a304c7e640278a8e015c0298527019e021427985c109fa01f430c84070d76009c11785e280fb13bc6c1869f0d2a410c35b86250462413a03dc5950e4a2f6a038c51509ee089c03c80410cce1304038807b0e0a354c09e85cf038e12a45ca837b07620ebc12d82ad05c2016404c807d0c3e3f34067887702bb04240aa413d82da01e203dc07902da01e403d8c6704b60104038825880f7151c03884c1044e01e402086670a2a354c03d84dd06f6360c0b6911f07620ebc12d82ad05c20b5c13e8099172a04f41038595176221dc4188fcd100a1caa09ec16d0c320b8c0678b9118d6009c03485e280f7354c28a8071044e01e40208667027a083c03d919f0312230c6c1820f00e6151c127825d04b60e5401e827d0c1e388c0ae80988313360c2a386090c5e00f471180990312093c12d827d02bb3fcc2588395041e00c419780730baa354c04a82c902ba3f341ba8eb91d8e20c441b81570ed61d341d781e304f20e820c4c62f072a083c01e8e23013200c43048073065e3fcc04a82c902ba3f341ba83b102ae170c06e91290f0d05766a98323042901ee19780730baa151c103826d031218243178395054a1a14354823710da2b4c03d837502ba3f3203dc9cb075a026416b807a854b403c7208d830dc209f6274856b00b109b625485c506f6447c1d8839504b61aac3078059201e15ac3708d82831301cc10383f7095e0cbc2ea85470d761ac412e8685072a08dc436887315a61e7c5f184e107a602b42f18189204104f628a80790cce09f424e40718982089c03c80410cce01c41368515054a04f4255862d09fa1aec1d385d0827b04f419c839500e60c64107803d0c1e388c04c83a5067a0d2c7e6821517290e9609e8339007a388c04c8073072a083c307919f1b061a549108d530a8e0c64197805909d20e8436a8b9506b202547fd8eb9035a20c455185f2874312c43078ab3055a0b5c5ca80951d722b5c418826704ca2a8c823874517b10ce679082df0c5e200408e803b19aa0162152c0790a2a089c020866705c60dec59f86191722009c2f186d5046a459c811426d808201c4260822700f2199c28a826d054a0b8c1bd816d019e2cfc2e78af518d62e4425480691cad0a9613680790cce467c15283a111850a96136804100e2199c15286b3074a3baa152c07904fb467c34f426d8a2a01c418c80790082182430c862f0c5a00f4711809900fa3f347f98215872a098c6fd87cd110221c419780730baa083c10a84b1096a12cc211826d208e360c34a8254842b025416486ec80e30c642608227008201e419780710d7e17542ed85dd00e609f42a38ff31aaa406c1ca82070cd619a4632821501320b246c3427d82da319430f4071840e09f4257807084fb36ac66c407180f2467c7f98d83040e0c640208079065e199c1528fcd1ffe0d0428a8d53023a09f41ca8c65013201f404a82c90a8e13a423f8bb10b2a20ec03887d12072178a152c273040e0c64020837b044e01e4333830304c61ab441887c7054a145419c809902ea0b844e5825b06b2030c65f81548673) (ReplayFast.packedGroup 6 0x19e45ab899f02de1c8436981d300fe028c1d5871f01360c6409c898901de0dac83a80c50155028e0b7814f0296054c0778089027629ec2a0407f8cee198402d8079060a0ad4033807f1342178433c899f0da62d5c0b7811501be19ec33f868f0d1a0b041c5844f00de074c330805b056a019c4d087210cee097418282ad07561c7c18c8995098615640518587180d01fe03f86d303a501fe02d8079056a19841828677055a01fc03c805b056a019c4d082ad0cee0c141ae836b1312026e5ab816f067e0eba03fc0671342199c12e8679133e1c8454e8aa91172156458089950df60c6485e40798cce016c3308677055a2e5413082b3013203ec144825d0cf219f45ab867b0ce2354c0b780790cfe01fc29081a906323c4c097809b0dfe040c2c383cf03a6153c2a041038cce19e46a980fb05120ab433b8661172a016c13082b316ae19ec338825d013205bc03c867f00fe14840d4831901361bfc8e883771f9a001445c87d5022a18bc55981cf0e2a423c34286950d1a1a3c08186d303a604f46a087eb0eda33842ee860123a206b414f814f02a6000c74880b5040d04f634781fb040219346c0854f0ac20ac43c687a91bce06f414f410381f60a2433c82ad0cee19845ca805b04c20acc5ab867b0ce2354c12e809902de01e433f807f0a4206a478983ef0b9a054437a409b8cf2354c5ca86770cc2016c159809916ae05bc156826101f60a2433d867104ba01e433f807f23a20ddc7e68005117214840d48f13022a19f455988ad114e20d43f38d4103f608040ff809b0e2a1a34326876d07ce0fbc36985cd03a615b4257820681372e54002883f0cee016c15980990cc206a47898029041e2acc2c383cf0b9a074c28083ef1e8a081c1f9876e80ff045404c8ab30cce073c08183771f9a00141918f73206238cc45c88ad03f608040ff871116461f2c1b883a90c9a1dc43d0876d032e141c03f809a820705bc58140fb8cf219dc1bf8661055a097433d8dfe814705a460f80c50472465c0aa407d86a6072a03cc35d06d60eac7ff8fcc80b719dc3308315060a097402d83e51375016e33083970c5e19dc12e807911aa261c07089b900fa16cc05180fb0d0a1ad424d848d020626cc25691fb08f61b4c33f8d1905220fb445688b10732219c02d8f830b3e0bca07dc0a300f2119c18a807d01c226e433083970cee261c18282ad027a03ec1ae8a9d117200141bb89a2827b0c5418281690ced040e03c8467062a03844dc872115dd03ee4dc825d075603ec18c85b3062a1c840818bda81f716cc18a89b90e42161c0f2858b01f62bbc4d941038da6456207dc62f018a055427684f30222042427d8407209601641f48d02814701f418a80e113720e5c18286770cce2d5c0b780a3114e2b3c081858d018a03ec54e888506ba167c0ae41038cee0c54182839701c201f405188a7159e26e407d88988147199c2d9831513721c8405182fa81f719dc3308079072e18bc03e85b30d0a09743bd407d862a03844dc87210cc20e5c317867704ba261c18282ad135e10d40ba90bd023a0d747ff807d1f6a268c00288b90e262a742c386850b9a38bc65085010cce19c459585ab1c6619fc456864d0ed90386366839681ab1404902409386a629cc9108153094101f618c83150a8e0d4478989b90d661c847f14079862a0c14330867700c718dc12e80df01c1018613982cb01e500be2a880fb005e131a020c5471d1215a2013c04100f214540b385a70da6336462a807d1b061a5403c804100e2009c28a86cd0a0a059c1978d530cd6169c79080990cd201cc1c985b31566024c03087cb10de040c0318b290be60fb4275813d09fa1bdc2b1820f0e32183c3d186d5172a37bc06a8ba080c72acc0bf8881035e018a0bfc8af117a17d4388406385e610fc2ea817f0cb21f04121806282070cbc02080710726009c03e80730a2a199c03c86cd1aa6059c33585a71e4202646c185050d2a024c030886f0f961754559810311722c0443e8f490f7a1eec0c18b29035e05fa0c1c3ed07ea13ac27e820e82ff05fc1244103865e1754348860905e631442f181911bde3fca030c6690cd61754559887f115a22ec0818f4918561c3c03084910f7a3f3429686590f7607e40bf820305fa2ca40c1831910da2cd45d08ff2812714146c18d530cd219ac1c98ab3012622ec604810281273c8404c80850a9e2acc27e8093041d059e28a84f700e2145436681891b061414103866700f201f428a81670b0e0cbc0398707190a22ec1cc913d0691000600084cc82cf01f4197866700f2010403880270a2a1b346a986690cd6062c7e6816707261a5439281af83ce30aa0c5c18b040e1b3403982bd1b06141434a8327041e06bc2ca8efd11760e6489e84f6835f0cbc369854102160bcc10783f7213206bc304860f0bc60e540d0819d00b211340e241af8baa17c468386c910da0d7443e832b061d062e10386cd00e6062c7e682bd1b06141434a81af07ee0d220d7c319040e354c1c9832f035e18243698cd900f60bcc2a0812f038e144402b8456838f11341e6885f00b101ee2a7807a838b02a42a041af8baa2acc2f8887110de22f476c810309ed062e36683030daa0d5209fcf4b040d01f60388d4b0a2a01f40e381a1072a1b545ca84d3045e015c33380790082062c0c8813f1aa6009c0e28b05035e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c456984c9098e36f4422802307ae0032011c4b115a621146de84c907720e343c8802280cb2b4c0328dbd0859051636685150da205140458d8f0dc5051628a81db2432076c24c82290da2076c03381590306169459081450dca2bcc59841838452417436881db00ce056438386cf18fa066c7da884903061b947fb851b166108a679881da844f08743724215a27a37dc00f42039df22aea0fec557239501962588ad300c907d6306897883cf27744ec8ce513c105f65ca8d8319620d8c0258b3902f9019642284c900ca390a0f2d1711361078e35788d083b7352c3668a430d9a076a0efc4b10aa246ca0eecff70dc9076e36889df0c6a2b020e9c6851dc9073615680bf03d633b20e5cee503861a1415580ad1a49071e1c982c5043602620d8c21b017d06be2cb848f0a65060e3ea8ab682ff0994194417d823e02620b4c01b022202f2095c9910b2a1f8205fc0bf05a204aa0acc2c7017d04f677e870f0b16284a090c5890b16287a078caf9004a284a05bc9e9059e2612051c1bf13a1024e39086e5133e0b344b3407995660e240018295102a382c2fc860f07f901be1bd8d2e80b7153c7eb914480ab153c8ee40138cc219dc0518063024201bc00980930c7202dc2778289040e198433b825d0146016c10780550d0a01e434b807301e20fdc09e88ba80f30154342812100de004c0498639016e13bc14486610cee097403c80a30cfe01c40ac80730c4603c445c887d0ca210fc0b4825d0d7642248e8847b02a6052c15b40f181e21c520acc0b709de0a2433f806f00aa1a1410781210026024c31c8cb1040e2e54559815900b50156037820f0242004c0498639196202dc2778289040e2e54559807900b6198433b80550cfe4734039869502b30fdc09e8229030504f61cc886f02fa138a02ac093016e13bc03786771a96160414480790146016c02a86608243028c330867700c619841cb813d0c5e048209ec093016e13bc1cb815900de083c35e80130c7232c41448207172a2acc02d86850e1e22ec45c839916022ea426f8e0100e602d434b867f1aaa17745bf80a719861dd2090c67700f23c643304093816e004c037820700f2028c3308677055a05d44008ae723520c640498d530242151c13e8453046a08ac0e9817f17c620d445686ff004e198c84c813c82ff0f4c09ece990a29048633b866100f204f40378677055a19840518ae702ea02dc27791a90126354c5ca81211ffe3f3400288b906ba0a2434287150b0e052c2a0417d852617e2090c377209502de0378d550026198433b805b00de028c068838b05360a240bf8fcd024206bc65886ef0b02081c2ca84b7156605f41cc80b711722c04422862903e906be03781b10ced0486037817f1f9a19dc33080a300b62e54130801305360a2410384b701a20e2c3b6812102fb22ec10385951962152c0be41958da606520bfc06f0026081c33b8661014601e402d8b9505360a242ca800511720dac38a8685027b32841cb40138cee108c0bf86610cee01e405182ad027a06bc0098396832f14048d48ae704ba053c2d3837703be13c4707904b1066073435381ee802714048d48175032e0974369814f0b4e077c27886f50026102a0d7c06f055a19dc33080a300f205fc09e8d4b051209745ca805b0b0206bc02ac0550c5e0e5a0e2c4510cb9015612e80550d6906f61bb8c1e835f352c2c08cb11aa61a140b38169018a3f341bb83ab063206bc0aa81110a96162c30a41af8b0232c46a985870b3e152c30a40559a96354c12e8b95091a422402a81af1f9a059c3428b0a835f09741bb8dde832f0974311819702bf47ec2568432827b0a240bf806f00f2028c330867700e2057c0cb8cb1035e164c6a98169037a1a1444280c506ee167c09e41bd8cee19840af81af0c4648c41bb8c2f022506be33b80a302d201bc15686770cc2028c03c815f032e188c0bf825d21120ed46a5904a832f46a40a785a71d21057e144867f00de19dc03884d500b62e5413080a300e61a542ea815f1f9a060c3778167000a0c8c2908723117205d4280908f0b0e17342a386ff0a5e22bc0c5c8810ca2194c24881ff0c05062604991a8830701bc6aa415f80de355414486610cee028c377815f024214820afc28900de1a54039867700e219fc0bf820f0146034402d838b02be06c4658415f8a2a057c45c8b0103ba1be20afc8850baa3dd4388828f06de0ea41b888250f2e077437c88af110219445808f7510c621b42f98b29082e0fc42df815f009a11220bfc6610cee018c0514167800a3f420aec20d21a20ddc29d915c81bf140406f40d5833a07040f740c18b0e1654103850101aa030209ec11102a9040e7b5865d08a2006c1bb80ab9ffe17ea03fc1750a2e01fa037c67700b6028c15a866101560c6412e806f183d038632e90610036016206fc5a71cf502ae05586d3072d02ae02d82b5015603844cf40ab83a6016c15a80df132a019c4d087270ab21bf4330805b056a019c4d08079014602ac33b40fb8e1e2f942da40ab84ba02ac078c35d1bbd037e02d82b50cee01bc38f40ab8e42229c56786df153a1824655407980f20e5a03ec25d00fa29ca051c05b060a10745ca409b816a000a040c815078a139203cc67100f101fe01b8cd319b610e4040840301e101e6330805b00f20ad403389a1060a199c33b82ad04ba) (ReplayFast.packedGroup 6 0x278a1e4c6d302090be633882f8820b041428a405b80b6013a0e9c7f10e1e074c18a405b862a06b47c3401d803a016a029c01d00a5024e00e8092832f00740cb43b7803a149a1d9c01d0d3100fe00e803e875b00742bd43a7803a14620b2c01d02c90e9600e8da68743007436c4397803a32021c3c01d0c490dfe00e861486e7007485a4365803a42ea1adc01d0c610d6600e90ca86ab00742e34353803a399a1a8c01d0a890d2e00e853e8693007429e4341803a122a198c01d18ad0cb600e8faa865700748434329803a1602193c01d21d10c7600e908c860b007487e42fd803a2f5a17dc01d0a450bbe00e90e085c7007428242cb803a39a2163c01d19bd0ad600e8a4c856700744dc42b1803a279a157c01d12cd0aae00e8a46854b007452a42a1803a27ea14fc01d14390a4e00e8584852300741ac4141803a1a0a082c01d1482373c00e8a41051e1264008810520ba05042778a3b0522285425b876d115a0a4c3728ff7024a3e92149c01d148228bc3188c8e8523108c147c01d178e2902142c58702690a0e2cf813484ef00741309219137109be1fc817e820b00743718a410c621c843978105148509b600e8a40844b0d9417741dd803a26e425d8373052d057e333815f002106d6311866700221a5c78c41ab8b46055205dc01d1b0632c46a986390542081a02fc0bb00be00ea0c6c55904ee09d459e916a8313098c1964145866a158c04b8c9082870cd42b182848283019c5e58263057a2722063c319018d04662578e9b17e63f22082c4dd13bd04062b684ec81db007411240e78ada29aa04ec33f23e50106088802f836e396413e401d8d9a0072016c6110e71007636886cf003a352c016802f0dca352a017cd4b008218240768ff6803b145404e801d051d00b602080611ac90076020801d005a018404e8145148613740ee402d80ce268200ec04112f600741468013013a01044cb8a3d140a00b44e480e7005e0772073c09d028a0d04146804105fe031e1bb816d075d00b604e804106d62a4c51d802d005f089c28b802e805b0274020803912be1ce4304821d09563e8c0168a14805f05140ba8029095618840d58c67080a376a00ec04112f602740a2801d02ea01044cb89b100c20b841a88029170227ca00ec04112f628f44af809d018e010411a803911e2265c50289c90962025413181dd0e7208747888a150b2a08bc41f8cb519e20fb40588ef507a6132c01788311076201435687d103a2176c00e8282818f257c4d88041028a0dd442e826f132e1ce43048ff7023233240a48c6a813b1b4436685150d9a02740098041028a031c8c481dc818f290c517809d00262bb204ec6d10d9a051404e80c706820dd442e826f0292050415583b1031a096c10940c78a2a051402080c706fa019c583806103b9027628a81450082126433980c706820dd442e826f1eb6320c04e8131020a07240da40c7808225440258143148501f68db884c80831b3436880c7028a0104080807d0026290c26e83dd0a29010602086d1142a031c0a280130a2a0624073918907b9039e06380e70312019c367826d145e28144d891b112bd09b60318144831301f452140e780fa45f2063c07d028a097416f8a43028a31541be8cac80fb01f40a2825d04d901f63688041142a0a442ca84b70312039c0638fb5002627244d8807d12bd0a460c4828f8ade0a4a063c0c7028909b60a28341053e0ddc64441898a2a039c368828e82871c9c51740e7828a0b7c12e837b02860eca063c175031206a203ec36b11c5010636886cd0d9e0a94521807d028a031c13685150082039a136c3df00c5039e5988c3b145d031e1528a43054a010403e826d05220abc340814504ba18dc5a98add01ce031c1588515145e1c9c8fb42b185be0ed42cf81410a810abe0a2825d0c6e230a073c26d0522051412e863716a62b7428a8a05008201f40a2825d01ce0b7c1da8b7702ae0d7451787270b1615246108af881cf41744cb8a2f12be2f2c0734291828a097431b8b5315ba19cc7848a811ad22e1a136c04104da352a03ec291028a05d403e82f50a020d447258fdc854b108c0a24291808205146a5810104db28ec4af8997209227ca08fc26d1335010636780410c46051412e811f16f62d4c56e8a811ad2189a08fc0410a2a051412e8623023e108c521828f80262bb451740418d9e28140a284230082290a0efc6230d8639743e882908083352c0a2825d0c46040408f8013051e169c0b680df052612c447889b1147a257c5e5899713e6025414f895106d60a54265804107aa12842028601035a39742ee81df0dc90a7e0a2834123e5077e04a84b1028a0404311836b052a132c0ef804107b2107c2508717080a02bc30083b7035a0ac47c3831f03f6441a14ac623106220ec53a87d11f0e0a4679581ad05210a4e0a2816d0ad21504250810914e5047e16f811f00762e6a148c191009d0a3e0a286970ce64732144c5dd047901366b985b50b720abc026844e84f30b3471e426f828a0dd4746426d859a258a12cc957059a263a11cc59f047109262a38540847304442a04235989603ca03fc2f500fd08be131859515a62cd43f488451a0212e40ef8d5903a217742a982b90ae6111432784a5061908ae325864d0aa60c7c1834229931e12bc4c841db896233320c1c47308a9008e42b8652801b)) (q (ReplayFast.packedGroup 6 0x44f42c383f310da1f54191826300321c3438480d9013207b441c854702da173206cccd9041e12bc55980d9062a2a2c38183950bae0f548d48fc90296092206cc3f705c21f8c1ca860f0bee06b41bd82a8803304143388b9519b204cc1078d55000a22e440d87d504c601cc2d980190e221a143498ca1072a183c545873f062a02ee632809880330dac00c831511da0e5203ccd55172a3f3400288b910da1f54191826319b201cc2d9810509aa01e419780710d2a175405d871501b2026404a828103161f3206ec4910c0503662b681750a0234dc2e6831504fa2a2c7c381e104b60e540d682f5217102ee2b68d550646098c559836d06d60c547908099012a0a0437687cd0f8e1f2c25984b511021f9c45682550ca6194437f84410402158c11e407999b205842b684d5020a2e547e68133041e3554002886d0faa1e14191826300e62acc31e867100f202ec04c809505021f1c3e787cb0fce2b6445685711a8203dc0fc85410cbe151c13e868515ae133c37f82170d7a12cc1ec87670cda045c44180dd01b21de434e841f191a364205dc1050ce201cc2808d3702ce0c5203cc6710ada13541078d55000a21b4191826300e60db4385836b062a3c8405d80990a8e15ac04a833915ae0e5435e84b3096a183c919807882cf2a2c1ca862f1e320bd40cb41618ada13540828b951f9a04cc6aa832304c616cc0b083151e42026404a8c910a8e02ea0b0c00511721f54131836b02ce32f43b041459aaa001445c87ff0646098c55982e307260514212836318560e74591869302c104ce6aa832304c601cc0258193040e0cbc03884af0baa17b437688ad012a1bfc099809882fb02740be83c90006060c2d9810516322de46b382ab19520d94813826303260cac15a85d50d5a1d8c41887c7110235ac372860d1a8a20043338b570ca619442b581fb00520d4c2308566832712ac338830902da15bc12d827d0b9d05f60be818385c61b8a0bec1050006012c04e417980760abc0f8812d83222fe2025c56d1c2e012c2b58b56817715b409682f2813b1b8c39082ab00b72ccc150404b8ada385c184825b04f90126306860b12e1011e12e819316ae05cc04e4003865204140238619079635545ca8d83196201242a5858b0792000c1c985e715aa01f41bf88a70d0a2b3c6cf81d32301000e02483cb079233642588cb11b06162c6aa8b95008e0ca4082805b00963f34081832f00e202ec442920704ca099c346868f088e000a02dc3cb079233640248cb11b062e545598d55020a011c30c832904ba016c778831504c202ec33883c6817712c42c58d55065e01c444280550c96481a02dc4b11b06162c6aa854b172a17947e68525000a0c8c7cd88a70faa0dfc2af863f00b501261e58cb11b062e545598d55008e179419483c919b2156402483930bce2b5445688b30f961d44112831500fa05f410a8fcc80fb336419480ba80930f2c6aa8cb1079233642ac8d83172a04140238329071601240258fcd020601f403882070c723f0c61888ad114e22c441a8acf10ce00845d891d31a760132024cd55196233642ac8b951566041402480711f8622b445888350fae219c02d8ef100fa0c5410382611f5e30c467f8ef680b709745ca8d55020a18647e685a10e9602540c880991a66225c02d407d8b3e01f2081c6190d2e2aec33881030cba22742f18a65030501f61bb8111026a150436584750525012612e86190d2e19c421980490206080c2f184291771012630c869705f1011e1948105079207bc02583cb1aaa2e546c18cb100e633647e68559008e0e4c2f3803f18be0cbc0138695115e1754554888517b622041ae8587157a19440fc843f061e0b1c179404799b232c46aa8559072a01cc1c58049065e01c434a85d51f862aa445688af114e20d44378881159e36f455e8f7519ca0914023807904c23382024ccb11aaa15647e68ab3009222ec45c883516022a0c7e186fd06320ccc1ee40499f9a19c41c58cb11aaa15640398f7500920c54130814500fa0a0c1038179067e226203ec4b10b161c3c8e986850cba10fc105853300fa113a141c111079a3ffc00d828280933dd41c5828d079e162c0244239934246fc4f44215822208e20f7c3c906520f2c6aa8b951b0632c466c855903de0e4c2f3803f1bf2009c34a809915522f6c1ae85e91fce18e20f7ccd9196235542ac8073172a04141c581ef0606085419780710d2a17547e18aa9110a22b445788a711022b3c32986511eea3214122843f0b0e011c1d4813505e60984412810b065a338402c845b0891085612e8cb11aaa15640398ab30c5e19c40fe831504c20f1c10a433f86ba1a1419f43c7878e22ec45c88351a46048a1e3c58b0ab21c3c07d8685078e218a10ac671079a0c647ff842102d2064423f85e283fb19c412e8cb11aaa1564559862f069e081c31c84af050a22ec45f829d106a0e64433826504ce00840fe8214850b0a34181838b050a03ec087886083df09746588d550ab22e54082862f1f9a098c19180050e9632443ea8191012a026417a81ef035a3e1c632831487bb18f43b3846d098e12c41e6423984720b1c188c38106210f5e654800513810f3e3388284862f2b4c2a78bb102450a161ba8111067e0c5c342865b050a1c3a19fc111226203840e2833f0bf50f360888a8e87970ca437141e783ce) (q (ReplayFast.packedGroup 6 0x355408280190c32000c2d98fcd04c6001419187ff1172039c10780a90a8e114c2b58cd916ae012c10388391b0e12bc047809702020b8c1c9838706c62ef40978de8820335547e6832304c62acc0238071065e1bfc45688a7106a33843b687e71e8a0a22025c45319b209f46aa80050faa2acc02581010132170421286bb04b60e4a054c0030ade032c7e68d83172a355400c8109013202a41e4814719b102a62b78d55172a3f3400287d50646098c5598105020213d466c8095084a0a041c987c7008e02a40b687e70b9e0c5463884a906d603dc1e18b05056d040604281010fca0c52084c0cb020a000c00c8b9501ce35547e6800511721ffc1318d830b66034402586d3040e3364257814302120b8c1c98363177a37a40978c2a8213041430c804b02d61b4c2b78d55172a3f3400287d518ca16bc18a84a91f0e06b47b786a30a820bcc084814b21322fdc02c40e79aaa3f3400287ff0646098c6c1861901ce12ac369820719b2046c2a3827d1072026408b8393070e0d8c5de8685049e30f208dc6d319b2039c2b78d831aaa046c04c8147828e0e4c0b6861e825f40941208f28823712ac6aa800511721ffc6c181170a2e0b8c1c983631bd240942c38cd08197000c06580410305042e02080dd0c321b4c2b78111021606dc09a856b1c5a42645ab85e306623124398410b82d604442b786190956145c11985ad0b962d5c274827d021610cc22b8134821708c408d404186ee0102070c11d1ffe06a206ec6190ada03740bb8111036e05ec2b586970ce2038206ec6190da615b40738111036e04d42b5827d21322df2065c18301ba032c50f82a51342274c19190ab020a00640018047149e042c4b4812f13fa2f9c4c2805f137602cc20a8486825f287c1528005107e1e14191890109561b4c5078c7d012a398441c814305021bb423585470f8e176c2ee8bb50fce02c411e410b81ba04140018019008e293c0658a1f054a26844e980050faa0c8c85589010c3217943698117141e31f44fe8b81130a017c8d489bb06ba31b472d81ad009e064455387c70fce1ab418385db0bba07fc31540cb81ba0a944d089d3000a1f5419190ab1202041400c86190bca000c073856d009627f401d896917ce1b8c4c282e3023a097402f83470da626ec5278a0f02da025443487c70fce032c2798407160a042c1ae83a302960c1c636806d056e07fc100862b0a8e12cc56b410b8762055409785a3052207040cc40cb815a032c0d68f8881bb059c001801901ba060a025c501009503762d9810501ba2c645bc829f204e0f24654810b054205f41578be71a8a017c1598327052a18ec1a9830506420c7c1ec856682fb2c6408280dd079232a408582a106ca04e40aecb811a89056e5ef8be307b203d209cc2a1204e098c0828047056a0a7c5bc8619039e017c0d482b3064e0c6472d81390faa20fc0ee83f3035a013c0c88c4d0f8e1f9c35685db0bba1d7a09cc263166a1fa425c826b189a0c1c21882191135042e30c84ab02da15bc2e7856b04fa2d5c6ed40dd820a011c30c80e70ada2c6481382a101520acc06e87c714ea091c7c38b81015a06b46a284f3023a013c2038b05034206742d1827d056d037608280a90566039c15086d3195215b45c08d4504ba037c0b682af10d20c641d88be90296101c0bd40a98c3215b4476837b02ee05b40678c6b0355012e0628100808f186490b8aba8033000c1e48019027235545598b951b0601cc66c80470726012c10384af043e01e618a802f82220e04017404b82723554023839305c601cc6c18b950032000c2d984d50ada057419780270d2a1754536817d115e22e444087110e1e19441b380dc808f0f2409c8cd900e6360c5ca80190006041406c832f00e21a5402385d5072a012c10384af00f2083c01e83f7046e183c61b886d10e636ec2c3887d0f3e098455e84e1062a07e40568c7901d60cf47ff81ed04fa12a42e4407999b20e540258207095e036419785d500e2103c255862d022e026401c80790faa20fc436812d062a02a421b83ed02b502a61f183e11ffe210463c810b041202a20adc37509c23b742fc412d84c2056a03cc4af0baa2b4c43e8895161e2ec4328826504ce11ac1dd801e80970364038832f19b215b40258079041e02643078095006204b43c2886d01b6310c47f80ad062a06b45b7412d812a17545698b3510fa2af432881f9087e0bcc2a3856b04fa13245ab823b0d8204b20becb0110fa1be43288547047d04e600c8003020a04e40c18a4901b2011c5d341679632359a0b0c2ab237e278209cc13903050576088856d0a8204d413e8451041a4134448413982ba2c6415540eb86ea05d41708cb901d60ebc0e481391ecd057600c8105000603640238b190267351430683a0822f15bc78740d98ce206dc274815d04f901e62b681751c1e14042e684a904fa3ffc1bb8e4480330f240018105003229246c189a113a642ac0c18a0f1b060a9459989fd0c5a0c8c025819318fa293c2ea86e50ed61bb430687c7012a2614553896904ba064469940198792000c2d9810502fa35545598b9500e633647e68263000a20fc43681450266083c03c8207095e0fdc1f9814300320cbc03886950baa2ca4011876b048607ec41883a91e8a0ae200cccd9040e12bc6aa8b95000a20fc0828133041e01cc1fb84e1015a) (ReplayFast.packedGroup 6 0x153c28e404b87ae263a01cc3c9002e041400786190032000c4768c6502da0dec01c81ed0096019436583b7045a12a423f85d10a1e0544635406582da392c30f814d1081012e01c83c900063194476801912a20194152804b134101960168b19054235145f382ae80730414001800f18ca0dec47680390c3212ac35080650206044c635858302924074729884080cb000c082800f11da319400b83c90032011c032811500d201e61528079134101a64a8808500d23552042c03903b62c645bc8d67053e32a415a8d45055e1654117883f1ade32d405883ed2382076c5bc8d67204e0a7c65482b51a8a0abc182826309b220c43b5831f100a176c2ee838d0aa5019600c81050006003c00b83c918ca12ac47680390d42011c22c861916ae0c2412d805907c612142f189510a8e064403280691632268450f8a0f12d242ac3a74069972a026443b8cd880cb359c14f8ca9055e098c3a7405fa39e3bf453789c2808301043908d6704c20aca02dc2a5064e0106390829f055e2fac1594017820a000c00b82e30da6037c020805b060203740f9805f03c60c542f480651aa9016e02081050006003c00b86d305c6037c02d805f03c60c542f48d55172a01966c183930132336413086da80bf005c0c1405b87022cfa020c1050006006400b86d305c6037c018c6e3005b2e540548fcc802f041400786190032000c369816d0b4e037c00b8cd9013235545ca854f10ee02547e68eb906ee061c41a8b91020622b4018802705fe031c37f4017820a000c00c800f0da6037c02d8017054a268450789fd12d221dc39c89d30c22061c4c2401782ce041402d86d3002e0ddc0c3809716320a846a2802d055d00c60678c6b0649005e08285a700b605b43698619008e2c645bc9027054232a415a803116ae045406f82af002e0c9c1598041005a3512020c0950962098c1c585b303be0a542ed85dd0992132c3728547083e3b9c38b8601015e06b41dc8f870f361f6c0b18f6c802f169c0b688ed06f6033c5c88c6b002e0552018c10500b618643698b19054232a4258902704c6011c15a8b790bca037c157809500621f5445c8b811a8a017c8e6825d064e0acc3429143052e077c14a8715015e06b42ed85dd099214ac0bc862b0f8e07fc3f3830c806302545698b3509963e345fc400f8032000c08280411aaa2e546c1800f05c60e4c2f380230ce200c41038595096e1b4c66c854f00f6466c34288a70cba201421f8532806301cc5598d550da63364258919b043e22b418a8835010a140475c80950131008e0398ab31aaa0cbc01386950baa29b445788a711022b3c55e8de30ca2321476b8245088e14a41c4817f0a5d003e02080731b062e545598d55001e0c0c00c8003020a00c41038595096e0f2466c854f0046083c1fb913d04be1e9441f8843012a0f54438809901c20e543078cf700c9008e6aa8cd90a9e360c1038595172a008c04c8095176204244188671100a20040b68e4301ee01a2011c62d0956081c25b80731b062e540148f0f02ea03841bb814d00d20cbc01386950d3e17543588f13004501a61bb862d0ce244c403485e307c60f840554023824e0c4c17081f9062a0984011409d90421c3a018c003008201cc6c18b951aaa003c00c85b3020a016c10783c919b2153c0808099012a3ae4418883710762a8c402874d103e1e2c08486710b4e05b40c38377013a173c1ca80530c1e00c406d80ad02aa03dc0838e431d8201642cb843f08f2032c1a283ed07a20432084cd551d7220c454d84b100e62acc19780270d2a17545ea876b0ca20ccc19a8265070504061bb809681cf2ccc4ea40dd819e3702020c183001e000c08280411492061c5d340cb8e7e00c40d98e130bed02e656981851d7102761bb816d095214247ff8493075e210417f40978b4e05b428080c51c1e17340aa84a902620eda020c09d0006003c00c810516320aac06e810500b60a7c2ca82ab0266047440080e104ba3ffc5ab8173076a0ec416f835d0639003e00c80030b6601046aa8ab3172a360c0398fcd04c6001419187d50ffe22e404b82e307260514615836308123364349839b004a088400782070f8613d412980850bdd025e0208fcd1aaa2e54002883f00e6360c00c8003020a025c107813f02da355400287d504c601cc6c185a70da602a42808e0f018a02e42e684a904ba1bd41db409782da3f346aa8b95000a1f54191826300e60414369805b19b2081c2a78839013200a4787851b00a605440a983951a420c541708903075e04ec14840418306006400181050082292415289a113a642ac1918bef054a292425586d300b6283c50f854f10721b944b4860d0a2e095c4c240418082059a02dc16d15b501060018019020a2c64155805b0da62c64155816d095618b406580410a8e025c06ec671100204ca020c16d0956032c15580291706173c02081530ce209ec09940cb8b4e13f42e840b9872a00f46908e23062902a666c80b91aa9025e8138263054a0a7c2ca8ca90556010415a85170baa0462020c041054a01e64e9804b92d221dc507404183b601041318b1916f20aac14f82af19520cac15a8595012a175474d86ed0eda3f141fd8321063e21340e8847080832c6481340198006041400c80cb1aaa2acc5ca8d8300960374020810b040e0e4c04c873b00f1012e0658d83172a)))) (q (q (ReplayFast.packedGroup 6 0xccc3698090801b000c004800100ce005c006829f0566006426e82aa803313bc25b827709320ad444a87d516660a8409280f91a8a04b4157400d802e000426e8017000600240008067093213bc1e480190052003450b8a07136625844be854f04c2025405987390e9e07540ec88fa801b076c01685d5006200cc1308aeb001a1e544b9809515b2153c5ef4033929e3c7c4b6403195d625d2016c9631e3e25fa014c02912fa03e45c089f4805303e402486e480330f2400b800300120004033849909de04940cd81a5003200a412889be80533ed401484b713da41244ac4029912a1f5441f86e50c1627b44d386dd12a9005e00180090002019c24c84ef0792076c00b829f19520acc15a8d6104c215242c48e6f055e00a479882aa80530a7c2c485d515d6313c6a280630749005e001800100ce13bc08280170d36318c68c83ed0dc60d040c7834b004b140c659401780060f2400480250dca005c58d81f4804b00042778499004a0a6c0148b6d0a9e1b8c3968351031e1baa014c6e30e5a0d241a0834b06a2063c4ae85d5096e2f22012cb1b146500664e68a0901d2366200bcb1b1461003e6aa86ff114e1f9c45788811f9a0c5455980730baa378c3198385097e12f41b4842704020c2c298865680130e2c0008067093213bc14682bd0792000c0ed80091aaa081c0c4832f004e3f3466c80050646153c41f886310721bfc45688a7170a233c41a876d100a161c6588be30baa14d46788cb3077e10445b885b68013000473f80010792019c00482ab15d63cf46a24009a33e0022006c96115d6252a004c37d09320af427786e30dca1cb41a4834b0c1a280c4bc887704ba377c4ae400388460006012800100060a946c189e9182e26ea001c001004a0f2400b8019000635545ca839319b2081c2f48da08007060c000c0250032005c1e481db001e041400082a51b06268450f8a0f1376153c001822312d21a1c4fe80b308961ce441d84e10f16106413c40038002268400c80170792076c01289bb141e360c50f802d0606041400786190bca000c0708103130a293c00485871e1e2f3a004c985054a09846c181430a9e2404004883f19e232cc5c080b507da27f4255820507a62f8c7e488310bba20141e040098a9e0984422884923ae0032000c0250792005c00c8001001235545ca809919b2081c5a2831480131b8c02087210e1a359c14f8ca9055e0acc13080b3012a1d4c75e8e7d0a9a20fc5698b35060a0e5c04983bd03b2107c01a4001805a0c0c0128019002e0f240ed800f0bca000c08280e1020600246aa8ab3172a3364103831500e20e5419782610a9e1654000814300d600343ea883f117223cc1f98e010052177404d8cbd06de1c52014c54f0eda3f2442688ad07b214d437f80ff06661312006c54f160209ac00683330dfd00066aa8261040e1654014854f156603441c5820f1e1e00043d987d5107e22e401885db0bba00cc38a829916761a3c04d40338bba176c10385951aaa0d74385836f00661114299814d109e201c44088b10caa1bfc0fc922e8067026c0408388806335542a78ab30eda1e5442688ad15b2074429986ff088e0cd419982c300a20aec3e28879101e1d5430983db006613341ff8e1e8003153c1308ad31602211413588490dfe07442998335066603d4000838c8053153c71a80550c96302a004c1db020a18642f28b1916f2359c14f8ca90566351415a800917020a82004c59504c2103c25585170052151c08c806b0bb6177438e8009107e205c65a83c507da06bc102884d07a63f6a016c0250792005c00c802d00620b8c6c48da30dc635545ca839319b23684103402d805a01e47da86e30e42016a018c1050006003c02380251f6a006400b83c903b618640188039054a360c4d08a1f141e26144e98a4f0646153c0028d87028620fc0478b8113fa12ac787858719660fb410283d317c63f24418883b0bb620143e881d1050d00e67da81db0072012c6aa8ab3172a083c1ca8fcd19b2081c18a832f06460dac2a78595081a396c0a188350f9633847a2828680972c640ae82a080733ed40ed84ab1e1e145c01485870a8e00e46aa8ab3172a3f3466c831500e20cbc191800506d61bfc20688b906c2229c67087150bba1f9c402822a80733ed40ed8b1916f2359c813829f1952351419382b3056a08bc03581190faa22e42ed85dd1f0e2cec3bf4031820a000c0078047004a3ed400c80170792076c30c807f035246a418c835d00620a944d08a1f141e26ec4e98a4f13fa153c00287d518da06b4027819104fe1f1c3e787e70d5a2b646a081fb02b500c6082825d0c320bd406a91a906ba06a418c807f039e011c7da81db0bca00e40188d5515662e541078fcd19b2081c18a80c1065e00142a78e5b0faa20fc45c83611f0e380438a85dd049618aa018c10500fe1c840188ca8807346a41ae8105008e1b8c6aa8cd9040e01c404340318272359a012c3c9002e003c00c803905c6009402580310702072c6d1404b8dc6081a018c031054a08e46c14031820a33bc6aa8b950726179c66c8207233601ec45686850732147c68c402580720b8c1e480190062005c1e4803905c6368c007801900d2012c0958951004a2c64032402585de009414f406985ca07aa032c39319b2081c1b18da080970b8c45c8b01009601946778d5480cb) (q (ReplayFast.packedGroup 6 0xb1445680990372081c25b876c801b00040098003055a4832001c00100260ab40068017172a000c04c82c9058a0e543f183928007000c00b820700e6360c5ca8d55001a0004009828d055a034400784d305c60e4c1ca801f0a36083c1fb86d319b212bc39e8021065e009c2ea8a99115a229c43785ed159e2ca413281bb1dad008666c84af041e1cf41fb828d0ce2008441f88b90302138401780ad1f9a30ac3428693054e071437381bf00d900865598d55000a0c5c0178fcc801f000c00b820700e6360c5ca8d55001a16cc0008013055a003c0798021041e00f40118cd9004a00a40028fcd018603aa014c4af0c1e0fdc40d883f10da37c41f987090bee06cc0eb85d2804b000c00b820700020ab4009800d003e003c010803d00463364257807301e6083c30783f71b062e546aa8025065e009c34a85d517b236ec43682751151009666c84af07ee000400982ad001e05d45ca8025107e37c42708587015a240c64c837b02a900965598d55000a0c5c06c8fcc8047143415140218002004c156800d1f963c3a00fc515002f003400b8001055a004c05f87e30469005e00b89a11ace1c840018999001a000400f8ced0a361a9200fc0171342359c3908999001a000400791c301e5005e006800100c2056400982ad0fc5003e000807500250036001800100260ca40068d55172a360c0398cb1040e003c04c82c9058a0e541c985150da6336404a855917be2d344188fcd159e07f4672832e801f000c0068d55001e005c1c985e70da601f200bc00118ca004a007c515001b0ca400689990d4a0004001800d1332003c19489a1132e08d431786d3132226544458d6711a2022c1c58229071e09642ac86df066e19941cc88990bd6136a007c3290d4a0ca44d08997132a0004045838b0da6103c4c8888b1ace234400082ad0452263c39e85590dbe0cdc3068835073225ac0108bdf09be136c6fb8465011202b42f5888d0b750036001800101160ca4166800d003e25644ae896912c2005c2c78001059a2324157800f023e0ba445d88b907322c046618b7f014e0aec01186d3095e0962011cd1d04de136a007c40f0b1e000416688c9055e0184317825d0716004c33886d304b206342ac829d23a60a140078554803f00040098c6501150036000806101160ca400980ed001a117489b400d86524462001c0010026000c0068b95038e2e540008013055a086c04c82c90fc60e52006c00100060034009821b11da08d200bcaef12a900360d88012800700040098003172a003404c82c9058a0e541c9834f000632c4194801f001a005c6aa854b172a026429288ad106a348c27b401780020ab40098b9501320b241ca82c5072609743178cb11aaa0d3c2aa86d319b21564021819103ee005c01d400d803e000c0398d83172a355419480010026003401283930bce008c369803e804b03446588d55051a0e2c76a8fcd1d3e37b400281cf06da22e416a8f7506e21f7a006ccb11b06355419482ad001a33642ac806f072600fc013869515520d74697401f80061452006c59f1a71000e194800100260a34045838b001a000c012802911a226846b38995133225341d6858b066e2bbc41a86d304b203f42588eb90a66131c06b808d08be0eec00f85b907b6176443088090252043a014c0250002022c001800d07160ca4166896912ba0abc4b088c90b16152c369825901722bbc43188b923a60132012c0010026003400186d3004a03342cf8f96804b0004009808b046a005e00b80cf0b3e13ca00bc40106f63da2007c0051172218c026400d932e000c1949136800700040458013055a01ba000c00100ce13bc0828003001a0e4c007869b1a320fb400b8019040e35542a18cb0802f003c8198000801f00346aa80030bce000424c8027065e019c0c484ef020a01cc2ea800f040e12dc3b588a70da6002a007c001001a355400185e707261264013832f00ce06242778017033640bc7e68315001e00141af854f0faa2f0c8ef8cd8802f000424c800d065e01cc2ea8d550006179c033818909de041417d870109ed003600680170002006634d916d2069005e00b8001001a000c033849909de041400c82b1053e0ad413b82ab096e175444a8b330ed61f5415087c70da632a457586e31a8a16a401282af02ca2e841c88358804b1b4c31684ab0a2e00dc46285c9087a05c41db4019802e000c0008067093213bc1e481db0032058401482bd0dc61cbc29c837313ae27644d289530baa38c200cc017001a000c012851b00321b8a012c6e30e5e0d54575896e80331cbc0738354802f000400685a515be0004033800300320ac40068ac5204e0c6c13b8499056a16942778105055617540128ca909621ab43768b330f8e0254150827f055e18b470b88c50322014c0b88016804b0004896800c803300040068ac50006019c2778019004a00a6371872f13ae26f443b8952804b44b40004019800200342d285011f51005e5ab8c8b00b10036001800985f61b8a001c00100ce04140048003001a081c18a801709ba13bc25b8499065e062403988950faa006404c8271025a083c0928394803301cc24c832f09de03e4107839f034a0e5200bc2071aaa13bc31c80170d36318c68c8fcd07da009200bc4ef1aaa32c42a58207096e1264013832f031201cc2ea876d109a22b41d386ff0886) (ReplayFast.packedGroup 6 0x400780050dae103c17180d1051a3ce450288f10dbe048c50a883f1172290c0ed80f1027a165424b824d00761d0a007c26d000a0b8c0078005227d003e000800f000a0b8c16d8018801f001400782e3227d003e007801b800a0b8c00cc6df002f00041788c731661003e0078015800a45e2007c001000a1b5c31b8f390052281450a905714860b8c00787d305c6229c5678a2f1e0e079a007c00302220c44000800306320d0c2538003022219d400d81690d6204d42a386850b0e2f6a002c0010daa09b40008003002a068c002800f043a005c1738bab156100560008003067609740de4005800a089c007c00118ca00aa002c00100060bb419d8ae70796000412e833b14e20de4884400380021b540078005000600fa008c2fb0dbd000e00086d5001e000c002912e8007003c156919100050016006800f000a00c4006826d0006467c0008005001e00440158033043a326a008c00306fa003c1568268800b000436a800f002200148524011800202940018021034a1b54598835b0dbd00160008b4f00070004007801500061b5489740038002000c00a800f17a200ac55880230e421b7c36a821c800700040018015000a003c156862304ba004400c91ff003e1c8400e82f70d7600d436b848302da07b4725401d800200340da8025100231dc00583191b2e120c34286fb006e009a00cc00104ba188c05286d723522b9c6cb84a92242054c2d74011801a003c00a90a5002a000c002800d005e09b4194825d001e0ab400584c300320044521801d0d0a00e41ae8c1f063245444538acf00ba272201cd0571551007600e800504ba188c23e401d800200140068003005e09b400782ad0016130c00c80110652188c6cb80390596050436382932122022407185ff075e15741f6835d02a6052c15b801d13fe0114521403984ba12b435a40198002097400c8bb7014205bc1a6814f01dd00de46f805e805f000400680150056003c00a90a48007000400a800f055a000c5e8802b007a00bc0ba850103d100be00086d50002003c00a800306522f440158acc8047351415f82b280070054001800f001a429200fc2b305820aba001c005001a005400782ad003e0ca40058a43018a003c1568023001a000c1364023a0de0002001c001001a0974052862302be000c203923109e61a142c3859f110a027450140038002027c85880f70296168c60f80030632229c3f381371391005600086d5001e0ab40028c73199d00160008005002a1b54897800e802b0014171802f0002001400780150daa00fa00ac001002a001416d800d166200da00ac005001e008c00a82b1059e351200ac00f000a008c05b82e3002a3fe400586df00720b3c30689e0807325bc4bc8f0712e50056000800f000e2ecc8f1801502a63b6a011c001004600040028041001600e2020c001000a1b54007803716623ce401fc9df05a2257a01cc0390daa0b8c8c188ad114e0e645678a4305fa00ec5188a07142e3c1c4f0403b8bd6166a01cc005006f0b8c36f401786521b7a002c017000a003491d403192f60b4c4af40058002003c36a8005214a000400286d5005600c201ac0011b2e42da018cb31247100164768004805f0034303402d930a0b4c4b4401fa352054c000841b15cd0016000800506521b540188034800b0014006802e800b000436a8a4300020014016801f0daa00dc194838b001e28bc090854b001623c419b8a1512be20d41cc88f301a63ae4502403780020ca401b401f80021b5401780010daa28bc00086d51486000436a83292232000401683290daa00e400782ad00160e3c31b801f142a00fc00d803a807f163c1948041115a229c458883507322b3c433889914fe156416e403b80ae19d40518210803f000431b802d0daa0ca401c800f055a002c1c7825d1b2e007c02088a711622b3c433803f160a0d5c072849b06f600ec1d5403f80160974194803f0a8e0cb41498131028204d42c380fa8083415c3e9403f8652000405e82f30292161c7c5401f801600fc22880010146007a01fc001007e02f40a4861a807f0a4c0988fcb026900ee0ab85bd0b7e163c8854039800200de0529118806725e415f89ae805b00b4019803580020ca41f5403380021b540168329006300ac88c402f8652181a016c001019e186a011c6d504d9003e00780168043137421740198d2e4732007c00f0042006401140298002070c16c89d0804f05b42b7861e804b42dc0004023801a2f1a010c00907964624007401f8192186a007c00f002f0034136400f801a373c3728ff7001e2cc40928013963628ba007c28f001b1b54000400b8dae0002002c2730001000e64786f90a9e280a000c0010026000c2f280050766002c5ca839300ee134c16286850d2e1a6c1ca850b0132009c6c190010702177c7e6400b8002001400981cd0005001600280010006004c80d80f3172a0b2405d40058002000c009901b18ca08d2001c0010026000c277849900ce0af4002800d076605642bc85e7065e009c7e685d5205e081c25b86ad114e36ac00540058002004c0018499057a019c277800f001a022c1d9857909a60e4c2f382fb031232c41978fcd072a0b142ea8005013220fc00b820f1dc6081c0dc870119b1005e17d8f390329003e0018067093213bc000801301da4174006808b07660e4c17d84630312))) (q (ReplayFast.packedGroup 3 0x14001901d18f2006c04181a70031003e002800f0006004c24c82bd219d004e007800500261c8401686e48027181c007c00b2472004c001800f093248e2009c003000a005c009801f06f2020c010801d0032005424c8212800311dc00040219d16000200fca7100010076835800080370b5c00040198516000200bc33b000100560cf800080270bac0004005801a0014001819b000a126400182bd0031003e15e9178800b0034002800f05c6004c52d86e280270004001838120d1003e136800505c6003c00286df002e44fa007c00f00020b6c00a400f801e00148978012801f006c0078019800a277c0f28a2e801f) (q (ReplayFast.packedGroup 2 0x4400180170025005600386e280232f44371400f801a00040028003001e318c0cd849905f60af475a400f80220b8c4ef8b69001d004600080031de22f1c00290a4801f00144af4001801a09b400080111b9d00060078ff70006005c1bb80008023001401f400f801a09b491c800f0006066c63180108027) (ReplayFast.packedGroup 1 0x1a1454006826d001a003c00080050006002c631819b000e0022005c00f000a290c3908015001e002c0028a430e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h79 h120 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,Z4114,Z1022,Z1022⟩,Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u58 58),(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3937,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1427,Z2256,(R u122 Z3201 122)⟩,⟨⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u79 Z1572 79),Z2371,Z3428⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3658,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1820 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,Z1356,(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨⟨(R u6 Z648 6),Z3969,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1487,Z2272,Z3265⟩,⟨⟨Z884,Z4062,Z884,Z884⟩,Z1615,Z2411,Z3488⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3719,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1120 7),(R Z4151 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1855,Z2703⟩,⟨⟨Z504,Z3886,Z504,Z504⟩,Z1385,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u79 (R u71 Z714 71) 79),Z4003,(R u79 (R u71 Z714 71) 79),(R u79 (R u71 Z714 71) 79)⟩,Z1511,(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨⟨Z928,Z4079,Z928,Z928⟩,(R u1 Z1653 1),Z2472,Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3758,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1220 57),(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨Z560,Z3917,Z560,Z560⟩,Z1407,(R (R Z2194 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u188 188)⟩,⟨⟨(R Z761 u15 15),Z4026,(R Z761 u15 15),(R Z761 u15 15)⟩,Z1536,Z2346,Z3378⟩,⟨⟨Z976,Z4096,Z976,Z976⟩,Z1722,(R u122 Z2584 122),Z3582⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R (R Z1794 u67 67) u103 103),Z2647⟩,⟨⟨Z421,Z3816,Z421,Z421⟩,Z1312,(R u7 Z1965 7),Z2818⟩,⟨⟨(R u79 Z610 79),Z3945,(R u79 Z610 79),(R u79 Z610 79)⟩,(R Z1451 u61 61),Z2260,Z3219⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u87 87),Z2383,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2683⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,(R Z1373 u123 123),(R u120 Z2051 120),(R u120 Z2892 120)⟩,⟨⟨Z656,Z3979,Z656,Z656⟩,Z1492,Z2278,Z3271⟩,⟨⟨Z896,Z4066,Z896,Z896⟩,Z1630,(R u79 Z2418 79),Z3498⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3733,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1127 7),Z4157,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2710⟩,⟨⟨(R u79 Z512 79),Z3903,(R u79 Z512 79),(R u79 Z512 79)⟩,Z1389,(R (R Z2140 u44 44) u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u79 (R u71 Z723 71) 79),Z4013,(R u79 (R u71 Z723 71) 79),(R u79 (R u71 Z723 71) 79)⟩,Z1517,Z2330,Z3331⟩,⟨⟨(R (R Z947 u67 67) u87 87),(R Z4083 u50 50),(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,Z1661,(R Z2482 u128 128),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3763,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),(R u6 Z1921 6),Z2761⟩,⟨⟨Z570,Z3921,Z570,Z570⟩,Z1411,Z2214,(R (R (R Z3078 u44 44) u58 58) u188 188)⟩,⟨⟨(R u79 Z771 79),Z4031,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1545,Z2356,Z3385⟩,⟨⟨Z983,Z4101,Z983,Z983⟩,Z1741,Z2597,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1051 u69 69) u87 87),Z4123,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1800,Z2667⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,Z1328,(R u7 Z1973 7),Z2823⟩,⟨⟨(R u79 Z622 79),Z3953,(R u79 Z622 79),(R u79 Z622 79)⟩,(R (R Z1477 u89 89) u125 125),Z2264,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z845,Z4053,Z845,Z845⟩,Z1591,Z2390,Z3445⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,Z2689⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,Z1377,(R u57 Z2070 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u70 Z668 70),Z3987,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2294,Z3280⟩,⟨⟨Z903,(R Z4070 u50 50),Z903,Z903⟩,(R Z1637 u128 128),(R u79 Z2427 79),Z3508⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3739,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1168,Z4165,Z1168,Z1168⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,Z1394,(R u122 Z2160 122),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u79 (R u71 Z730 71) 79),Z4018,(R u79 (R u71 Z730 71) 79),(R u79 (R u71 Z730 71) 79)⟩,Z1522,Z2336,Z3339⟩,⟨⟨Z952,Z4088,Z952,Z952⟩,(R (R Z1687 u105 105) u113 113),(R Z2486 u128 128),Z3570⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3789,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R u120 Z2780 120)⟩,⟨⟨Z577,(R Z3925 u50 50),Z577,Z577⟩,Z1415,(R Z2221 u123 123),Z3172⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,(R Z1555 u15 15),Z2360,Z3412⟩,⟨⟨Z1000,Z4105,Z1000,Z1000⟩,Z1749,(R Z2615 u59 59),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3652,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1063 6),Z4127,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1809,(R u120 Z2674 120)⟩,⟨⟨Z442,Z3839,Z442,Z442⟩,(R Z1345 u59 59),(R u7 Z1978 7),(R u120 Z2834 120)⟩,⟨⟨(R u6 Z638 6),Z3961,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2268,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z872,Z4057,Z872,Z872⟩,Z1603,Z2399,Z3470⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3713,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2693⟩,⟨⟨(R Z496 u15 15),Z3882,(R Z496 u15 15),(R Z496 u15 15)⟩,Z1381,(R u57 Z2078 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u70 Z676 70),Z3995,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1505,(R Z2302 u61 61),Z3318⟩,⟨⟨Z916,Z4075,Z916,Z916⟩,(R u1 Z1644 1),(R Z2458 u44 44),Z3515⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3752,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R u120 Z1202 120),(R (R Z1904 u69 69) u103 103),(R Z2726 u61 61)⟩,⟨⟨(R Z550 u44 44),Z3911,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1403,Z2183,(R u122 Z2998 122)⟩,⟨⟨Z752,Z4022,Z752,Z752⟩,Z1532,Z2341,Z3372⟩,⟨⟨Z967,Z4092,Z967,Z967⟩,Z1704,(R u57 Z2503 57),Z3577⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3799,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1274,(R u70 Z1944 70),(R u120 Z2790 120)⟩,⟨⟨Z586,Z3933,Z586,Z586⟩,Z1420,Z2252,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1564,Z2366,Z3422⟩,⟨⟨Z1004,Z4110,Z1004,Z1004⟩,Z1760,(R Z2620 u59 59),Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1025 u5 5),Z4115,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1775,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u58 58),(R u70 Z1951 70),Z2804⟩,⟨⟨(R (R Z606 u5 5) u15 15),Z3938,(R (R Z606 u5 5) u15 15),(R (R Z606 u5 5) u15 15)⟩,Z1428,Z2257,(R u122 Z3202 122)⟩,⟨⟨(R u1 Z809 1),Z4046,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1573,Z2380,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3661,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1076 6),(R Z4133 u50 50),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1821 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R (R Z1370 u89 89) u123 123),(R Z2035 u56 56),(R u120 Z2888 120)⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2273,Z3267⟩,⟨⟨Z886,Z4063,Z886,Z886⟩,Z1618,(R u79 Z2412 79),Z3491⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3721,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1122 7),(R Z4152 u50 50),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,Z2704⟩,⟨⟨(R u79 Z506 79),Z3888,(R u79 Z506 79),(R u79 Z506 79)⟩,Z1386,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u79 (R u71 Z717 71) 79),Z4005,(R u79 (R u71 Z717 71) 79),(R u79 (R u71 Z717 71) 79)⟩,Z1512,(R (R Z2327 u105 105) u125 125),Z3325⟩,⟨⟨Z933,Z4080,Z933,Z933⟩,(R u1 Z1655 1),Z2474,Z3545⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z3759,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,(R u57 Z1223 57),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z564,Z3918,Z564,Z564⟩,Z1408,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R Z763 u15 15),Z4027,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1538,Z2348,Z3380⟩,⟨⟨Z977,Z4097,Z977,Z977⟩,Z1731,(R Z2590 u113 113),Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,(R (R Z1795 u67 67) u103 103),Z2655⟩,⟨⟨Z424,Z3817,Z424,Z424⟩,(R Z1316 u89 89),(R u7 Z1967 7),Z2819⟩,⟨⟨Z616,Z3947,Z616,Z616⟩,(R Z1453 u61 61),Z2261,Z3220⟩,⟨⟨(R u65 Z824 65),Z4050,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2385,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R u120 Z2684 120)⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,(R (R Z1374 u89 89) u123 123),(R u120 Z2054 120),(R u120 Z2895 120)⟩,⟨⟨(R u70 Z661 70),Z3981,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,Z2280,Z3274⟩,⟨⟨Z897,Z4067,Z897,Z897⟩,Z1634,Z2420,Z3500⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3735,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2712⟩,⟨⟨(R u79 Z513 79),Z3904,(R u79 Z513 79),(R u79 Z513 79)⟩,Z1390,(R (R Z2141 u44 44) u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u79 (R u71 Z726 71) 79),Z4015,(R u79 (R u71 Z726 71) 79),(R u79 (R u71 Z726 71) 79)⟩,Z1518,Z2332,Z3333⟩,⟨⟨(R (R Z949 u67 67) u87 87),Z4084,(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,(R u65 Z1670 65),Z2483,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3784,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),(R u6 Z1923 6),Z2762⟩,⟨⟨Z574,Z3922,Z574,Z574⟩,Z1412,(R (R Z2217 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨(R u79 Z772 79),Z4032,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1547,Z2357,Z3386⟩,⟨⟨Z988,Z4102,Z988,Z988⟩,Z1744,Z2600,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1053 u69 69) u87 87),Z4124,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1802,(R (R Z2668 u50 50) u56 56)⟩,⟨⟨Z434,Z3833,Z434,Z434⟩,Z1330,(R u7 Z1974 7),Z2824⟩,⟨⟨Z625,Z3955,Z625,Z625⟩,(R Z1478 u125 125),Z2265,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z847,Z4054,Z847,Z847⟩,Z1593,Z2393,Z3446⟩⟩,⟨⟨⟨Z163,Z3708,Z163,Z163⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,(R u120 Z2690 120)⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1378,(R u57 Z2072 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u70 Z670 70),Z3989,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R Z2297 u61 61),Z3283⟩,⟨⟨Z905,Z4071,Z905,Z905⟩,(R Z1638 u128 128),Z2435,Z3509⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3743,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1186 u56 56),Z4166,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z530,Z3908,Z530,Z530⟩,Z1395,(R u122 Z2162 122),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u79 (R u71 Z732 71) 79),Z4019,(R u79 (R u71 Z732 71) 79),(R u79 (R u71 Z732 71) 79)⟩,Z1523,Z2337,Z3341⟩,⟨⟨Z953,Z4089,Z953,Z953⟩,Z1693,(R Z2487 u128 128),Z3572⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3791,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,(R u70 Z1938 70),(R u120 Z2781 120)⟩,⟨⟨Z578,(R Z3926 u50 50),Z578,Z578⟩,Z1417,(R (R Z2222 u105 105) u123 123),Z3173⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,(R Z1558 u15 15),Z2362,Z3413⟩,⟨⟨Z1001,(R Z4106 u50 50),Z1001,Z1001⟩,Z1751,(R Z2616 u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3653,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1811,Z2676⟩,⟨⟨Z443,Z3840,Z443,Z443⟩,(R Z1346 u59 59),Z2011,(R u120 Z2837 120)⟩,⟨⟨(R u6 Z641 6),Z3963,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1482,Z2269,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,Z1609,(R Z2404 u15 15),Z3471⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3715,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1105,(R Z4147 u50 50),Z1105,Z1105⟩,Z1850,Z2697⟩,⟨⟨(R Z500 u15 15),Z3883,(R Z500 u15 15),(R Z500 u15 15)⟩,Z1382,(R u57 Z2080 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1508,Z2311,Z3319⟩,⟨⟨Z919,Z4076,Z919,Z919⟩,(R u1 Z1647 1),Z2459,Z3517⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3754,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u120 Z1204 120),Z1905,Z2742⟩,⟨⟨(R Z551 u44 44),Z3913,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1404,(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨Z755,Z4023,Z755,Z755⟩,Z1533,Z2342,Z3373⟩,⟨⟨Z972,Z4093,Z972,Z972⟩,(R Z1716 u50 50),(R u57 Z2505 57),Z3578⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3801,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1275,(R u70 Z1946 70),(R u120 Z2791 120)⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,Z1421,Z2253,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u1 Z798 1),(R Z4041 u50 50),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u79 Z1566 79),Z2367,Z3424⟩,⟨⟨Z1013,Z4111,Z1013,Z1013⟩,Z1763,Z2630,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),(R Z4116 u50 50),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3811,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u58 58),Z1952,Z2806⟩,⟨⟨(R u79 Z607 79),Z3939,(R u79 Z607 79),(R u79 Z607 79)⟩,Z1433,Z2258,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u79 Z1576 79),Z2381,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3663,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1823 u44 44),Z2681⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R (R Z1371 u89 89) u123 123),Z2048,(R u120 Z2889 120)⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2275,Z3268⟩,⟨⟨Z892,Z4064,Z892,Z892⟩,Z1624,Z2414,Z3493⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3722,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1124 7),Z4155,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,Z2706⟩,⟨⟨(R u79 Z507 79),Z3895,(R u79 Z507 79),(R u79 Z507 79)⟩,Z1387,Z2135,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u79 (R u71 Z720 71) 79),Z4009,(R u79 (R u71 Z720 71) 79),(R u79 (R u71 Z720 71) 79)⟩,Z1513,(R (R Z2328 u105 105) u125 125),Z3327⟩,⟨⟨Z939,Z4081,Z939,Z939⟩,(R u1 Z1656 1),Z2476,Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z568,Z3919,Z568,Z568⟩,Z1409,(R Z2196 u59 59),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u79 Z766 79),Z4029,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1541,Z2351,Z3382⟩,⟨⟨Z978,Z4099,Z978,Z978⟩,Z1733,Z2594,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,(R (R Z1798 u67 67) u103 103),Z2656⟩,⟨⟨Z425,Z3823,Z425,Z425⟩,Z1322,(R u7 Z1968 7),Z2820⟩,⟨⟨(R u79 Z618 79),Z3949,(R u79 Z618 79),(R u79 Z618 79)⟩,(R Z1454 u61 61),Z2262,Z3221⟩,⟨⟨(R u65 Z830 65),Z4051,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1588,Z2387,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,(R u120 Z2685 120)⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,Z1375,(R (R Z2059 u72 72) u103 103),(R u120 Z2897 120)⟩,⟨⟨(R u70 Z664 70),Z3983,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2283,Z3276⟩,⟨⟨Z898,Z4068,Z898,Z898⟩,(R Z1635 u128 128),(R u79 Z2421 79),Z3501⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3737,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,Z2713⟩,⟨⟨Z516,Z3905,Z516,Z516⟩,Z1391,(R Z2142 u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u79 (R u71 Z727 71) 79),Z4016,(R u79 (R u71 Z727 71) 79),(R u79 (R u71 Z727 71) 79)⟩,Z1519,Z2334,Z3335⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z4085,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,(R u65 Z1673 65),(R Z2484 u128 128),Z3568⟩⟩,⟨⟨⟨Z368,Z3786,Z368,Z368⟩,(R u57 Z1232 57),(R u6 Z1924 6),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z575,Z3923,Z575,Z575⟩,Z1413,(R (R Z2219 u105 105) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u79 Z775 79),Z4033,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1549,Z2358,Z3388⟩,⟨⟨Z994,Z4103,Z994,Z994⟩,Z1746,Z2604,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1054 u69 69) u87 87),(R Z4125 u50 50),(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1803,(R (R Z2670 u50 50) u56 56)⟩,⟨⟨Z437,Z3835,Z437,Z437⟩,Z1334,(R u7 Z1976 7),(R Z2829 u56 56)⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2266,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z856,Z4055,Z856,Z856⟩,Z1595,Z2394,Z3452⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R u120 Z2691 120)⟩,⟨⟨Z490,Z3880,Z490,Z490⟩,Z1379,(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z673 70),Z3991,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R Z2299 u61 61),(R Z3289 u56 56)⟩,⟨⟨Z907,Z4072,Z907,Z907⟩,(R Z1639 u128 128),(R Z2456 u44 44),Z3510⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3746,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1187 u56 56),Z4167,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R Z1900 u69 69) u103 103),(R Z2724 u61 61)⟩,⟨⟨Z533,Z3909,Z533,Z533⟩,Z1400,Z2170,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u79 Z735 79),Z4020,(R u79 Z735 79),(R u79 Z735 79)⟩,Z1529,Z2339,Z3353⟩,⟨⟨Z955,Z4090,Z955,Z955⟩,Z1695,(R u57 Z2499 57),Z3574⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3792,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1270,(R u70 Z1940 70),(R u120 Z2782 120)⟩,⟨⟨Z579,Z3927,Z579,Z579⟩,Z1418,Z2250,Z3174⟩,⟨⟨Z784,Z4038,Z784,Z784⟩,Z1561,Z2363,Z3415⟩,⟨⟨Z1002,Z4107,Z1002,Z1002⟩,Z1752,(R Z2618 u59 59),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3654,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1812,Z2677⟩,⟨⟨Z448,Z3841,Z448,Z448⟩,(R Z1347 u59 59),Z2016,Z2843⟩,⟨⟨(R u6 Z642 6),(R Z3965 u50 50),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1485,Z2270,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z875,Z4060,Z875,Z875⟩,Z1610,(R Z2406 u15 15),Z3472⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3716,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u7 Z1116 7),(R Z4148 u50 50),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,Z2700⟩,⟨⟨(R u79 Z501 79),Z3884,(R u79 Z501 79),(R u79 Z501 79)⟩,Z1383,(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z679 70),Z3999,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1509,(R (R Z2323 u105 105) u125 125),Z3320⟩,⟨⟨Z921,Z4077,Z921,Z921⟩,(R u1 Z1649 1),(R Z2460 u44 44),Z3521⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3756,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1207 120),(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3914,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1405,(R Z2192 u44 44),Z3070⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,Z1534,Z2343,Z3375⟩,⟨⟨Z973,Z4094,Z973,Z973⟩,Z1720,(R u57 Z2506 57),Z3579⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3803,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1281,(R u70 Z1947 70),(R u120 Z2792 120)⟩,⟨⟨Z599,Z3935,Z599,Z599⟩,Z1424,Z2254,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u1 Z802 1),Z4042,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1567,Z2368,Z3425⟩,⟨⟨Z1017,Z4112,Z1017,Z1017⟩,Z1768,Z2639,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3627,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1028 u5 5),Z4117,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3813,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1295 u58 58),(R u7 Z1962 7),Z2817⟩,⟨⟨(R u79 Z609 79),Z3943,(R u79 Z609 79),(R u79 Z609 79)⟩,(R Z1450 u61 61),Z2259,Z3211⟩,⟨⟨Z814,Z4048,Z814,Z814⟩,(R u79 Z1579 79),Z2382,Z3436⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3666,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1824 u44 44),Z2682⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R (R Z1372 u89 89) u123 123),(R u120 Z2049 120),(R u120 Z2891 120)⟩,⟨⟨(R u6 Z653 6),Z3977,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,Z2276,Z3270⟩,⟨⟨Z894,Z4065,Z894,Z894⟩,Z1627,(R u79 Z2415 79),Z3495⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3724,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1126 7),Z4156,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,Z2707⟩,⟨⟨Z510,Z3899,Z510,Z510⟩,Z1388,(R (R Z2138 u44 44) u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u79 (R u71 Z721 71) 79),Z4011,(R u79 (R u71 Z721 71) 79),(R u79 (R u71 Z721 71) 79)⟩,Z1516,Z2329,Z3328⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z4082,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,(R u1 Z1659 1),Z2479,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3762,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R u6 Z1920 6),Z2753⟩,⟨⟨Z569,Z3920,Z569,Z569⟩,Z1410,Z2205,(R (R (R Z3077 u44 44) u59 59) u188 188)⟩,⟨⟨(R u79 Z769 79),Z4030,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1543,Z2353,Z3384⟩,⟨⟨Z982,Z4100,Z982,Z982⟩,Z1736,Z2595,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,Z1799,Z2657⟩,⟨⟨Z431,Z3824,Z431,Z431⟩,Z1327,(R u7 Z1971 7),Z2821⟩,⟨⟨(R u79 Z619 79),Z3951,(R u79 Z619 79),(R u79 Z619 79)⟩,(R (R Z1476 u89 89) u125 125),Z2263,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4052,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1590,Z2388,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1095 70),(R Z4140 u50 50),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R u120 Z2686 120)⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,Z1376,(R u57 Z2067 57),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z667 70),Z3985,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2287,Z3277⟩,⟨⟨Z902,Z4069,Z902,Z902⟩,(R Z1636 u128 128),(R u79 Z2424 79),Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3738,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,Z1884,Z2719⟩,⟨⟨(R u79 Z519 79),Z3906,(R u79 Z519 79),(R u79 Z519 79)⟩,Z1393,(R (R Z2143 u44 44) u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u79 (R u71 Z729 71) 79),Z4017,(R u79 (R u71 Z729 71) 79),(R u79 (R u71 Z729 71) 79)⟩,Z1520,Z2335,Z3337⟩,⟨⟨Z951,Z4087,Z951,Z951⟩,(R u65 Z1679 65),(R Z2485 u128 128),Z3569⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3787,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),(R u6 Z1925 6),(R (R Z2779 u50 50) u56 56)⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,Z1414,(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1552,Z2359,Z3390⟩,⟨⟨Z999,Z4104,Z999,Z999⟩,Z1748,Z2607,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3651,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1057,Z4126,Z1057,Z1057⟩,Z1805,(R (R Z2673 u50 50) u56 56)⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,(R Z1344 u59 59),(R u7 Z1977 7),(R u120 Z2833 120)⟩,⟨⟨(R u6 Z635 6),Z3959,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),Z2267,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z868 u50 50),(R Z4056 u50 50),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1599,Z2396,Z3469⟩⟩,⟨⟨⟨Z187,Z3712,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,(R u120 Z2692 120)⟩,⟨⟨(R Z495 u15 15),Z3881,(R Z495 u15 15),(R Z495 u15 15)⟩,Z1380,(R u57 Z2076 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1502,(R Z2301 u61 61),Z3317⟩,⟨⟨Z913,Z4074,Z913,Z913⟩,Z1640,(R Z2457 u44 44),Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3749,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R (R Z1901 u69 69) u103 103),(R Z2725 u61 61)⟩,⟨⟨Z539,Z3910,Z539,Z539⟩,Z1402,Z2181,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1530,Z2340,Z3359⟩,⟨⟨Z959,Z4091,Z959,Z959⟩,Z1698,(R u57 Z2502 57),Z3575⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3795,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1272,(R u70 Z1941 70),(R u120 Z2783 120)⟩,⟨⟨Z580,Z3929,Z580,Z580⟩,Z1419,Z2251,Z3178⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,(R u79 Z1563 79),Z2365,Z3417⟩,⟨⟨Z1003,Z4108,Z1003,Z1003⟩,Z1754,(R Z2619 u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3656,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1815,(R u120 Z2678 120)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,(R Z1348 u59 59),Z2022,(R (R Z2858 u87 87) u103 103)⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,Z2271,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,Z1613,Z2409,Z3477⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3718,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1118 7),(R Z4150 u50 50),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2701⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,Z1384,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨Z682,(R Z4001 u50 50),Z682,Z682⟩,Z1510,(R Z2324 u105 105),Z3321⟩,⟨⟨Z926,Z4078,Z926,Z926⟩,(R u1 Z1650 1),(R Z2461 u44 44),Z3522⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3757,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z1210 u72 72) u87 87),(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z557,Z3915,Z557,Z557⟩,Z1406,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R Z760 u15 15),(R Z4025 u50 50),(R Z760 u15 15),(R Z760 u15 15)⟩,Z1535,Z2345,Z3376⟩,⟨⟨Z975,(R Z4095 u50 50),Z975,Z975⟩,Z1721,(R u122 Z2578 122),Z3581⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3805,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1291 u58 58),(R u70 Z1949 70),(R u120 Z2793 120)⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3936,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1425,Z2255,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u79 Z1570 79),Z2369,Z3427⟩,⟨⟨Z1019,Z4113,Z1019,Z1019⟩,Z1769,(R (R Z2641 u113 113) u123 123),Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
