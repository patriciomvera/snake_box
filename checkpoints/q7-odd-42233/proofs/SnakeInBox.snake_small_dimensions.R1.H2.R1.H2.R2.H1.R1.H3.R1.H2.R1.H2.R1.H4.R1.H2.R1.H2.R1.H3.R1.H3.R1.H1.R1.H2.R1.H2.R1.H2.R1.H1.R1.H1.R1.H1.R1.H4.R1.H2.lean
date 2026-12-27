import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362484822) (lf 286739) (lf 286739)) (lf 131953275011216) (lf 53332555817037) (lf 17114587327)) (node (node (lf 401425) (lf 17047289928) (lf 401425) (lf 401425)) (lf 4228259873) (lf 9445746397716005126304) (lf 3195179)) (node (lf 10404368998033204142098) (lf 7969930299079227113608) (lf 13355929156955920744490) (lf 3490145)) (node (lf 843815) (lf 14564237461) (lf 1657386792661942320) (lf 12080685108))) (node (node (node (lf 303109) (lf 16912621692) (lf 303109) (lf 303109)) (lf 12349513876) (lf 16980353229) (lf 3187075)) (node (node (lf 29138736029715) (lf 138553095848026) (lf 29138736029715) (lf 29138736029715)) (lf 111063963566275) (lf 59930162274341) (lf 3522871)) (node (lf 14832345237) (lf 6241755205) (lf 68727060930605) (lf 3539303)) (node (lf 58827831894059) (lf 122609976533143) (lf 1666395640378834994) (lf 15704563818))) (node (node (node (lf 79791760533807327459983364) (lf 102266661453876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11584834534455804051482) (lf 123710025162911) (lf 3195149)) (node (node (lf 47830836387863) (lf 131956831289446) (lf 47830836387863) (lf 47830836387863)) (lf 56630687899719) (lf 1612349146651181094) (lf 3227973)) (node (lf 14966841503) (lf 6375989319) (lf 9298240007368016167084) (lf 3539313)) (node (lf 7315365933) (lf 15101272279) (lf 136904835801273) (lf 12483354682))) (node (node (node (lf 647185) (lf 125356808634426) (lf 647185) (lf 647185)) (lf 8389107757) (lf 12986944728738600517712) (lf 3473689)) (node (lf 10330573015638421454856) (lf 40136939708425) (lf 136905372803301) (lf 3162451)) (node (lf 6644080675) (lf 62128917192781) (lf 132507192090799) (lf 3219847)) (node (lf 16040468655) (lf 136904298930329) (lf 2072701) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 15033573472) (lf 1335429) (lf 1335429)) (lf 3557187603) (lf 68725718605853) (lf 141304359002337)) (node (node (lf 1450129) (lf 126458199326806) (lf 1450129) (lf 1450129)) (lf 175926021586976) (lf 7181475939) (lf 3506479)) (node (lf 1946378261) (lf 8560262142083443753096) (lf 68727060930667) (lf 3342691)) (node (lf 127005338427555) (lf 14765719700) (lf 9445818464107210014928) (lf 13422862408))) (node (node (node (lf 1613957) (lf 102264782405656) (lf 1613957) (lf 1613957)) (lf 1396149972701069334) (lf 53332690034775) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 128657893703776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 55530505183301) (lf 13134604253569890156580) (lf 3522875)) (node (lf 4228128799) (lf 14027432133) (lf 132507057873125) (lf 3457387)) (node (lf 102816082665643) (lf 122060220711062) (lf 8389566565) (lf 16644087928))) (node (node (node (lf 368657) (lf 123157382692916) (lf 368657) (lf 368657)) (lf 4094124085) (lf 122610245099679) (lf 3326221)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 98531217785703672605851654) (lf 130857454854342) (lf 3375433)) (node (lf 6509830175) (lf 14966989007) (lf 62129856929895) (lf 3473779)) (node (lf 1433647) (lf 123709622509769) (lf 136904768684216) (lf 14362402902))) (node (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (lf 1564735) (lf 12986944727638820388896) (lf 3277083)) (node (lf 101715631349911) (lf 48933166948361) (lf 1080992019110461640) (lf 3473751)) (node (lf 11409866915) (lf 132505178579145) (lf 140203907735759) (lf 3441021)) (node (lf 16040583343) (lf 52233044189259) (lf 1711436585663037500) (lf 16912539772)))) (node (node (node (node (lf 1597575) (lf 15436226662) (lf 1597575) (lf 1597575)) (lf 1482805) (lf 15101305051) (lf 141304224751857)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 5570601027) (lf 6913024067) (lf 3473717)) (node (lf 4093911069) (lf 58829979639883) (lf 59930565189709) (lf 3457381)) (node (lf 3288637449) (lf 1761367) (lf 9445818464106941382832) (lf 14630821978))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 170428463366166) (lf 53332690001951) (lf 3416479)) (node (node (lf 10537345173) (lf 17047486560) (lf 10537345173) (lf 10537345173)) (lf 15369576645) (lf 15839592677) (lf 3440961)) (node (lf 6375858207) (lf 15906480325) (lf 139104396091621) (lf 3309935)) (node (lf 129204361715875) (lf 53332287348761) (lf 206716307144792) (lf 2080901))) (node (node (node (lf 1417361) (lf 131953475846196) (lf 1417361) (lf 1417361)) (lf 33539064504365) (lf 9371954918371161129118) (lf 3293455)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 127008023044291) (lf 1071984270166769830) (lf 3490121)) (node (lf 87046200935750735069642768) (lf 16040714439) (lf 62129856897071) (lf 3375481)) (node (lf 3154468903) (lf 136903762043033) (lf 2072763) (lf 15033491552))) (node (node (node (lf 1695879) (lf 119860189937736) (lf 1695879) (lf 1695879)) (lf 516143) (lf 141302345490649) (lf 3457315)) (node (lf 7969714099905612644488) (lf 12101424440460528091144) (lf 61030211084363) (lf 3391835)) (node (lf 3557138469) (lf 8855378520966094717072) (lf 140203773452495) (lf 3383707)) (node (lf 7583703087) (lf 50033349713947) (lf 14020088509751603462204) (lf 10201735192)))) (node (node (node (node (lf 873787397950718084) (lf 16107315312) (lf 873787397950718084) (lf 873787397950718084)) (lf 11363716799950764785684) (lf 14832853149) (lf 1157564759124410608)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 6644392003) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 6241624093) (lf 5167996997) (lf 68727060930661) (lf 3408231)) (node (lf 162730942447624) (lf 12617996333166656897046) (lf 958515) (lf 15301910628))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 16644513944) (lf 140202833862875) (lf 3547567)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 47833655337027) (lf 1892455) (lf 3547567)) (node (lf 14966595743) (lf 5436465223) (lf 139104396091565) (lf 3441009)) (node (lf 3288703013) (lf 66526963769417) (lf 25233924184) (lf 10201653272))) (node (node (node (lf 1679533) (lf 109963645616186) (lf 1679533) (lf 1679533)) (lf 68723570860061) (lf 53332690051161) (lf 3277077)) (node (node (lf 48930482233365) (lf 17047683192) (lf 48930482233365) (lf 48930482233365)) (lf 8486466154191170060422) (lf 128108608659657) (lf 3359055)) (node (lf 1008894837821505680) (lf 62127843434569) (lf 13503516619794991923246) (lf 3473785)) (node (lf 7449468967) (lf 16711885001) (lf 1925339) (lf 15436144742))) (node (node (node (lf 927837191354318982) (lf 128656283091016) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015844126878) (lf 141302345474209) (lf 3457321)) (node (lf 32437673631771) (lf 128106595147973) (lf 61030076801067) (lf 3375457)) (node (lf 319523) (lf 6107586627) (lf 1974385) (lf 1089553)) (node (lf 7583703085) (lf 12765570287405265141786) (lf 140754468831452) (lf 12483436602))))) (node (node (node (node (node (lf 548883) (lf 14630469649) (lf 548883) (lf 548883)) (lf 434227) (lf 68725987057755) (lf 1153061708313116862)) (node (node (lf 663569) (lf 119861129461846) (lf 663569) (lf 663569)) (lf 1441185969645944864) (lf 9445746397715736690848) (lf 3244331)) (node (lf 837756402579759250) (lf 8560226109437932765320) (lf 16040960235) (lf 3514795)) (node (lf 56628003266595) (lf 14832672917) (lf 1657386792527724592) (lf 12482723845))) (node (node (node (lf 565253) (lf 2080785) (lf 565253) (lf 565253)) (lf 12349513876) (lf 16980353181) (lf 3195139)) (node (node (lf 29139004465171) (lf 17047437402) (lf 29139004465171) (lf 29139004465171)) (lf 1613893) (lf 13134604257418382426180) (lf 3359035)) (node (lf 1302559) (lf 7315628109) (lf 68726792429645) (lf 3359083)) (node (lf 58827831861283) (lf 122060287959238) (lf 8389599349) (lf 16107044869))) (node (node (node (lf 684626317392527492) (lf 109963242962996) (lf 684626317392527492) (lf 684626317392527492)) (lf 11584834534455803985946) (lf 140202833862863) (lf 3244301)) (node (node (lf 5838675991) (lf 136354877866086) (lf 5838675991) (lf 5838675991)) (lf 56630687883331) (lf 1612345298024710182) (lf 3342661)) (node (lf 1318945) (lf 7449862223) (lf 9298240007368015970476) (lf 3359091)) (node (lf 90673421238059478307651620) (lf 14564384969) (lf 140754200363224) (lf 13422362631))) (node (node (node (lf 385055) (lf 126456320278586) (lf 385055) (lf 385055)) (lf 8389107741) (lf 12986944728738600517664) (lf 3490073)) (node (lf 10330573015638421438472) (lf 44535120453641) (lf 132506789388489) (lf 3359063)) (node (lf 2886000675) (lf 62128917192777) (lf 140203907735783) (lf 3375485)) (node (lf 16040452267) (lf 136903761928345) (lf 68727329366077) (lf 16643981319)))) (node (node (node (node (lf 1597573) (lf 15301640209) (lf 1597573) (lf 1597573)) (lf 483379) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 1712273) (lf 128657222615126) (lf 1712273) (lf 1712273)) (lf 175925887369248) (lf 6778806339) (lf 3375413)) (node (lf 4093878299) (lf 1663051) (lf 62129722712141) (lf 3375461)) (node (lf 95668720124038) (lf 14497120404) (lf 9445818464107210014896) (lf 14362001413))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 170428463464486) (lf 53332690034767) (lf 3293443)) (node (node (lf 10268876947) (lf 131956428636256) (lf 10268876947) (lf 10268876947)) (lf 11953832472922519257092) (lf 13134604257418382180388) (lf 3350935)) (node (lf 2080595991) (lf 14832771277) (lf 139104127639781) (lf 3309933)) (node (lf 102815948431523) (lf 1777753) (lf 8389566517) (lf 16912449541))) (node (node (node (lf 630801) (lf 125356405981236) (lf 630801) (lf 630801)) (lf 4094124077) (lf 140202699579599) (lf 3162383)) (node (node (lf 118208171548823) (lf 136355146301546) (lf 118208171548823) (lf 118208171548823)) (lf 98531217821735768159698950) (lf 130857454854310) (lf 3408201)) (node (lf 2214830105) (lf 16040730831) (lf 62129856929871) (lf 3506547)) (node (lf 3288719403) (lf 136904298930391) (lf 2089213) (lf 14630469639))) (node (node (node (lf 1695889) (lf 138550948364346) (lf 1695889) (lf 1695889)) (lf 516155) (lf 123710025212121) (lf 3178785)) (node (lf 101715631349909) (lf 48933703852041) (lf 1117024664621465800) (lf 3490135)) (node (lf 3557072931) (lf 132506252353741) (lf 140203907735727) (lf 3473789)) (node (lf 8781505959783715651750) (lf 51133398278219) (lf 1711436585662906428) (lf 2080775)))) (node (node (node (node (lf 1335443) (lf 15704342545) (lf 1335443) (lf 1335443)) (lf 33538661720085) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 5570207763) (lf 17047404630) (lf 5570207763) (lf 5570207763)) (lf 6644342851) (lf 6913024035) (lf 3506485)) (node (lf 6241394717) (lf 58829979607107) (lf 59930565189677) (lf 3506533)) (node (lf 1333091880531165192) (lf 47834326425623) (lf 9445818463007429755056) (lf 15033171973))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 136901614280857) (lf 52232909938767) (lf 3449251)) (node (node (lf 12147957909) (lf 126459138850916) (lf 12147957909) (lf 12147957909)) (lf 15369609413) (lf 15571132612) (lf 3473729)) (node (lf 10805829787) (lf 15906611405) (lf 132507057823949) (lf 3342703)) (node (lf 3288703019) (lf 66526426882121) (lf 25233924212) (lf 1187847))) (node (node (node (lf 1679505) (lf 136351522422836) (lf 1679505) (lf 1679505)) (lf 33539064504349) (lf 9371954918370892693662) (lf 3326223)) (node (node (lf 18143619768341) (lf 138554572243056) (lf 18143619768341) (lf 18143619768341)) (lf 127008023109831) (lf 130857387475110) (lf 3539273)) (node (lf 123705863954585) (lf 16040845519) (lf 61030076833871) (lf 3408249)) (node (lf 4228243499) (lf 15101272265) (lf 2089195) (lf 15301640199))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 516127) (lf 141302345490641) (lf 3375401)) (node (lf 7969822186296669536392) (lf 12101460469257547055112) (lf 61030211084331) (lf 3440987)) (node (lf 6778363941) (lf 8855446076609906966672) (lf 140203773452463) (lf 1105925)) (node (lf 7583703087) (lf 12765570287955625001034) (lf 17249050861) (lf 12080021521)))) (node (node (node (node (lf 1089541) (lf 16643981329) (lf 1089541) (lf 1089541)) (lf 11363716796102272647188) (lf 15101305037) (lf 1157564759124345056)) (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 97322144410151951708749891) (lf 1876069) (lf 3424567)) (node (lf 10537361557) (lf 7315497035) (lf 62129722662989) (lf 3424615)) (node (lf 162730942431240) (lf 12617969311018801217558) (lf 811091) (lf 15435874309))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (lf 1531963) (lf 123710025195679) (lf 3383707)) (node (node (lf 1677910035) (lf 138553766936676) (lf 1677910035) (lf 1677910035)) (lf 56629748359235) (lf 56631493189671) (lf 3424579)) (node (lf 10671579287) (lf 6376005711) (lf 139104127590605) (lf 3457393)) (node (lf 7315267629) (lf 53332287234073) (lf 141303956185305) (lf 12080021511))) (node (node (node (lf 918828892453732484) (lf 117660227125306) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094074925) (lf 53332690051153) (lf 3375385)) (node (node (lf 10330320810210796666888) (lf 17047715964) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1646665) (lf 136905372803303) (lf 3178833)) (node (lf 2617548835) (lf 62128917192783) (lf 132507192090855) (lf 3506553)) (node (lf 7449600047) (lf 14564270233) (lf 1925307) (lf 15704342535))) (node (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (lf 139650796044462) (lf 9445746397716005191888) (lf 3506473)) (node (lf 50031738724379) (lf 119311039013063) (lf 13355938164705535475786) (lf 3408225)) (node (lf 6912532515) (lf 6107586579) (lf 62129856946225) (lf 10200743941)) (node (lf 925745) (lf 14967087323) (lf 17249067247) (lf 13422362641))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630920282) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 1187977) (lf 123159664394326) (lf 1187977) (lf 1187977)) (lf 175926021685296) (lf 9445746396616225063072) (lf 3309867)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 1941613) (lf 3539297)) (node (lf 6912532515) (lf 14765719748) (lf 132507192074449) (lf 12483338298))) (node (node (node (lf 1122437) (lf 2080913) (lf 1122437) (lf 1122437)) (lf 1482900) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 55530236715075) (lf 13134604257418382426148) (lf 3391803)) (node (lf 2214846491) (lf 100344827939109294114947140) (lf 68726792429613) (lf 3391851)) (node (lf 10994520702001000833058) (lf 122060287959190) (lf 8121131109) (lf 16107217008))) (node (node (node (lf 900799099506311300) (lf 117659824472116) (lf 900799099506311300) (lf 900799099506311300)) (lf 11584825526706189451290) (lf 140202833862815) (lf 3260685)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 56630687948871) (lf 1612349146650951718) (lf 3162439)) (node (lf 2214846489) (lf 100949364644900102929465414) (lf 9298226494919463764140) (lf 3391859)) (node (lf 15906250925) (lf 16711885015) (lf 140754200363192) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 128655343566906) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570810925) (lf 12986944728738600452128) (lf 3522841)) (node (lf 88520954929301) (lf 48933703852101) (lf 136904835899593) (lf 3408215)) (node (lf 3422871587) (lf 101553310987325458780586000) (lf 132507192058063) (lf 3391869)) (node (lf 12819226791) (lf 9150593986187843141784) (lf 68726792364093) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 15302008932) (lf 1204359) (lf 1204359)) (lf 417827) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 4765294659) (lf 6778806307) (lf 3391797)) (node (lf 6241361947) (lf 50032947060803) (lf 62129722712109) (lf 3391845)) (node (lf 3288653861) (lf 14765555860) (lf 8892402629997261095088) (lf 14362386518))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 170428463464470) (lf 53332690034719) (lf 3326211)) (node (node (lf 10537312403) (lf 136354475212896) (lf 10537312403) (lf 10537312403)) (lf 11953940561512599404548) (lf 130307766132933) (lf 3375425)) (node (lf 6375596059) (lf 15906513101) (lf 130307900350669) (lf 3342701)) (node (lf 129204227498147) (lf 53332287348809) (lf 7852564533) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 126455917625396) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094124061) (lf 140202699579551) (lf 3211535)) (node (node (lf 711652314142883974) (lf 138554169589866) (lf 711652314142883974) (lf 711652314142883974)) (lf 127007486189767) (lf 1071984270166769830) (lf 3424585)) (node (lf 6509830173) (lf 13893198023) (lf 62129856929839) (lf 3539315)) (node (lf 3288719399) (lf 123709622509721) (lf 2072811) (lf 14630838362))) (node (node (node (lf 1302663) (lf 17047175226) (lf 1302663) (lf 1302663)) (lf 4228341807) (lf 141302345490653) (lf 3211553)) (node (lf 101715094446217) (lf 12101460473106039095364) (lf 1117024664621449416) (lf 3539287)) (node (lf 6778298403) (lf 132506252353737) (lf 140203773485287) (lf 3506557)) (node (lf 1450033) (lf 51133398278171) (lf 1711436585126035516) (lf 2080903)))) (node (node (node (node (lf 1597587) (lf 15704662122) (lf 1597587) (lf 1597587)) (lf 11363464594523139899412) (lf 14832853197) (lf 141304224686305)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (lf 5570617411) (lf 7181459523) (lf 3522869)) (node (lf 4093878293) (lf 12175256455500821782594) (lf 68726792478797) (lf 3539301)) (node (lf 162730942447652) (lf 12617996333166656897094) (lf 958563) (lf 15033475168))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 12416614552) (lf 52232909938719) (lf 3482023)) (node (node (lf 12147990677) (lf 128658162139236) (lf 12147990677) (lf 12147990677)) (lf 8412634141899923931268) (lf 15839568068) (lf 3506497)) (node (lf 10805829783) (lf 1695823) (lf 132507057823917) (lf 3375473)) (node (lf 3020251173) (lf 48934106505241) (lf 206716307144792) (lf 1105937))) (node (node (node (lf 1417373) (lf 138550545711156) (lf 1417373) (lf 1417373)) (lf 68723570860085) (lf 9371950412022486253726) (lf 3178773)) (node (node (lf 48929945346069) (lf 17047617648) (lf 48929945346069) (lf 48929945346069)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3342667)) (node (lf 123705863938201) (lf 1712209) (lf 61030076833839) (lf 3424633)) (node (lf 7449468971) (lf 16711950553) (lf 2089179) (lf 15301927012))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 4228341807) (lf 141302345474265) (lf 3408169)) (node (lf 7969822190145161576584) (lf 12101460473106039095304) (lf 59930565173291) (lf 3277149)) (node (lf 6778429477) (lf 6107619411) (lf 8855513644349823500462) (lf 1089543)) (node (lf 401453) (lf 12765570287955625000986) (lf 17249050845) (lf 12080783412)))) (node (node (node (node (lf 73733) (lf 16644186232) (lf 73733) (lf 73733)) (lf 11363716799950764670996) (lf 16980386013) (lf 1157564758855909600)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (lf 13356277955) (lf 59930162520101) (lf 3473719)) (node (lf 10805813397) (lf 5436448837) (lf 62129722662957) (lf 3457383)) (node (lf 1400875) (lf 12617996333166656798742) (lf 811059) (lf 15436128358))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 34638710399019) (lf 123710025162959) (lf 3178761)) (node (node (lf 47830433718291) (lf 17047519332) (lf 47830433718291) (lf 47830433718291)) (lf 47834058006599) (lf 61029808136231) (lf 3178821)) (node (lf 12819095703) (lf 7449747535) (lf 139104127590573) (lf 3482023)) (node (lf 4094009381) (lf 66526963769369) (lf 141303956185273) (lf 12080701492))) (node (node (node (lf 253969) (lf 119859250413626) (lf 253969) (lf 253969)) (lf 4094074909) (lf 53332690018385) (lf 3408153)) (node (lf 10330573015638421454868) (lf 44535120453701) (lf 132506789404873) (lf 3211601)) (node (lf 2885984291) (lf 53331750395977) (lf 140203907735787) (lf 3539321)) (node (lf 91277957943850287122169894) (lf 16711884953) (lf 1794235) (lf 15704580202))) (node (node (node (lf 139273) (lf 136352864600136) (lf 139273) (lf 139273)) (lf 139650796044446) (lf 8302034753247350751392) (lf 3522857)) (node (lf 50031738740763) (lf 128107132035271) (lf 13355938164705535475754) (lf 3440993)) (node (lf 385063) (lf 12470404365078690807826) (lf 1657386792662171728) (lf 10201636888)) (node (lf 97318457409680) (lf 999920078253801626) (lf 17249067231) (lf 13422960712))))) (node (node (node (node (node (lf 1204357) (lf 15033171985) (lf 1204357) (lf 1204357)) (lf 3557187619) (lf 68725718605901) (lf 141304359002353)) (node (node (lf 1319057) (lf 125358687682646) (lf 1319057) (lf 1319057)) (lf 175926021685280) (lf 6913040483) (lf 3457325)) (node (lf 1286173) (lf 8560262142083443769480) (lf 62129722712165) (lf 3309923)) (node (lf 6912598055) (lf 120960776175764) (lf 141303419347153) (lf 13422362629))) (node (node (node (lf 1220741) (lf 98966247473176) (lf 1220741) (lf 1220741)) (lf 4228177943) (lf 1826911) (lf 3227907)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 55530505150531) (lf 13134568224772871192612) (lf 3440955)) (node (lf 2214846487) (lf 13758980293) (lf 110016382146554406048989228) (lf 3441003)) (node (lf 10994736874783114616866) (lf 118761685827734) (lf 8121131061) (lf 16643981317))) (node (node (node (lf 237585) (lf 119858847760436) (lf 237585) (lf 237585)) (lf 104466155389082) (lf 140202699612375) (lf 3293453)) (node (node (lf 5838725143) (lf 17047535718) (lf 5838725143) (lf 5838725143)) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3342663)) (node (lf 53328528793625) (lf 14027448519) (lf 1957999) (lf 3424627)) (node (lf 129754184655018) (lf 14564384921) (lf 140754200232120) (lf 14362001415))) (node (node (node (lf 1302673) (lf 131953878499386) (lf 1302673) (lf 1302673)) (lf 68723570810909) (lf 12986944728738332016672) (lf 3162395)) (node (lf 101715094462613) (lf 44535120437257) (lf 136905372803273) (lf 3424599)) (node (lf 87650737709102135901454371) (lf 101553901283135817486237712) (lf 132507192058031) (lf 3416479)) (node (lf 16040452263) (lf 1794139) (lf 1711436585663037532) (lf 16912449543)))) (node (node (node (node (lf 1335431) (lf 15435874321) (lf 1335431) (lf 1335431)) (lf 417811) (lf 12839366271999406604316) (lf 141304358904033)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 5033730115) (lf 7181492323) (lf 3424565)) (node (lf 2214830101) (lf 58829979623499) (lf 68726792478821) (lf 3424613)) (node (lf 2617548809) (lf 120960776175764) (lf 9445818464107209818288) (lf 14630469637))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (lf 170427658059798) (lf 53332690001999) (lf 3350935)) (node (node (lf 12147925139) (lf 138553498501216) (lf 12147925139) (lf 12147925139)) (lf 15369543875) (lf 129757943210180) (lf 3408193)) (node (lf 4228112407) (lf 14832738501) (lf 130307900350637) (lf 3285391)) (node (lf 102816082649251) (lf 66526963769431) (lf 2039929) (lf 2080773))) (node (node (node (lf 1286289) (lf 128654940913716) (lf 1286289) (lf 1286289)) (lf 8389107771) (lf 8265145767599913156766) (lf 3244303)) (node (node (lf 963857191810515078) (lf 17047568490) (lf 963857191810515078) (lf 963857191810515078)) (lf 127008023060679) (lf 127558852591782) (lf 3457353)) (node (lf 6509830169) (lf 14966972615) (lf 62129856897103) (lf 3252619)) (node (lf 4228259887) (lf 136903762043081) (lf 2072795) (lf 15033171975))) (node (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 4228341791) (lf 123710025179345) (lf 3277089)) (node (lf 6789122479188201341064) (lf 99135164195684672269221896) (lf 1925227) (lf 3359067)) (node (lf 55528894275619) (lf 8265082710607389065360) (lf 131407411994799) (lf 3539325)) (node (lf 401455) (lf 52232909840411) (lf 14020088509751603462204) (lf 10200743953)))) (node (node (node (node (lf 1597603) (lf 16107044881) (lf 1597603) (lf 1597603)) (lf 11363716799950764785700) (lf 16980353243) (lf 141303956250849)) (node (node (lf 3422773267) (lf 125358956118106) (lf 3422773267) (lf 3422773267)) (lf 6644359235) (lf 7181459491) (lf 3359031)) (node (lf 6241361941) (lf 1053955576194228418) (lf 68726792478765) (lf 3359079)) (node (lf 162730271342600) (lf 103366625961301253300994070) (lf 958547) (lf 15301640197))) (node (node (node (lf 1237127) (lf 128653061865496) (lf 1237127) (lf 1237127)) (lf 16644513972) (lf 123710025195735) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 131956697071716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1630279) (lf 129757943210180) (lf 3522881)) (node (lf 12819112095) (lf 5436465227) (lf 139104396091597) (lf 3408241)) (node (lf 7315234859) (lf 66526426882073) (lf 206716307144792) (lf 10200743943))) (node (node (node (lf 1679517) (lf 17047126068) (lf 1679517) (lf 1679517)) (lf 68723570860077) (lf 1843297) (lf 3227925)) (node (node (lf 48930482233367) (lf 138555109113976) (lf 48930482233367) (lf 48930482233367)) (lf 8486430125394151096454) (lf 136904835916005) (lf 3490125)) (node (lf 725166411895472272) (lf 53331750412361) (lf 13503521126143666798638) (lf 3449251)) (node (lf 4228243495) (lf 15101272217) (lf 2089147) (lf 15435874311))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 4228341791) (lf 141302345474257) (lf 3424553)) (node (lf 7969822190145161560200) (lf 12101460473106039078920) (lf 61030076801099) (lf 3318163)) (node (lf 1368103) (lf 5839151171) (lf 9372026984762365821102) (lf 1187845)) (node (lf 7583703085) (lf 12765570287955624935450) (lf 141304224653533) (lf 12482723857)))) (node (node (node (node (lf 172037) (lf 16912449553) (lf 172037) (lf 172037)) (lf 1507509) (lf 15101304989) (lf 3162371)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 64328745918501) (lf 3506487)) (node (lf 14832378013) (lf 7315529805) (lf 68727060930637) (lf 3506535)) (node (lf 58827831877675) (lf 12617996332616565440534) (lf 679987) (lf 15704342533))) (node (node (node (lf 4899151881) (lf 17046896664) (lf 4899151881) (lf 4899151881)) (lf 11584834534455804051498) (lf 140202833862871) (lf 3178765)) (node (node (lf 2080579607) (lf 128658296356966) (lf 2080579607) (lf 2080579607)) (lf 56630151028807) (lf 1612349146651181126) (lf 3195205)) (node (lf 14966579351) (lf 6375989323) (lf 9298240007368016167116) (lf 3506545)) (node (lf 7315234853) (lf 66526426767385) (lf 141303956054201) (lf 12482723847))) (node (node (node (lf 385041) (lf 123157785346106) (lf 385041) (lf 385041)) (lf 8389107765) (lf 53332689952801) (lf 3424537)) (node (lf 10330573011789929414664) (lf 48933166964805) (lf 136904835915977) (lf 3342673)) (node (lf 3422855203) (lf 62127843418185) (lf 132507192090831) (lf 3187075)) (node (lf 11879702695) (lf 136904298930377) (lf 1144052859522465978) (lf 16107044871))) (node (node (node (lf 270353) (lf 138551887888456) (lf 270353) (lf 270353)) (lf 4228358193) (lf 9445746397716005191840) (lf 3162411)) (node (lf 50031738707987) (lf 8560262142083443769540) (lf 13355938164705535279146) (lf 3473761)) (node (lf 6912598055) (lf 14832836805) (lf 1657386792662171696) (lf 12080021509)) (node (lf 131953275027600) (lf 1810525) (lf 17114718431) (lf 14362001425))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e231ac3ff11f9181e28785e88a8b0604261433f82ea087c3fa431582ea1fd43868315043e205424485bf0b8215142518597067e0f14400454581160224282850713b50cfe11987f10b82126c1d580c307b20f543fe8809007e053c070865b0cc218ec31a86e30d9e0e6c17b82c106c62094408854510310c5618a83d90ff90c561e28801094205d43fa816d0e4a2054244849b07561ecc3bb808b01120aa415283d507ba20243f8803f127e206410f85bf0b8216444e785470186053c070865b0c761a5c37186070b3e083c27d8399000a0cfc21483150c59181e11781811022181c412493f87ba1fc401f83d510120f1440084a107560d8c0a780c303f603842c1893f0cbd27ae2d284890a0e128a311c7610c4527a60a7828a8c83190403246d5856e0e6a317c0c307350c5618a862f0da91516045808900a601442b186070a8a16324f3c1bd03720a2a4f2c2030459278e0a4827305112786052821893bf09241434929840a092447846078116022430389288c7f18fc02648e591ca1d52310c3c11001187e310861e93bb0b041ca49db8b2620624ecc19f03460fd41f980fb01fe0c4c18788f893af252c25249d5865a0ca425749d38ace062426549c185a627024e8c5670b21273e0288053011615142c949cd807e038a4e5c3c511251a362b184c88cf319e434649c9878e0e9a4e3c4dd099526b613582868d2b1a544d685b2938b24242d849c38e7a1b3a4e0c5650991253e2d38021003e080c4a785b4937f02cc11249bd85620e3a4ddc79f0a1e1e5a4d9c177099525ce1ee85c68f1708cc2e341938466171206bc7a713661dfc0c989bb0b2a16b43cb80d70ef60f7405c89bf0f16170c27284d712e61e1c3cd8673058226f24dfc5c3074e135c4b982b70f3619cc4dec1810c761c5c26149bb81ae1dec4d9877f0042007c101821b0d1a18c433a897307ba170a4b9c021003a25ca0c9c7a713661dfc0c985ab0f5618143d7419383261e9a33cc7670ce9064e4d9877f0042007c101821b0d1a18c433a86af0f5e008400e860b0f4607ec0c982270c0a19e414246e78eae1b9a4dcc7710dc526de1ee85c892e725cc0cb49b583f6066a4d9c0d712321dea06bc0c301ad249624782c1097d19e612f87aa81af19e43d380d7017224924d8c3830449249649289af8f56172c3d749ad8c721d72492c78b003e00744ba875b0c6e198c49249ab844e0a22329c0650c5e194a33cc0c30cf126a61b184669333053c0714989933e1b3233cc78b078a1e2c06b80b9003e007433c86350cc22496071814f0f2625543d74679874e0adc011801d0cf21b3c1798787124a26624bcc29d05ad035e06180d692ef14cc02d497192e21d7206bc0d70f4e02e43c589790f5d25c60cb867d8c7219f233bc7570ced035e3c589711352035c05c87af12ee26224b8c78b01ae02e44b889a984d61e0c2eb87ae9303269c2f549718f5e2604305879b0f46008400e818112e1261e4c386968a730ac425745378a6e14e24d3c8e30d1d12ae24384c2894f129c2ca84aa934b264c33a495d8042007c2d3895c93470b3c26449a183ca01e24cfc6330df9267626d85c29337265c3574999804200740cb49978ece1a324cac437074926061d58955074e1e4c167898093271d9c38645398a72016a4c8c8f30ce5263e3ad898d8e06198a4c5c91d0df126264bc87a70756008400e89550b861e4c1dd878709ce1e8c4b8c19703f619e44b88288930f18ec3398196930b0ac425949838d2e1dc4356498187761e1a4bbc9250f0e0eec4bb492582ee24924bfc5b312fb18cc3aa46678ebe199a4bdc7550eae1ac2492c92503021e6a4bcc3bd12ef25543c949758b4616d24b9c021003a06040cd879b03f6136c3d149718c6a1aca4b7c24f0bd525b631a867892d7168434587710e8525a629e805a92cf17ac4b2c75312c71d9c3b24961878a17224afc3c50b8d2576102821a92b70f3c2e1495991e61a2a4abc43f0749255621f83c10749254e2d3894e92a318e434a494f8ea61d9c346821a929b184c2e3494b8e221a424a4c2b1128f10741c24945897e250e48e875092831d5449fc7570e7124f620185ea92770afc25f4939890e12a210ec6cf0e7a1d6210ac2150b320872351c63b0d4524de1588308926b1b4433d493389ae170a368c6370da124c61ec85c286870b141ca8343097d24be1ba8433058a0e52496c2cf12570f0c1d349298ac61642483c9070d19249e30b85c2924b0b3c26f84ce9247169c2db4921840a095410b491f8406060410d84c30d1624763b887169237121c2524919816608cc11049178c1a0f842e34915878a0e920e5c1cb03490cc625984b1066214d402d41e986a207a2489c4890a0e13f2488c4890a1e13ea487c7630e471dc439141e983d201e2476c5ab11d924362a488a69217065438b87710ce5242638689078ece1d4a482c0c7018a2402481c69d0e3b1cf438e4901830a061c474c8e900091c4631a871091ff030c11648fd85460e32326c42100b519063268625809a189432048fb8a92130230fc61f000923e6002804d0c3e1d7c31f48f7845623d63a888f38ee21a5a478c5a7042d23be28c88ed84be17a2475c2cf074523a603286230ec21932473c64d00c923962f388e38c661da2470c2b70985237e2d285b291bb237444283b910dd23761d783b310e5) (q (ReplayFast.packedGroup 6 0x45c10c4647809a1bdc3234abf86ea0e5255ec5090bd12aee15182ec8e771cec39e86fe9573258c37246cd8eae1b3417a4ab7817208ba311c62300091b063a786c0956b027c10c46bf8ec21afa559c4030bcd1d963b387650bd12ac60c28493098128a655884be8e2f28a438b4ab18b360e6a557c57f0bd225de4b187368a8314d44bb453f8a7e01642a046c58ebe1b12556c4a5094e122c155427d827a050448a427b84fa01cc13d4aab81860ed41cd4aa98b6a2a9e48388f08c9b108c3264aa586c61524284857c954717542ee886c9543228c2eb885c953f093c4324a9d865a0dba54dc20b153309ac11547458e8a16824d0c03913412a5e013802907152a561e28388862f05d418b8a16952704f41d44a91890e122445f464b8ebe192a18bc94b042d0a7e14f8316951f227c1ec8870940f16845038394951b009c014838c9517081410b4a89840623fa543c825150b182c2e14a838a1e179a540c1fb0b0529fe0fd858094fb1d5c366875494f7141425a493787b224da53cc24f0bda29de3b287670d5e29d6135837e8e1f1d5c387465f8eae197a539c2350b9129ae1018a6b149529c617a876914df1d5c3664a6d878623aa533ca67104929ae3b4869b0459088605782208d431ae43504a698822013a533c5d5009d29962a4881494c71c743744a6194921aca505c3ad1415297e40a8a5d83f6141c4ed4a5b889e1fd252cc08b01121414287858d0ab62052527c60d10490dfe0fd8284809f0dfc223808b010e013c02983ff0c7220842128a4f0905295e2d9875314ab1d9c3b28a4a94a7135c2654a51877e16e2527c8250c1a175c40e87f9149b168c511896e926f139449b4a4b84be16ac2f549378116021449b4a498e7a1cea523c5f70961280e1b182ec93e7135c25849cf89b214e24a2c4e30a710dfe4e78621139e0dfc1ea881c927f141c4f948e5902a141c49f89f28c9f089c26244758c9e01921bfc825139e280c23a83ab07fe0dfc1e9841d10421ff40458089148e25142c7850511ca16c2523c8190b621d4c3b387650bce141428c84b510192916160839a928b151c2b18a3310220b044a285b09487164c520c9650b6128fe26a84ae9407168c20e8820939f013c029863908491d5601f82f48e031c043ab86fd141d1c063aa85b88dc71b8c3b887510b7118c638187008b2714242f34453921e13f2223c4530bfa111a227c087010a08cc1ee8a26888f0ffc21384471002113c41089cf103a114c2c988190c62093c4c5463183f6280c3b286310d5e0a14135898a9407280c2f549819302085a501c5970b5216ac40687f514060eac2e1878b09ca1fc41da87fc940728fc2e1878b09ca1fc43fe89f5007e1bb433e8a02947f0f741ea87f1101228f60a789f5147328ec2314a358a0a12c2517c2550bd5273e4e787650c621d4c2278a391041273e22788210b46114c1ff896f1317175c3fc463b856212d22c9c4530bfa0ffc223880108a6113c4108427011602244c5881d0b46164c2c78a390a0a23922c9c8210b46151c2b1855d1466204440a859314721d443a9863b0c621c5c3b284bf0bce0b0451a45939042168c0458089010a164c4e785050bce1d94318875312ea0eac1d98a2e9317208451e85470ac6157451988111316205251dc9b90df1262e0c08a3b0b860eac1ee83d907aa1fc43fe8809029e0b04231898b098528ee27084c1101a1c5c2d4850f147528f6410808b011216442c784db09c2139c2828811101a1ff40c085a9090e0b042618717147718ec3b185e69473168c2d94a37902a15742c74a358a1e1ff4271880c9467158c2ae8811091e2052227c44700d6019c20b841d089d114e223806b00ce114c2088454888f111c4124a318b46237c28c88e4945f24dc3fe4a2d890e1512515c5eb02ea1dbc4a8821694531dc439a4a27816603da512c8e50b65288e4bf87689443118c2f58a1f92c61bea50ec549091e12fa4cfc3b9143a267c2d84a1d86c60ee42304a1b8406085a50cc09f143118de31b8700940b0ef45024239846e02cc11c4447809e014c21f84470b96109250cc2a30715285e2d68175123528561e8878a9427136c2c84a11859e137c1e78306941f053c2314a0d83021302505c36308c11a6e3ab869a8e371d5c38d463793b618dc39f4a098dd61c0c34f4a078dca1d9c3a24a05829e16d4231899f933e1d52501c4d709c2204440c8181140307ec0cc49ff93721d424fec1fb0afd271631d86e313e91ade18a83ab0d6e18e44e2881d102a122418a83d5101220842d484a50c671c3c31987690bce27ee20188050baa20924e2c8210b52205424489c5094927e63a985b093ef242425249f581860e624d4c14f135127ce24484a48d6f205428788210c73172c412433f8c721ada18ac33f127e207418a863102ea1fd411987f10cba27cc40080c313e20eac06f80dd007e053c3fe83df101127ce18a8631127e20740ba87f504661fc432e83ab07960f3c40487fd029e00fc07189f1813e08924f7c20b0459238e471870e93db0d8c2be49db86c6160a49fc3ab062a18c43a9870d8b4a16da34bc22b031a0a1218ac1750fea0c54331c9bf0fe10c560ba87f5044a0c5440e85a507561a5c2db875b0c6e198c04f80c30e1923f615484a28e1b0eac06f80dd007e1ff41e9814f10111b3e135822c8d2f20041e3833f062a) (ReplayFast.packedGroup 6 0x6343138a8b04a6190a581c8c906c621e24ecc01f0042086a256c4d709c22be41b188c087f30e1425685f8864b1a9c37989d9047d077615184b281ab28ec50540bd81aa0fe446d8add1162224c4518857017a0eac1d68afd110102f61028375160602f446381dd119e123c50382c1126222020eec52b096102f61ba82051606092441187eb0f5e170c1ee83d9107e22040a7803f0b9a233c582865f0d1e1b9c33880e1139a2a2c1ca8495092e030405e80a502e20adc15e86230c3e12cc258863f0c56133c47382a30a0a1004187835d0a8e05dc13681ef03420c940ee4b05829e092435886fd15a227a4231846704da09bc0fa840508020d5c3204b0389ae139446388810582281c2478aee960314c457fc4e109612bf627285c295f3135c27288768c8b0d4416a462b89ae13221fcc0d511b6215c24d8add040a236445887af0fd6224c45183af06ea16d43a987590ea21d6c4cb86bb0dae29244dc8631072a0e6414b8249125208640b5808d0c562be41fc88cf0c8a14ac16084b515f70ac44404af9896212cc28285310562235457bc88115e307ec4ed43f9891e231c14b837510461fac3d784d509b2235444082bd14160d8c202840108ce049c1fc857d0b0214340f8864087f3125c27b854d07f10a8615782a087f30fe423a80ff0c4d035645e8af11125034e06980d508c52bc657888a295eb136c2e24af195e2215a579c0ff11f12bc6102837515e21944345876695e3236c2448aef8b9a233a576c6570c852bae4cb876695d30d8c17a4ae789be170a572c08300fe119a402c8a5110e10a444b46ab900a0044006800f0d552b8e1248ae183f61d3256fc847085221123b3c2490ecd2b7645888930852228a56dc20b04552b664568403113d0d261a4834f060d2b5e135824f05092b561b0835b0c812b4e432826b04812b26061839c958722c420188a283c7078c0f38168954306242694a2d807600dc1d3490d9152100c44d47e18fc21fb6467850f11791fa646788d5118e1f962a484fa8fc3233c3ec88bc8d6f1adc40647dd919e22f412786068fb3122425147c58f8a232428788b68fab20fc458888107761d561b187548fa322f451688c68f9b1f343e883b9077e20c23e8c873077a20aa3e6c8ad10760eec43e47a58f6a1e923e4c90d1151011604280448f8b142428c88b48f83229420188968f7b030c41747b58f6a22141db88308f730e2c09083848f6b0ebc1de882c8f5b1cbc1d787428f531aac201872e8f4b22b444783b110751e864248845075e214a3cec2550a321e144d385e88f3300ec01c84d287271b5c2618393045d1e461198839029e26b23c2c17506c91dce1ec877189be17223b3c2050ec305d410b475f84d60a123abc3d90e9f13942e4474d841609ac0c0822b0e97260c142474982e6246a3a3c4650e8b1cec2c140198f4a00623a1c78d0e8d1cf63d687448e5f1e543a147098f521cf2383c7b10e5d1c0e3d087088def1e2438346f18f021c0a377c77d0ded1bae3ce86f08dc31e6437746d98f0a1baa355c7910dc100d63bc86d8804b009401a402b8eea00aa03cc01b0d550116012804480870094021401d80fa00b400e4011802201e2007c00f00f10036006807880331f8400c47478f9200623a2c7e900311d0e3e880188e7b1f9400c472f8fda0062384c7dd00311c1e3e280188e071ef400c46f78f720062378c7d900311bbe3ea80188dd71f0400c46e18f9a006236cc7b5003101be037801880db01b400c403b8076006201cc039003100d601a8018805700ac00c46ab8ee60062038c071003100de01b8018809b1aac02640058d560012032c6f700c918ae37b862a8c5b1cbc31646298e5e18a2313c74f0c4d195e3a786568d031d84340437d8ebe0df233fc75f0cfd19c63ab867085371d5c14d46d78ece1d1235dc7670de11a963b386a48ca31dc432843458ee20d1235cc7710ddd1aa635c86a88ccb1ae433243258e060c92344c7030dd5070e39e81c282cf1cf40b345a18e9a1682343c74b0b4119c63a385a08ca31d0c2d046498e92168224cc70909311916383849886fb1b841be43458db20d12192c6d706490a6e35d829a83bb1a240ee41c38d0e070a0b3c67102cd01963288064809b192402646438c860132316c6450099001631680048c5718ac00246298c520012313c6270009290e2d18a42862f16b418b4905805e241254ec031120123962d288e491df16a44774a2f8b562b0a4bcc5ab1591181e2d486069243152449243738b5628ba1b2c5ab1241054603f8150814f007c05340a9803e02a2163c033058d0b2e01982ca859300cc16442ab80460aaa156c023055901060418364803b0074020436781060d9a1b8c08b15390dbe01d897885ab00ec16a42d980760b6216bc03b05ad011601a8044864f022c1b742b581160dca100c08b06e102de01380b683fb02240fe41ff811207fa0e5c0890401055e0438156808700d402141b38366072a0f4c03b03d1033601b80cc831700e40c540cf806e033a0acc08702b100a601482b4853f0c9c14f46d595462a82268c231045a05dc2cf86d509a12b460a782868e531cf43944acd959a16d2567c177056e133a347c7570d1d1c963b38724959b1d943a9464b8c960192565c2f505ee0a341564ac9881a2b1e13385ea958b076c0ec822a9587029413382189583))) (q (ReplayFast.packedGroup 6 0x232c24488b88e93092456846f5875a0d8c505811308cd1bc647a85b28d4f03ec1fa4669807e0bca333c20504922b4432ac241063f1a94357430d84920902177c033005a2ba43e141b7840a06da129c4d9134506de1298ac0825b081412989e080c7018c42b412b8a4a1d22084c31f0c8104064b1896e81a7093c56840bd8fea0034008800f0de1018e05e806304aa2b0c1b987630d46081413588a3048203ec07f876d0c621ae43b4897d14de1a6c34788b11516094410c878502d622f42d988d902020424069822c8213208c3f587af107e029c48086550cb2224c30f862d06ea0c341f94101884e2b7448083c502f60e8c27284e1056e1f5204ac3af1125018e41187af11620f9c10280bd04aa09ac08480630d16254447986a30ede090411f83730bd206dc205862d0cd208b409580950201018e34a88d90212081412a821900c61da43b1876f0d361a8c19f824115a2023c05386550cce08b4095810080c709541028219013e042441187eb0f5e0dcc2f483ff08162a541c4838d11260eac1ee83d9054620fc44080a1007e2cbc1bb82b905de09443238685151605ac1028241047e2ca4031812d166a281a34ac2550d2a22f435389510ede1d741b985b507fe1bd2353c2550d2a22f41028219013e1a9c1b9876912fa2bec2da46a784aa081410c809f04a21a5445e810910461ebc1ff840b15c60e241c686430d4e0eac1588657048225d44408b29011e1d6c0958125014e263401f80e08fab1f5446a445b826210bc47342ef8d4e29bc37382ef08b60e5214ac20504aa1a5445e82950ed21a3c4be82190b6a027c57dc3ab07722bec1c5429584aa1a5445e837312f217a41ff840b052a25443ae85b50deb0eac1dc8b3111010a5612a8695117a081457186a710461fac3d78a8b04a208640b586430c8e027c32b868507120e341d582a3056225d444087530eb2270c37a80a7165e00fc1798297052a1b5a37ac08f0126091436b81d31669103e207862d0de92d0e4e182ec9683003c3844b3f8d4a0902084c20504aa042259ec3bd124504264bc87690ec61a3c351810896771db43188462962f102c58b4b3986ae119a59bc09f15292cd627a81a696670bdc3fd4b3185620e12597ca8b04a22cb60b588f896570abc1c24b29840a094410c862d011e19a40804b27920e16d2592c489109d2c8e26e89a2964319d40ca4b1f87c62bf258ec6510e16129258dc07d0102066a149c2930dad1a5e3a8875d11e60cfc34b4b15854612d2589c3cf15cd2c46244888a84a309440b88a8a961f0f8c5734b0b93360862584c24902920a1a01cc011001a00e2084c21902120902583c52903852c1601f82f695df146c1b0857c8d2b05d434a8a8a95d705d42534ae38d1e25f410c85b5013e0eac1c440bd817a2b2e2e788da94bb124c4744a198ab61322480c3d115c5203e1028b108d9f270c330464d86c60eec23040bd817a22c22bbc42701722452278c37b0c4d0fde1428a8b05bf063456d417b878a170a0b3c80f0fae190205ec167017a22f44518857040a05ec21387670d162544479875d0b66236448a80b90d9d07c60a780e082f7215c46d88bd03e2236457783c50b8608140ba8489055a1cdc0bd888109ce137c46a88c70a0e0b2e2a489fc82f705d410283c50b861224156873702f6231c26d8a5d11a905ee41187eb0f5e05ec38a89510ecd05ee0ba820509120ab438c86fb094a12a4151838b070a027c1ff821b0d161ae432882cb097e130c2aa84f102f60fdc2a98b0885970b7c16e8460855b264c4cb84a91432086a0f8c8bd0b662bac3a9416782ce22c20e1c4d50961059e0e18427161602f446c87af0fd6208c46d88a310ae1734215842d119e07c453688c70b661d4c0b3875883e3081441187eb0f5e22041dc85b50ea61d644cb8a491386059c46383f903e2235426a8b1483e322041dc88230fd61ebc24d839106c607c42a6864b0ca61af436382cb05da07ec156850b13b50fe624a833586f21b5a0f8c2050b0215f40fb81f10a16192c35e863f1596094c0c888f082cf1c74102848f0dae0dec1bc89010982155423a8627034605ac0b341c3961602f446c88b111b6228c42b85cd040a233c0e188c7091e16cc3a989970dae0dec1bc833507f2220415883c30716027c29ec24904310fe642b882307f22c5446a43f98b661d6438e8a490ea6265c247899f06c615242008581098207dc5834335904a1ec419a82b107860fe4326853d09690cd646c85b30eb618c43a9899712fa22041dc820510461fac3d7824912522c1410c816b107e187c1e3865507f2029c1ff814d08c5070e2e688cf114622c40e18b130b661d6c31887591386292445888cf0386208c3f587af11020ee458a88d5133e0d8c1ff84050802119c58782b7099e13240f385470aee160419a835303ee07c41d1863f078e192c0a3883e961f22c4440836305da1f5415183c70709070e41187af0936135426c85b311aa22043ac875b133e0d8c1dc89c30c620ffc202840107f20f1c41f803f161e1b0c026825102e207dc0cf850d03852c662008b1786ba118258ac53109612c4e536892d13460d4c09f8450962309440b888f0961f11842008aca8d8b1b1435e4b0b961602f2586c1fb13d12c2e42b83c515c7170c26b84e111aa2b8c4634b0986f60de407e88e8960f00c410289d902f6) (q (ReplayFast.packedGroup 6 0x85c1178b6d02b6188c22d88e7057a2b225dbc0070012002c5d8873d04be2ebc3ca814f04060a1c3588bb30d3623fc3c64bb5931a1ad25d9c3c5152d2ec62e587b0975f0f5454b4bad846a171a5d5c5ab134e17a25d4c18b09a52bae2918aeb0642179a22ec26508b92e9e350822e973b2e7434f4ba585822aaa521c3b914852c261378b0897470a240888284941710a45054a8d87fe2a324fbc5a702ea27dc2d94ba18da21ad25cfc1fb032916ee24085bb08f92e763448aaa973705d40fd8b7f0d620a125ccc51900312e5e32887628e8b1d141434b9587820e22296c52f0a5a016a5c9c181092208bc062862697230e6c531ca6309850a060c080c3058200fc55586e90dda25b433286a1033203841408230858b0b0c16288e88b431a842d04b8f86da0c1a5c6c3750ce12e2e1d8842f15912e26061883e83a3093c57041a583a2058c0d24b878b52097c0ba8b7e970b27f45c1c9930e6d19262d684890c9224fa0c8c04103221b720a5c26302960a2a5c0c22d16de09cc3254b7f8e1e1a3c2528b7d8b3a085a5bdc13902ad0c6618c82aa8e5f2024007800d0e5d2de62d482650a4a17a25b9c03316e52dde1e283a296e718945b94b758e2e15fa5b9c34116e304c44734b6f845a075c1174b6d86ee0ae41cd4b6b8142082410c4b6984be1a3c38785a9042a085c05280a10b3a081c25284a90a46149415288f891f7123c47d4b67801e004401b455b8ab6132a5b2c3a7069e0dba5b1c3bf076a223a5aec2a3070928fe1598a3e9667020c03e8b3296a72d2c11f4907920e08625a5c15d036a069a0eac1d511cd2ca60708ac18cca1bb2511c4910ce1281e3b186b907e51aa6354876e85f30be4501c29d005126b620883888d9f1b3c58243f7867e0fda16fc2df050924fe0ba893e8c931c443244969949215f23eec175032d1d1e04180810b0114ee29d8968888f1d1c043808b088e12123afc41d07111d1e043808b090518f6019802f0735007631e801c8dbf123c36b4499809a1b7a002c00509311cae15884d90965018e03188568df312fc2cd83948d7f136c2e44259881a09642f5414786c60eec3268b1708ce10340a346ad83ee160a333c25708bb14842f442f1837e17a214cc14f05110a560c08ada83231afc31281731559018e0318299032222f43c289510ede0dcc3ee85d91585064614a88d904aa06444a8876f0bd214142f084b104a3138430d419184aa081410c809f06ca0a5446c88b106362204128842703220eac22e8459075a0e2c1b9889305461da448a869b14de0bc41d1419184a20a5446c8255040a0c6c44088230fd61ebc458819107ba272c41f8429086210bc517814f0cce102c1ae83730d2b287c2344667825a2ca4473826d0ccd06461b28255040a086404f831b110222c4314838b06e60a8c3b4876f14de0cfc3af819105ee117c4d6425186ca09541028219013e178430d857904a20eac31483730ed21dbc34d833f0ebe09ac16f4251852a236412a820504320c6c44082510936208c3f587af11621a541ee89cb107e28bc050814f0d2e102c3238b2f0e560ddc15c8395140e1b9424a89630a4e17a234bcb3b06e51a5604f825510461fac3d788b10c520dcc5a5876d0ede0d741ab8631067e2d74231875f0c4a05240f788e68c530ffc1c4431b89ca261214ac29514460dca14ac8b108060a5434a429980c6236c34b861111aa09240fd831b0c2223540fd824916c622c414c861111aa07ec124820504322a2c04f8629075611743af86b10d3629bc2138b5307162b7415182b10746245444082f1856e02e4178818f045d18a612482050432027c45882990c22235421381fb11622b0420b8add078a0e8c3af838b056e1ac415182b114de280c44042998c2223540fd824905320c6e45e8b630ecd0a6630888d503f609245b186f90756184446a81fb0492208c3f587af040a0864545809f02d62d4c4518b6507fe1d7c35786ad0d6a1a9435d86310532053407d80a30d4e1194120837906b609b413788e885330924545816b040a086441187eb0f5e2d9c1248a8b02d6081410c81fb0d7219441fa83f301fe0a64597862906c20c6c32c8747029e029a5b3c09f07561fac3d7837b06f20e2c31482b10cb222041dd80a696cb0eac54a838f11260ac41d688808df3184446a81fb04921be45b1c9970d5e1d7a37cc61111aa07ec12488230fd61ebc1028219013e2b041ff841711461be40a68b5d05161d1619f87048df309440fd824916c61d1437c86ad08c2118c142835b06c2052413686408e8b081435c83f30ca20fd414c80ff165e0d8418d874508c12d8e1248a8b02d6081410c81fb06f60de4597862906c2196423080a70e0a0cfc4f44ac183f60e341c483dd107e27a43588a6f15812d8624a86268d2f236410282490b661d4c4cb892904d61a5a5afc2b916992d760a6811708c52d6e04f838c96b30f0c1c24ac185460ac4560888096af0f1c1c44b55839e06625a9c41707111d3e1f1874e96a3258c34c49a7934e08625a7c2b107152d361bb839496970dcc50f84609693100c1b94ad581062b525a3c3c5168b135c2e44b3589be268a3b8c3e30ee123ae1e788ea825b04b4128862495f709241bf4ae98d3602e41164ae388ce2c640a3c1470c812b061b18b0493c3011407b490187b22cc247ac67f034d1a9e20286a68fab) (ReplayFast.packedGroup 6 0x23cc117820b1315160602788090a3b0ef4386418b840608ba042c8250ba6209408a87fd09be0f642e18605104216a4045808506120a8c2468819009e2024034806700d620542448bd3080629a208ac0bb0316045440c41db8d6e0e1208ac04f1012053c1b183bb00f61ddc01f81fb149e066433d896d0cee263436886b30e72038c58282f513d20a642c18581022a0aa40e081db16e513b613085e8862b174c40a418b904a123440e85a50ac6013c40483bb05b602ec24d806900a600fc27684d30316005c2db80290eb225b40cb8a67062a2092276c2b7007e16940278809077602ec53388250b6e1d644b689c3032e0bcc1518315870a174c18a448d8c16284a05dc04f101223943fe83bb02ee271c26984cb056e123426d881d02f205f401f85a50b6e1d643ad89c3131a0bd41798357054a07c43d9807b0eee02fc05d88e8891b05dc4e384cb11ca126c28e84ec82b712340ad84a48ab31ccc2ac451d903229f439c88e50ffa297c5e7851d0b9a20825e7c04f10122bc43fe4a5f809e202452f881894fb013c40488e50ffa0d8c0bb89c709a60adc1dd8a7c938f209447287fd14ce013c40485470ac615b440c881506c6141c2be89c70e712d6e2e58820938f00fc027880906c60eec32f8a6f12fa2c144e382a3103a2c5c40080c316b6037a534c5d50d55271e1de85b891cb05dc41289c71032013c4048a69103a0ef42e985b90ea6264c533881511ca2d745e04a69904a271c40c808b010a0f6426f85c30612132c30282a30ada208440a81fb0b52146424484a317062f3a4e3c563138d296e05c80c3125a20024c3c987045d296600a80b6949f00fc0a781fb06c6119c37e86ff0cee29bc524819b160a12844ed41bb837607041454795890e130228ec5191032136c52c44398a3a18fa043c5ad14b5013e4128439010e29a4045804f0ffa0f4c2fe847c824b044c143404f949e207402788210b462f843fc824f010e0214135820b024a2b5c358868f0d3625f4116897501720eac1df87f10fea03c2092cbe10ff2082c1358a4f103a013c41085a3049e115c03d877717b620041d98acd12ea06ec3a9875112c61a94479896f048223fc191810d0c5a19bc3ca812502a11fd604f821901661fd25edc39107822f6c4124a4f949e10e25f0c5d7104928a62d589c584be080c10c4447858228a221cc08b010e29a4240844708722092223c447078220041ea881d009e20842d183d70fe2022c0438a690902109c1d5806900ce01ac35583750b6a27143a84bdf825e0e625eec33f05152d9e0f98b6697b7022c043880114ce10fc23e4a13811602242b18a1297b3135c2e249b584c214845664621807e26d2304c24f0bd111561308284809f013c3048824809f111c310808b010e013c24085cb00d6019c1c885cf08a919ae0fd828a882719ac0a8404f8826013a5ebc1bb05092f5628784a48933146440c436789320d9a5e9c51917a6128a51bc08b011214142878a3697a71c443b585e697a31b5c34c88fe979f151c2b6857f0a1220525e6c0b307112f2e07b80f50156033a4ebc17513ae1d9a5e4c50709f50c7e18f823e8e67194c39946f9923a26e437c4bc78466010a5e2c5a9155d2c5e1e2838489e30de4278479d8b521e7247ec5a90a4623f2095c5a90255044658b846108c60d5c088864095332a644354023804600842534bc3809a1cb4293449d893a2df25e0c8df121227aa377c7f1001e004400686ee977f080c1154b7d8b2a2df25dec549109d2eee14a822b045a0604061883496e321344288ae110810a56444829510b52d9e0fc8640969b0a345a64007800e2d9a29dc0070a7514b6003852c8073001c01c406f800e01ba036c00700d900de003803680e3001c0384a2d800e28b201dc00700751e6600387988a83001c2a04537800e14da198c0070661016e003805a92d325a43ac491b8a32246a4fcc6d713f12a9e1018aa70b650cee19d8b70977302d411245f184be17c21a0c39b06820e6247cc17302da23e25dbc0c301b92ece2738bb187be170a5d7c3df15cd2dae1ba842907292ce616b83a8965b07d40b98194951b00fc54643178492081418b4a9784ce029410a448b854a122c2544a8d85760bca535c3d50c1a171a52bc37508520e623d8c5ab03f6097c55747818bd21df64b186ae8e13075c384416582ca056c10b4709839a0a12268c69b0dce1342013c3ff08f5001e0038781004e089200dc6171339001e00387b0801707ec004c3630b01001e003800b0012006c3ba43f784b605c410b401b80361df40058009000e09ac1248a9707560f7438485a70b6a1d4c3a8875d132e23cc1fb49e7878e0e2a4efca550d5d25ee1018273018e08b2491c17116591e562da897b050d1e3613589de8f1304d406747798b56295a00dca8d00361ec4003800b001209ac3bac5d70db1006e3d8801b0f2a002c00480070b961cf453580b9018625543a1401b80160024003801b17621cf2084c5d10db1006e0058009000e1e2438483bd12461d7419f875b0c621d4c4cb8963029e169c101825f145e23c456889e704e209cc546814f077a1de43ba801b140a17c4234833b02111e265db827304e2001c004800b17621cf412f85ab175e1e5454b8bb307560f643c6878916d61da45468a4a885f10bc59c4b6b8186080c3bc877500361a3c34d86e716d6)))) (q (q (ReplayFast.packedGroup 6 0x2f5e41e88d30eaa22ba5eac6a9048102de1c587b9016d11c6238846d07092f4e168803a979f097c1434bc9855a1d4a5e3c20109092f1600680110e0d2ef60a180e0838b16442c481c503f92e9e1278509173707ec5574743802200340078742903b142440e4b87849e034c35789631279263e01f85b9131e037a5bfc03f12e216e25bdc34705a92dc61eb893f07112d6e142899b042d2d062428b7b08f52bae1ec84e715092b36375894b0f092a9e4f18ad4950f07ec14c496b833616b4243896a8c8b132c32284ce821b09ac08641b18362003a541c30f0c8129f610f8239044907060e08bd694ef16a42d5884a809f013c5e3453b809e14ea296c04f0a59003e027800e801b013c0064011809e00422a0c04f0a8114de02785368663013c19841e9809e07a202dc04f00b523de0c088f70b6529a60278039001a0044007803b0999299e1ba842913b929962d385b2948b0ecc5224a5f8b96173c4514a5b89122f5251fc04f00222d0251bc5ab01420862519c91d11e61514509c59d045d27ee0fd81990cee1ac4044432b88fe120c1958200821b168c08685b286072874481822c85ff1df43044043809e137c18182ff07c6010a4f7c5a312ea271e135810c936b25dc2be49a1874a262e04c80cc86af0afc1ab82f484ff060424385ad02ea12a4385871511e619f44a8822b032a09fc10b49578796255a49fc04f0836107c02d493783f60a6448c883c9237013c007800d00221b622c3c47f0b0e11f2072c0e5023a055a47cc509109d23d626a84ca91cb093c420416384c207e4142410d8eba0cfc3a888f30ea61a944b1824f041625bc304866715b6090411f8323021a142431f870902c623d2412c04f00852086100847a903b29242bf481987960e8a40ac20b108120465cb85e6901b05d443048099082093c5b8480190ce146443047fd904e21043fcc26b01a5001e027800d000d1fd624384a28fe321445de884c8eef032c1d24767809e003c008800d0e79079e0f38039809e00e2399c5a313691c362d68b9a85030ed41404701877a1c02375c5ad127d06460418190855b16b415646cd8b562baa35bc519178918e62d48bd28be3008447c456d8b462b32162c033058914ce2d68b7e82cf1e6c0b3450389122f22217c3ad085d11762d5845c89a7169c553448d8b5617c219dc5a912350c662998a3e862b16a454141d781060cea0cdc5ad0ecd02162b684d280f70f043af406b851e0c62034c04f001e003400886ea80cf013c0068011001e1e62028c04f134100e60078038809f01ac0348067009e02f402887fd010a203403d84e509c6136440e88191022169c0fd85b303361d6203dc0510ffa02144c2880c809f01ec02781d6833729240cd863a80f70214406805100f5013e02887fd010a203402789371039013e0278809077a1c343f841d7810a203402887fd0562207425a8085101a01443fe82b103ae206425984d90b7220443ac81fb1492066e282819b14ca15fa028c085101a01440eb831515fe2072227c5ab04be286a18ac6391042168c0278809077216e43a98963104a013c4048639104201a4033806b0baa175c35587f9080625ba028c825062a20645ad850900a1066e042880d0a0a14ac0cd41d7810a20342828531033701444104089849e29d2043c5ab04aa17a203dc9370ff90146028881d0b4616cc3a989630bce013c4fd880880a7239c130862480a3021440685e100a2014c03d80891022135c04382b7099212c4281819b0a85021e03d80891022021c40c819b891a209208ac09f131a038a043c085101a013c40489370ffa021c3f883bb007e0452044c3c51002013c4048085101a24dc3fe80870fe20eec01f82c10112206408ac3630d9a066a044c3c501122002045cba70e410226042880d09c224dc3fe82c1010e1fc401f804f1012022c044814f104a182c2c88547146612fc38f898d0229066e027880906c61ce4540407b810e1fc4042880d126e1ff40eb84e11032013c4048363077600fc03d87770335075e0278809010a203449b87fd010e1fc41dd803f00f61ddc543881906c6066e0a781fb15021ce439f87410cee29bc318833f0332066c58282f508d2119c14582890296075c0de832116e504560278809010a203449b87fd0776299c07180e1013e030c54a8800810f299c034806700d6113c1ee80bd0b5623b412f87690d1e0e2410187f4810b01a4033806b104a02143f88087022a1adc3028821089e02f439987b3970e1da2399c06b00d2019c04287f1010e113c05e88250d6e1814410811511d912665248a80822b209424c811516b5126604388250c0a182c24c88208cc7093c53b8608810f20942e58663104201a4033806b017a097c40e808702ea2a9a35bc6390cc61ada386c3ab14ce2f32331c0850cc51ade4108115010e01a4033806b017a18ce12f8b870b031da42f4451d8e22076e3ac85b2817709ac4f74087810a1fc42d280871039021641280850b522d6a042c0bb0c72208408a804f101218cc0424115904a146451b8818817702143888759104a013c40480bb0c0a147440e40bb810a1c443b58759104a013c40488210b5202ec40e860b10321464304898a81770ef42d84085904a174c533863910422054287849b0b520214408848709460a8c0ed4085810a207408a87fd0176209452d85810ea2) (q (ReplayFast.packedGroup 6 0x21fa666c20b0115332e12789fd12ee17b239ac0c3045d1c8e391873497ab082c127860904d62f520f9c1f30aa21ada664c9fd10cd331e1ab88c0998b0d5c45f4cc3911623fc41b4cc19152053c41b4cbf911215244464cbd84d623fa647c321191d32ee1248850953f2a7c5fe457580ea01cc2ba47e5891e1f9265cc5e70bd6093c4004b99801a003c5cc86e0996f0d5c4614cb5858232ce1ab8cb1920615121c9c75111e61d6438e87530302082c1c947b5937e1ed2657c00f00221b82656c5370bf132ae03a80770ad209e43014ca986ae2182653c14f176d30566188c151175320e2ea8c82994b032401b479592de217a0e6c71d149215443ca81cd0afd328e093815099431c942814c9f8546129a64ec8af077a20f264dc093014d326638e87d0870f292c1ff8386992f0f6c5e64c958952252c50d472f80221cba649c07f01020a22276c52509d9324605c80dc991f0c8c25141258eba0cfc3a9896304c604942f54c8d806600c4261445583ea1152645c6150bf132260ba8a5a9907173c1f38c830da9321e05c80e09737093c5cd4c85892212fa327c96314f6021a223c3b30582193c2234b5584aa081411f417f82fe2d52641c8c718ae2364620c20b1881320638e88fa95732ae45254c7f919a28744694a3f801a28fa63ec00f002200343a183b30ded2ce60088007167131ee12f885298f304d419540ef808a03ba63bc889111631d60c08bfe98e72ffc26282c110f131c6135886a98df123c2614c6d90f20ee44544c6b918e233c43689eb18d3240c1ab4c6791a616a445b4c6590b20d5c43b48e391c6296a631c3dd17992a8e2e78aa298c309ac4304c5f8186062a62ec189001d316e0d5816888a714242298abc98b3080c3244b6196c211d262ac25f1579313633588c88137177404d41af835e003a04dc5cf01362a8e2ea82a30bb222f446d85a91545026e2e7809a980b236c601c86d10ae16ac0314bfd95c222fa04dc09b0baa138426b8b5191b621b446381d111a924de459819b109923e6135869b0d6224da47bc5190b52198a3c4cb5112dd10de4f58878882f07ec35b409b8136105c2ea88d90baa026c1ff8a7d181a10da30cc7690d360d5a21dc225181910de2d9875312c60d3446d435783022a6a1a6c5eb049e292c4204259849e097c42041b98bd6179c54f850912de219a04dc5cf0135046e4368c0310ad026e2ea87890546176408d834d09c6135421b809b10461ebc3f5886d11b2236c463888118ae22c40318beb0772060410585b1107e23dc3a98759007e2dfc13b827512c625b44e1835703320bdc473825903720d74312443791b2233c46388811126315c24783b3058231342db422184422d8c1db886e869b175421d429f869e0b5a10ec21d1609026e21b83c101360a7c1a683a2887710ec46c44498a1215fa21dc82318a9027604e8036826723e4428411b8f1204cc26a85d514fa046c1fec26b10d90e064e18b0482671e242ea85d9056201d414f82b304020a8c30c8133180a11241fe813b074a0e041128bfd11b504ce21d813307f9315e46c85a311b5301660288d8826704cc2404b7181622dc2602cc050b721d644e18b3318ab236c3d7886d021a2352629c88913ea20d2628c88b13ea20da5eec1fb17ba1d72627c2450482074c0d34c4d8eb2312e38e854481df08dc0774c4990b609ac14a4aa190d2230c0e888d08f33019c5508798920f169c48385b2988f026401b47898bb21e22622c8b90b5a214a621c255048924262d989091271310613588f6902b080c40a47898b9e3102110c82d076620aa07bc0f704421e2407947e1917a233c46d87e111c60c52620cc2905462a8a11cc239043d30fe0ba8854986330c42f58315153d1ff63fe8848987b1384273802896232c444434c3b8a1215243d84c399012215261bc121044930d61168c3390b6030c4144c2f849230ba618c96f10c130be43588c515c2234a616c089116d30ae45783af112130a65fc88b90b52235a613c5a70b4a212a5bac1fb0a9214245ba4c0b90d2232c46b88d11816214a279c4f3047d046e606886d0416046a612c8ab114e27ac4544c2397ae21fa610c8cf0a122352186c205061925764ae8782983f018c60eca7718392036406884081370ff404d8388983b22ec2d6885498370a7416a470d84be1c3260cc00d003127ae0c088fa820722f446788d513d6236204dc09b0205305e3e285e89547173c2ea8aa311b61fb43f088e30c111f863f088da982b21ac0cd88549827097c4254c118b7a087a606cc0d181f168c2d58852981b235c2d38854981714240434c098b5a12a2603c7c5180e22ea52dc5a914b506be0d78168980f233428388d2978322f44678bc111a9046e46388f711b1040e08d8102980b237443e888f075a22b2601c5a700c5300603b807504f12ffe24784c097fb236455185a300c52fee2d88bf98b46169445d427f9176231442a820304fd2fde46082c110f52a4654888b5091e22ca04ac8b1012a2362346c4db0d19250e4a185b297eb09d413b88e697e715542604bf1888210f45e2c00f17892fbe194832f09092c9e2d3838d070a027c1d58b2704312fb61ba8429075e0e525f5c3c717992fa61d183a505a6032c0034be78166279a579c0fb15e52f96536892d089a112c0034be38a121ec25f0c6eb0a0e2e125edc77d15f5) (ReplayFast.packedGroup 6 0x236a6d9c8971142143c44d4db18f7a220a688c56503890c6626d8d1106322ee402d4a0f905a283c4424ceb99d62b6a4e8c1e113a136be12785ec9b5b11041e583a49b5710fc23d4da996ca0dbc03a898a8f1b080c124878c857f060415f854f0989271642b89c511b50a7e1d383a3027e0a7a585cda313151e36585878c9b4f04fc4c54da587fe2c5a5b2c3c516ca24526d1c075027e0dbc5bb429f931603341c48015084200a204cc38b016e026400a8915053e0e9a6d0c0c30762295a3b0c203117a236c2d4868f04be1d826a5c3dd1a952e365c688a28873146c21c4d9f918e06040c54d9d8d9226e45334d9b87aa34e24e6c11b11b107d60ba85190a6502964e681f5014a18925c4c2b70c5523a61ee8b8913950aee15d82bf11d1366624b86d69b2f16a43044d9591a2230c47d88ca84db07bc13682989b270d2c1a984829b23166c47f490b8302242c5064d8f9126272c58b809b0b912b0622b839111462b742018a3c81bb027c36a80dd1582295a4efc25f03f6277c142434d8b5608441a64d8d8baa2172093c129024e08b26c5c72b108530660088c189b130d545404d878a2a145c32147038022003400787029b0b0ecc2d84d8394c22a1a38bc7171419360626a84c89aff002c43b4373918a0dcc426424b8496239a68fcd1f114d35f60c081989af72ffc4664d798c8618fc3138d79018a2dba18fc249040a09b40d0831f15f5092e5d1824a83ef14340fb857e9af3192c30f80c5068135de135886496cf053c415424b99262d9c312824b050935d626b81e6948329045254b839706276a6b9c8a9114a1bac4244d71904a0c226b7c75311bd35b62a089449ad722dc4528b0d1065317e42f89e91051305e448883d18be21523f2c8cd11a61f94462490f89f6243c60b4d698e3627aa6b3c8d310a209544334d619ac2218a6b2c5a70435358e3a985b286430c8418e8460990f233424488ba8df3213c4288abd10a9199e29684b082c7199c3be8162873b0b04364891d13721be44ee8b5f073a153c2cd890509850b8e15b82e3190d35864268255118927de45d89f710a930564cb8963182925a62d2850712d216c26afc84910a2276c4214d5d919622e428788d69ab7097c4834d598336252c3754d578c162bd26a3cd4711a535564288d5384be269a6a8c76b14922a044604629813e18a26a7c273058a2e426a6c73713f934060ac811d023e0e22218c3630df61cdc217846708d2276c2188d0092372b8448d4d4b81560e2a6a4c5a9110d351e41c88ab111a219c66eccdd0ff135166038cc1952233044624d43998e260c3fc4d418b8a0f7411a4cc19982234a38bc71700152f3e1168983179d23fe69d859f0501034e47f898301a534fe1058d3a99e733cc4624937926e218a498c4e5126134f669d82c10b362aaa3aac3b10ea934ee16081810186022e045854494d3136c5344d398c26170a5f1c86710ca21ac5f188409a6f14142578c0694d3158c5344d3590fe22bc4c7883c8ee308cc3b84d3392ee2a025d0cba110fd34c64e9800e9a5f14140e1434f869e0d4c26441e183c2077c265446f88de11cc2e1446b88d611b42e14a899126215c544883e9a2b345445d4d2d85a62062695c9fd11a907a60f3805103d2132a694c8bb11a6316442a4d278406212a0f3c4cf03ce13221a8c4cb06a2133a48bc233122d34961a384828e97231c46a885704be07ec0c0874a934f080c4d34d239122231443f8281107919063cf87db10261902690c7970fa6202c3204ce199c221b268fc35710bd34761ab886a9a37143c4274d198a8212ba15ac307060a0ca415a4d17999215f41b181d1115d331e663886699c708cc6714d15919a21545f088d2990f321c1d44d138a0e27f25dfcbbf10a1269e4d385ea998323342a48cf0989b33046264d0f9a1e231a02ac05700aa150a688c0550661343e46d88d5119e308466d89eb0e2e27f2686c4b5013612c2685c0c50735342612f8b0c990b0b0c642475585821d52683c0c50315341613882c49a07080c3384d01881a102c5b346958d2a123267fc57f14c20a2a67ec033005e00c45c84c778e3631da67dc7190a8933e64198cf793ea33d65048cbc99e7333c4484cf193fa1c5c5064b438dd20a8c5a14afd87be2bf2677c8bd0a56233a676ca091511162e2c8837186e2162a5c9c9f5107d1bde0068011001e1bda572c32d0569293e2498b92931f0eec5274191877e263a088cae50221008e0118190955b008c5564c958b5a32525bfcc0d00c527861df8b7e8e9f1d3c4f04a33830228ca4ebc5ad13ad2e660088b9889db16a42764a37841228da621c2051885299e1d68a668feb16943fa4ceb84760ff2110c5af04412fc621f8bf08307189431f88e70306187a674c07f01020a2a0c1c55103061302673c54f11cd33962aa818717fd023e0478c4e972f2e5c1a64ce387a21722670c8b1107e0ff466b80d299bf08cc3a74cdd930632f61058cbc97af04d40ab499b933624da4acc867118222dc428895906ad2efe4258507109d0a5663b890305291d2e3a58bbe9743234c0fd88af107a2f5c5d089e8985f30bc435495992b2066a66dc549119d336620883d5070930660078c18953f2a7c4324223988e088a657c00d195d335e4c1835681ef02cc11983dd01ed335615b8cb299a70b5c09e8cd1802a0332667c86b196a))) (q (q (ReplayFast.packedGroup 6 0x16a455986390ed60a8c5248d890601242647f83d90ded23fe5e2800f001a00442de801911fe01a408487430baa1aac53386e90e3a24840ac48ff801e003400885bd003200ec6ba86e102121d0c47f8bc50baa1aac214898e91ff1bbc5e288ff017a192610181090e860044007800d007635d437085bd003200e42ea80850d561c0c1ba864891ff0424008800f001a009407b4109801e003400881088b7b16f437b8aeb17890a0647f859b050116f65e28011001e00342de873d8b961cf22dec5d50d560034007801102121d0c1ba80f50b7a32bc2708a8507aa0f7439787a90dde1c1e2148a3c8b7b29a403484870b5229a4034800d001e00440848743058217543558375004a23fc2a286ef0e3203dc36b820301790c9e26d8a1885d3060410180c31a7a28240c54109878a28b207ac3270dde03d460c800d001e00441d58109145a1d0c5e28a6915d6182c542878b00d21bdc27080bd03020b0437084ab0b5a05d424387190e42264c33e84a905d21f72193c0f5183200340078011075604245168743007600941da83b10dee242439740f5801a003c00883ab021228b43a180f50dee0c9c1d68b8f0e5d0c9e2de80f50dee15e41d58011001e00345168743075a0ed439786ef064e1cf420e875f070a03ac5f78bc6864f042407a86f7001a003c00883ab145a1d0c1da86ef046602f42bc803b04be1c1c0348d750dc22e640ba83268e0f02f412f891b0bae2f122dec0f50dee0eac008800f001a28b43a183ad0e5e29ac08440f58af204241d5800f0022003401d802501ea1c1c2de82b514d718345e2470795321d9c2bc810912620044007800d07562b9c38386e1173201a42438cf10a9205662e9870281eb03d43778bc50212003c008800d0076001c535892b0e5e0ec43a140f582120eac008800f001a009400380f501e604740ac8b8f94d62f12484c4e7171d1eb6058815501e10426007800d00220eac5168a3f001e0034008890900320eac3a18c7d0f5a0edc3778d9d021202f26cec011001e003464b80b307fe10741c58767056228c43704109947e003c008800d0f5a31f448480190756169c10185b30ea6258c6ce86e102121d7c47787668213027c4838d5b0492042439e4d9d8022003c0068d9d16621d9c1ff8a4a921328fc1d5800f0022003401d800712120e9c6db49099b7228fc1d58011001e00344848a2d0f5924261d5800f0022003401d80251212370c5168c7c9b870db418049098756003c008800d12121bbc1db8a2d0e852426034890907fe10741c187670b461a3412f82250179242615183ab0022003c0068bcd017a169c6e18c7d09c61b840ba89089b87003c008800d0076370a6dcca3f1b720044007800d0dee31f401d83bf0dde370e00389c89b7328fc1d5800f0022003401d8025000e0c1c1b6892b0f5936de0078011001a00ec0128c7d0f5a0db426e83069b3b01b4038806f1533172c5e2494987a625221bbc377092a1b5a52ec38b065e2a52482c0c5120a1314261855114b9283e1eb8b2a87432a64105886a83fb162c0fe81c4806f032c0648d31006d0dc64e881e10ace0dc20f3c3a1027e079a356c50d0d590bfe17f8ad692cf11ec2418795823e055a386c3110aa613ea346c9670b65164640185d51045160654a838b05661092085c14d02160a2a25ecd9d0ea900260fd8363007e053c23486fd0dfe19dc5378a4914020bd425e80088a67026c66c43278b5614cc2c042fb8a321c320efc3d51359037610f82330a6e344418c84db01ba229445888310f2a182c54282fb0ec61db41d584270c6236e450740dd8bc2087c1198d1103be109c17d883f0b22053c1d880c30722034c11d80dc81a721b410580d285f7344426d860b150a158c301868d0bae30040f48073038a0bec2c581fd864e01640fe45918b22077c2138537063222f4449814f14da245444080b9077600fc0708dc90cb9077e10f804f0a6e0c640ef85911b6e22f4449814f1b861bec6e4c96312de0c544368dc78bb6233a6e1c46308ca0eec1aa8a11110136de26d83191a2214dc10f823303be370c30585d30bc205ec6db888a9b872a141d5860b0eda18c4507c17b141d164610f823309b620fc41684cd8c1605ea0efc21f046614dc26d8dc3107e17543058a850ac620bc1d583751b8e1da43b686e70c620e5423082b706aa13340e281df0b21371e10f8233107e0c644198537062a37162e988369b870ec429b831909b6053c23186fb12c61bf437383b10bc22b246d082b70bce28646e0cdb50baa36ca6dfc1a1047d36f62cb85a90732030c4194ac186ea2b026ddc831197a217a6dbc887062a2242069c3fd1162236c449883f01a621b2594cac311b5272e44288910806220a29bc3ff1a22136c29b89cb0baa355c3058a8515d608cc0bd83ab15462ca4418889510e622141ba8dbb0dda1a846db4dbb95560adc3464db991e636de65e85d710bd2ca61d585d50b5e100c547882f110600fc0a780c301c2196c4798cbd0da92a8e41e88af114221fc448814f1b4200fc0618b2893970ffc29b88db07fe272c6db840311460c6455183849b6f344445849cb9a2222c41ec83dd0756272c41f888111d2053c01f80e10cb623cc65e80dd81ba089229bc6110bf22ee429b47958f2a0c542ed88a89a23136c5bdc61707aa170a16ac2d516f601dc6884db58fda) (ReplayFast.packedGroup 6 0x181a57fc8571b6a23b21a9c35313452bde57b88b095fb0b442644adf87b22b9a51dc467147627d256dc1fb0a0e2e0c3754ac3801621e2560c69b0ce2123c662886491cb1384542447781d20caa0fac8ef04be07d43b4415782ae364c1a58476826f055c09b832a882f214447284171095055e195811f02ad2ad6469883d115e1dd443f4a8386222a0a534c8290776217a531c65f01c129161608a6313b903de52284e7008a03dc52284db14d229142e584e71102172c2e88a4509b62c042e68ab51522224c4368d3f107d2ad652284db1602173454885cb0ba2139c1e2829f056e32c42b74a698b96231a308c26b0b4103de30880f714d118463088a1514d10a7e1d183a7053e04fc4c5838a9533167c2cd837510e220bc69d88989527224c1ba88a294d72a4436b4a699602172c45e8a4509b6172c4638a69148a136c2e585d10add29a62e58857148a139c2e58881127316b434e871d12da1a644c98487030215140ba87dd05c224e2522c5cf0b9618442e183c507aa2b741ee83ab0ba2228c4498375126f21b467b883e80d3221c0348375112d23ae592884a80f320543478079126d0d4e1e784df059e23ac1a981e6904307ec2bc8d5e823f0cac02b811f10410b2e20e8c8a847b07ec0a785950a920b2c67f87370e821c9419f84fd047a2a1a31bc6370ee91d160a787448e77282c39d800a849709ac34e869b14921ac44ed89e30a16092a51fc1a315e528f656f85d510ad28b61e58110803300641d149039a3e240c6124a1f90be20a4004885894332ff44324a09898235fa503c90317fd25c62ca850d033e13f24b5c03d01c511162218444925b08cc1f08b4492571dd40a783e908cd246e2948afe8e8b1d143ba4445888a001a484c8db1162228c5948ab3143e282a297c86d040a126c27785c30962141467785290a5e236c2d58255010e1da43478ab5071224fc30d456191460ec456044cf81c2038c04680a886a30d442678c1b0965157e2af8561000d0a9e31182a70c4924164818a0c8b43082c2d08ada92030cec4d28b9e91f714240fd89fd0b521f6418a85470a96160c20384cb00460b9c0bb8a008f7b0e541cd84290f7902f61ee80bc869f0b4c1a78b768f530ffc6c78ac2801f2a04282800e81ab03545334799889a001a3cac8b111aa1dd61b1800c815b02b4036456f918e0d5c43643358806281c55941eb89220cd20d8c007031206c42b781ea83c706240f184ca8ecf0b443a1c3a3087a079a0d5c1ab048d079e1d381e707450886110888f10760ed443e4141800e11041d2813508f901c605a841f071101be0a08a9280db01b4038806f000d159e2e685db11b621b456b898319d515962b38565000d1cf64b885b68e5f12246e2470390c632f441a46f79122272c416884514961bbe3be8d088dc722744468851107222ac46983b10852053c2018b3b14951b661e0860f12aa10fc23f813501c903264e083a3074a03240658d3117a51aae2b18b228d03183c21f86028c9310742fc40b785ae0dbc00a80b68b7b138c4c243c986da0f2223bc79508f50f2621f83c91b56120c039879487930db42eb83c9087e32ac223c3a5090604d400343938b5e29f2162c0b912a90ad6065892c84ef0ee42d84275805e00c40c542578d02188c07f8c4e82ff084430683cb175905be4b689c314022b3c179412f89ca1d5c1588931009e0c2423b8900822318342e140f58af60a2a042c3cb1a7101e634d8671090e32a2034c88719f22182033c5cb0ba2173425c803b98d6235201cc83711360ec41ba8a3c80572ee429d4025878a0b3c26f8a6d00330d2415a40118b521464559400f962a2c12006c14f077611a2003c00d001e00445e2873d000e01a40088bc5001a003c01d87990a8e00ac00c8039010a1c0c0128a3f01ea25d42848759006b29244fe402b978a001c034856300cd001e5e285cb0ece175c008800d001e1b640128a3f01ea25d43ad86310ea223cc3a989630baa1aac2d184b9007600d403c802b000e060456d827704ea04bc3a1895512562ce439787a90dee109c49e8257022104be3a888f303022b6c13a8277041626e44978393149e11d200ec75111e606043ac871d09821674117822b025e12442628ab1137225b422380c3018a0b1430f801d02fd057e3718a4482b305bc27886d681e7109c50240bd846602cc0794025978a009439783d501790426102896a817b003c00680110b7a0064324806902121d0c0fd80250e5e18340ac80c30dde1e2c05e815f06ae1dd20afc1090e86031c0c0800f001a00442de80190baa1aac30680f5006a01e4015869d0d3e25b438e8689032a24bc0ba8caf15fa1bdc1608545092224120acc64900d20604007800d002216f400c81090e8607ec2ea86ab06ea03d401a807902be1a241cd8399086a242434e871d11f60562484c22f0462083c1068d0482bf060433d869f032a08bc118815f0b3a083c1388d4e8c93003c00680110b7a04243a185d50d560dd4012872f0c1a03d432480bd122e2b9c37786f7007e1b843ba48ff931a1a2407083990286109c19546e1818632f467b869f084e26345de832a804b16f40078011001a00ec012845711fe1bdc370806909be242415a42ad82ea0ab2370cbc50baa1aac47f86f708ae003c00680110b7a006401d80250b961d9c3d48909056a13943708b99090e)) (q (ReplayFast.packedGroup 6 0x6c1ff8baf10b22b9448c8829194e216c61983b50d9f0e14151803f00e20e245a0809f06aa1b3c06f4ca787aa2c5c0388b4117c70ca46534ae5822a07741ea893310c2006c572886683bb21b442f85d510ba100c675416f807e07740b743e187c21e2a572c84103ea298e43589278b9621b229cc4e50a71159e2708926822b298c4318cbb10ce2f8c2b3811507b21d5c15884e5009e0d1e1848305068e287e5728538822b217c0c088591232287c4e7882907fe00fc140814f1402216c33d81151529159e65d886703f62f8c431818114c60f540978859123220a401f8a010ce624744f588650ba6159a5f1c86d1976174c431886710ca15242e58be29977298c43184e110da182c5758a8502f632ec42c83dd10b6210417488289977298c270886302f624c442d885912320a044144a39880628e2629c77510b1298e430886d14c6217c65d85cb10d616a4414860d10c6174c629886715d62164140885b087e25545bb8cab01720adc1b78a33162e1d8c1ff8c30997721b4531885f07aa218c4308487122e21044068cbb19d7172c4354cbb84b228ac64a83ff16b9298e43685d510ba218465d80f70c1621ac2018a6307ba1e2c515884094c721b42ea885d197603dc435840310c216a4575885908ae218c41489cf029e00fc51c885b078a298c21384630dfa197c07080e30172027c5b2838a94c7174c48a8c310172298c3b44a39885228e45334cbb90c621b443385d318a721942a488610a0e314a3d9c7b311d932c66c6886c954f292419f8a8102962a9a239c3cf104a2c4c50884df059e0064239881896c3237c4b288ee8d53021c3548b5489ff13fc280854d0a962d82657c20b0c4e188c23a8bf51b7d32a6058853b0961329e1008347087a0e8a645c2b7084e0e8a522c487148931f6457836311a512b626b84ad114d060e6468182873b0eb41ce4431875a10c262ac5791a2d287e4e78a1e921f13bc48740558b5a01525e7c203179d293e2ce8a4e97330e445cc4a2b8b5a28aa4c0c5ab130128ee1d88a3a98a7121c6784c1b8b461a320afc3b302bd29062d18a40983316ac6a946338b4618ca386c48f0e1909de1d88ca6820b169413b40af8b563152036c0af00d902ae055806c802b0054082401380260412066c013019926f6058841f13792ff645088af08522242371c0430dc52fde21483631416119c2018bc48a5f176c2974bef808620e2294c52b0ba6269c2948bd30bb60ff25e9c74b11b5123642684ad1aa212325e3c97713b52f16457814f10792ef643988711056100c383c3b10e0d2e66629839913ba030c41545bf8b7e22325c7c69b0dce31244ee8702970709ac5c34b3991a622ac433883904d62e1c44e4b3790be20c467b88848b7f224444481d110b5120653a885888fb11f42df8480965b1b9c3de4a69876a33da4e7ca6910b1269e5dc852c86730ce4262452f8a5e215a35ec4290d79010e02186bd913a175446a40cf8806292a021c8d5019e246442886bd0086273c45589a70ba623224d3c9a70d1723040c0820310f616ac12f84030d1617ac446876916ca1a6c05c818a939f033c48c885104060f7435e887b008623042e588d30b56174c464848f139e0dbc345888d144f10fc1d1468b85820dd434549cf9182110c2eb886719660adc5fb83a311191a2e24786df19f5106605884190711033e1ee80cf11a61a2c4e785c68d17033c46983dd0d7a010c4608a270d321a744cb871d0d1616542a282b717ee22344f380e7074d289e2e88cc68d17033c469891910a2080c1ee838b013e086465d85d110cd033e1ee80cf013e0e2a067c91910a216ac021820311aa097c10c868b11e6175c66340bd817a08cc1ee8a27026a352c5f380ce855b080c24382ac963b06043ee49598baa183444e840311551af635e85d711a91af602188d507c61af44558917022213944ac46bd8086331c34c896311aa175444e86bd10ce093c2f0893d169230e466f8c668d7b2ce446986bd139f181446a46bd8422010c58f86bd12b119e62d683f70cf22cb22fbc9cf056217dc29d80b1071d010e46a8043134f172c4694055840605d458e40438baa22742f0804300aa22341ba8b3707c2174c4d3878b126623246038851116e12244768d030ed12cde2f080431676319c59b4b3b87ba24ca59bc8ab0baa227420188b7166e08cc5158850966f25cc021c5d50c0a18341ee8043134f234c2d58c6710a208cc5a24043913a234c455840300aa22344d387690eda1a3c373863100860eb443d877110a2097c50d8175063622da021c05508062234214837514ae0e5405c82b70085269e5258b388087118c230814306aa269c02280430ee20ac442888b71457097c1018a2a934f03c405e809f1aa9015646a85d5113a015426b88b7134e234c6338b370c1a22ac20185d710ce32e43b4868f03362ce648c8850966f269c469805509ae22dc46a83d10f16174c42888c902ea322438a895106ca2c962eb8866934f172c46a405591aa0f4402a86c38c0a170a02ac17b19c6214410188d311aa175444e85ab0c1a22ac201825f1302269c04f83d102ea22dc25885810ba601521a9c4df06a51af62e888d28d4f0ffc59b41b38d7a1b0c33f864b0c3e01340d9842d06f61a9a128c5c90b9e17542e3853304a12c566a48890960322f42d488da91c7233c45e88db11c6) (ReplayFast.packedGroup 6 0x17842d185b30eba0cfc3a989631b6a003417387c50a0a0d9c1ae836d0c1e26fc166825f14960ffc23d8485088a050c2b5828b03da163a1b3c5e10b4616cc3a989630ac906ee2f08db50baa36cc20185a3140a10b42f08db50baa36cc20184a10b4600344dd87490f8a15e40a78a0512ea10ac3ad875d0ab218c419f805f08d206ec1b344a18bc236d42ea8db30b46098c204868c801b1fb400681250bc212846ae8c290b66175c3a9880d041629aa006c1250bc212846ae8c29056a2a443a485450a1e0eac5fd87530eb21d6c4b1871d131a18c46da85d51b660f041e3835d0276100c00687010856053c2f58427085a098c171855903b3130c0ec84be8a8b17841a683751b81143e2f087c50a1e0ffc6da85d51b66100c1ae86d90711143e2f084a11aba30a42d9875312c620a461844a18a8a0d341e2870705b615141a685e10f3236cc250850f024a0ffc2018a95162e0d746d48b651b4e2062383c4a1027604942f087991b6615141a682b51522165c6da85d7004609ac6598b87056e289c1ae45a18be2065a287c5e1056a06040928a910a1e22d42d48829004635dc2d0450f824a17843cc8db30a8a0d3415a8a911376143c3e9880b1b6a175c0118c6106ae093c1058cb30d36322c19244a18942246416644a1856a049438385a90a8a0d341e88a9110020a8c250844f07161a4404f896d123e0b8458e480184be04943838a9102ea325202bc05706d60cbc5a047998bc21e622a2c5e10a8a37023ccc5d51b69151615a82c1024a2a443e283750f320d7430b854505021c6409d87070b521b5c10183e105991e6615a82c1024a2a441d68b6b18961ba2225c44b0f3117962048ac6856b049442e41d786ea0ecc4fc4125824a1fb20e0c3dd133904b611a8af4824b1f142f081251aba136c30581c106ba175c011812d059a064c09d87c50bc204946ae84db1002075a0e0c7c50bc204946888d5c824b17846da85d7101a09ac15a85e11b6a168c092897f0d6104961ae81250bae20342d189bb0e92324c0e086250cda16cc3a9875112c623cc61885e501760a1c05c8ca3018625541a641258b4604942d942b590c2178415a89750ea6258c2d18c3108063702430c5e11053175c6da45659b6a17546d984030bae30c215ac7c5077a0ebc1dc882902760d3417382b50ac920a63e283af07720d3459182e6901b219428788608e93148c28a88b484db0dd42018ab9072904b622b85e110d636cc1028255080626040ba812d04da0844406426d84221f1445e860b1052075e0bd834c825b081412a823b0bc221ac6d98403130205d445a851510161f4c2d5893d0ed21a3c1088c150df61abc01087c509ce136c17387070276053c3a4800d077609b409681d70d2d21ae10884570bc2175460f485d9166143c45f482986ba100c166820504760dd45488a77172d20363e280f709b620341ee8a85183d203640682351aad203607b8c1e9003344466e835c8e0f16bc2f08d5d07ba22cc40587970fa622d43e28801132e1c1c1198c1314ee0b34693844f04321b7c0b5809f1b6a17543058db306ea13c44438d870b860e2c1c48107065e0be45138424900317846ae869911660d5c45e87838bae008a383c5e11aba1f142f089730c1636d22fbc20d1b3100de16882d3006d0d761ae88a48ab3110c45a85250c81110e28b850f1a410d7628788a8869b222c287888685cf21e42878874859b346c425413b906e143c419409d888a180a009c09d0276004a04ec09d027600520eec841004621a440a8906822b0ecc42d40a58c262eba011c1dd022a1e0c3fb87bf004621041738829059a03dc43582591a22217c0a7834d0ed21db43b7865f0c620cfc62f8ad103de110c1d583d908d2118c42c835d014a075a221c115059a110c26b8a8510d90b3608a8443059a217c173802307aa115611a8b44859b219c1738825022a110c26b882903ba115c1668859139e1dd40b786fe888721841738023022a209440682350ee6115407b844310ce1c142ac894d0e0d115617388290046210443584550ed21e0c3fb87bf16d221622acc2e7105207741ea83d918a6217a22ac023108207741a6886a888719f41738829022a03dc433862108862162166c4d707b20ac41828309059a287a173c02310820774173845510d628ac18d886088ab0454173844395be1814436433d95be0f742fb42e790b20454011884107ba0774173885f124e21ac5158a4b10c221b43b584d7150a12c452488670a0a2bc2173c3dd0046210453181dd022a28ac1738860804724644938115135634441ea821f009e21ac01182e789ae0444436402390ce07ec1ea8457105207743c187f70f7e218440085a919721da43b5876d0ede1c3c33b869b14920cfc6648a8102960cf414482e708aa110c0118625007e239c0be8a0088870d540ee811506be0c7442c86391422167461a42e7867a151c414811509721fdc3df826907fa09c42ea860d0c06156442e8baf087e110c3ec885910b630cc17282e706ea23fa144c273028a0a224d5c21f009e0454383886701ee0c644358861131316a406e47079052217c0a781dd022a15e40fd870710b6009442c89cf007e1dd437e87050cbe19dc19f80e113562802383ccb10c9b0dd438341ad931219320b4ccd9127e177c0d6816883bb0774572860d10d92b9608a81dd07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4262a88ce6813b08ec04e86b1021202244604109891e222c247859b0b2a0f2428786e4813b16742cd85950d362b0402dc7031891009e1ea860d02c602742a3812502120bf448b82b50ba6175c68885730ae2008c0ff84450b96301c29f81c70b52009c2448b9b1191009e08f805b00b206741008026838f183404e82b505fa245c08483d50ae234442e585d70046049443f8303112220f401f83b50dc1016e02d893f08f60ca41c2419d8b52082c0ce824f0bdd06763b4876b0d361ca40e3819d09fa35dc66142b585fa0f540888917021204940b185d50bae0ad416642fd813a0f5430685ff02220bf42b585690b0a001c241815317590bf617e860d07aa171c04e85ff0212158c2b985710656001c0a9823485fb0f54088810909d1085e46284870b1d0426092809d0a8e058c1ea860d0ba6175c2e58bb315ce008c54881090b1e2312092c43f07aa0e9410b8a2d09be18341ea809d024a171c21f830d10320bf424180e912cd0c362e98574842f18341ea809d145a049421f82170ae615c44ab8c79000d085e30683d5013a28b42748125887e15ac2b48585088d02761ea860d0bae027448b8217024a10fc3018819026e32ac1d28d1119a50496092830d062f172c448430d813a245c09283030c1a175c01183d5042e058c08885d5056a0b346888137084e172c43f8a6910790c0e2ea85cb11220dd445041258c1a0f542eb809d042e245c0b181110baa0ad41668d11026e109c2e980230b520494186830306ea198c44e430d8cc62232181c5a904160c0c3978bef0dae1abc044430384d6082c5e88cf709120ed443c42cd8046082c2ea84e91132222441a80f706ea32f446286990b52174c53542b5804612e424384e901ee33cc12785a904d6121c25c820b03022eec1b386990d3a2a644c986a512da220c43787ff0f8e20b447e824106f20dec01f80fb0b41085e04e821702c50a0e2e588c4842f18342eb83d502222ecc26f8917042e04242e588c511a6174c68e8181119a320434e42178c1a0f5421f860310320e9417e813d12cd04262ea802304d616a42f085bf021205fc44e88c106ea121c1b3417f8b5214643044109849e1da43b7869b067e0dfc663409d813a175c0118163021221342e588c50ba60ad454889d68213058c243810907aa175c011817f108632cc15b82c1144e211209bc603180204da0bfc163021218341ea85c702220a0c04e85d7004613a411a80f702fe174c2d68a6b0d323474006831682ff175430685d70046085c1ea85c706ea05fc21f8957074632ac073836f0715085e438893906ad05fe4378939189104262e585d3183a0f5408884e70c1a0a0c04e85d70046058c5488c07021205fc2eb817506ba129421f87150c06254413483a50746085c1b280b9056e35846b38303119904261ea811109ce008c0b185d5180e2a4460e810902ff05fc42a410982120dd41864109821219443858763094a23bc61f410982122302141c5d7102905fe3f88416813b058c04e82830bae008c2e983d5003605fc4458d59111905fe3068baf07aa006c2e38957087e34b423b817e8507175c01185d307aa006c5df85cb183a0d3442a409d87aa027400d85cb0599027604e85cb04d2175c01185d302c60f542ea801b180e0c341ba8055190e122417d88c8813b175c01185d302c60f54306809d0c06172c03b843f00362ebc166828306bb22444468acd11150a0e2ea81630ba6175c011830d180e0f543068375050601545f781f5190d0c36450889d159a226a166c3d506ba2152141c0c3180e015464384890f0a21e4349803f076a23fa0f7cbdb015d058e2eb8c6100460b340b180f71176304c60e884b1a4e175444b87970fa6202c1ea860d08ae2eb400d80d111660d5c34c869b12c6265c35281eb0d62113c1fb8b55061a057457980fb01fa03fc20386230c4e17bc33686830a2a05440d381ef0505058e0b185cb1175058e45b82cd182629dc2eb802318c2058c2e981250cc5058e2eb8023059a29dc42585d5112e174c45988b702c61e5c3e9880b116a00345488549121e1aa45ea8313061e28fa166c5d70b9622ec1ea82cd116e156430689171066008c600824f01122b8435888b30d362ebc65e8137087e221a166c60d07aa245c419801b176622cc43a8281059a221a2acc5cb117618341ea85d3001a156430185d70a8e008c2b288b7003622cc548858f920a0d5a2b2c1fb011229842bf45598b9622ec1ea8917106604442ea8427087e221c2eb802300d232f41da869b10ea1ac42738c2c8a8b2754100450f84161b5c24783c919ea20da25fc879157a21ea250c29d09650f2643c8ba5106d0d9e0c0861086bb18344998a770ba62efc2eb8023069b18243b7833f01122142173c40306ea0cd427b8810859b0f545428aeb1a22185c2eb8955087e32ac5bb82d719a209f409a86810b0a120a0e4c5a91326258c25185e7054636920ddc8750f66210a006c5e11b6a178409d8d5d001a0b9c57587c482871774011413b827603442f08db5001a0b9c3e2814307560ef41db835d069a183c1e44143827617842d185b30ea226e42508db50baa36cc00682e7056a1d243e281bb06ba0db430783d302860ffc23d8dab088a0d340e4892f018215620a1c5a30b661d4c4b185af149629f416640c186ea10d4060839882770034173813b07b6) (q (ReplayFast.packedGroup 6 0x18c42518da109560a8c44682b7051a0b1c1e783010d8e0d54329842d08c9063626f8147031a233c04e87c909be139445a85d5113600443b4869b198a1e0a0c6c4e5180e137c0a385490a9a231c45985d5013a22643e480110ed21dac3b7870f14920cfc52d81730fae1e6c0fd8a8113c62b540a682630cd5051e46288d30a92233206fc2570baa235466d88c709be2204467854d0a9622f424485cf1602236c41187af0fd6026c6038533071a0e14458809f075623a41ee8363107e00fc06f865d0cc2196c32f899312c629244e188f30dfa23f425285e90bce276c35682f5028e04640c68b730461095e2ea88d519b6231c26f88bd119e173c46d8c0707fe14cc18a876b14922bda123c4d7095d07fe3ca888083c709941788b7c82230f142f081e302222cac623838883c70f140f182b108aa2d920f1c3c5074a0e143dc81e308d6109419984b683c70f1426b84e501310446088838b0f722964623411187fe2eb4539802709ae0ac42f08a4b04be1da43b5876f0e36292419f81ff0222186c62681e30bae142421b854918a907fe46a88c9113a02743458c2483c7229c41a884d117e21dc1dd8363029e142434a41d5877e00fc39e408f86ea27e2000c0a70002023a0e5c433086a11d20e3c2b109ca0f641a341af844a108c29d83830969006e1e889330bfa0e92003c3d10036001a0d5c5cb10a906a65038356804f009c0ce8854804f009c4298169109a303c2d9875111e60d5c0d4416990ae209c013885302d2067442a8c0d0b6606ac422875d067e175c42087fd058a02ea0d5ccbd035321042eb8856833b172c42b4169904e009c42986a10eba237c4258a511b15058e5918842804f08d40138163108a215c41387731086355c42881fb078a355c428809d109217544238b450b8e212c30288550a32100c31b4163904e1dcc42188570baa02746ab8847109221441ba8429029e055e1b18a3a804f213411a882702ae058c1ec884b03021dfc3dd85c90b8e139c42881fb10ae17540138605108e212442a8011120214643b5876f02e607345534163846a055c426882710860a0442283c50b92171c274860b10ad055e4268181104e1fcc3bf87bb0eae210c01f8281108a0f1404c896116ca138405c885103f62804339896d11e628cc3598231045e0a24138820f041a0aea092c1fb10f22b0c4ed854f0aa2147c290864080eb033403a845506dd004e00981250c26027442b814191b622f40fa88d4824b0f2c2e3801301d208d2009c0e907960274009817b194e106c49f841d09d2047c17c82d1098e0e2c0368c5b02d1047e1e58819074e110402cc98b19a200a41c54013879603a40098819074e1104236898b1729004e309809d00262d442ed809d0c26343a009c3cb00b21d9c1698013162e2e54014806d0652078c0a0401387961d9c309807101d20274208846d083624fc48a802900260e2c03689a104fa06ac011810f11a901661e580e900b211c41c5838519b20f2c03889150026268413e84e9127e184c04e82d1098e01b40d5816880b3184c074809d05f20a7402c841b06522e54299806d023e10f422082d7098e072c0d7827b0362177a08fc3cb00e224545eb85ba81d30f2c074878b0466338c5e68be7016611e4236841b0e9e0be45bb410f91b623dc45e40eb8efa0222074c3cb01d2184c2e38613079601ec20e80eb090a2f8c58b40e9800e010c04e80e907fa236c45e82fb10ad03a604e800711b622f442b801584be05d42ed88e2800f0f2c00a85c3021e1d0c3b382d30a8a03a423683a50196001c65240e9879617243b3874305a62a5407480ab0882001e0f1800681d30f2c1d280e908f9043e042810e802b0054309811189ae043e04e8b510bb6343a00ac4d7079601142e3810f132a0e946d683a7087a0dbc16b80070222005407589e6802b135c04e80f1090a048400a841d127e2d440d48bd304d2091a088c201065a12d2087c09d10ae027402183cb09ae02e42e380e70222174422b80d111b6231c3f588231102367c12f85ab0e9607ec34c869d0d3609cc13889970e3a1ac44e282bf0516192c08784128223027403d8b50813b18341ea80270ace04442e384e5013a04944ab80e9023d0496013860d013a0f542b3804307c20444272893302ae058c2eb8023024a09ac42681ef0505049624785cb199e30ec092884282c7055c013860d013a0f5449985d30ace010c1f0811109ca175444d88bf109e175c0c0820310f20b043cf88130fb6008c6bb824906ae32cc34c869d0b2a124424989970d4a1c741fb8ad3047e31cc15f825701fa07520abc5d31116009c306809d07c221141ea89331112159c0218c3b13d6224439085d10d42312209bc88b197e0a5208fc43f07463494195409d8ba6009c1ea811109ca18344998567013a10fc2eb81370aea055a04ec60d07aa009c08884e51266159c2ea809d11122264460837503f6172c69185d700461c0c4c18ad6813b009c1ea860d1266159c04e888b111a32fc0fd8317089231dc39c409d804e0f5408884e50ace047c04e887b02c6172c43f41638a9207ec2248d690e7102763c182c1013a32ca092cb751241047e01383d50222139408f8878813b009c1ea811109ca049404e860d07aa009c4998282813b18341ea8027022213944998567013a1e0a092c48f10f2222c08fc281106d) (ReplayFast.packedGroup 6 0x2294303831504c60984203863e857f17543b4876d0d3618c415f82c70bae36ea163c3ad17ed0afe4b18591112a1e3c3e5889b105e14240a78430856b08c400381730b9617542cb828306ea225443888a10552092e125882e8553226c284889510e20d8c48c8847150225dc1324283911621bc442889113960d8c2848d330b25094e2848ab2849708c41dd836304f602f42a3803f037507be01f814f07760d8c4c686d10c62038c5828775013e18d20ddc4c909960adc0bb81ee82e708c444088b1000e224c1d68363119e09ec05e854702e620fc1ee89190b86215c30d8adb0b9e22f45498add0c560adc2598b43072905ce11881fb1162001c44983ad06c6053c01f80c302e603842e7866111b6292461089da82e7224c5498add1475021639a889280eb22c444285d502e5001e05e8961017a05ec03a80070bfa2452003c07504f602f42a385d70046132c0bb8b35010a027400382310506152c2a680b9037608a60fd826b041608a434d86b115ae2a1c45741bb90621fbc3bd87b7105609ac10581fb049608a2088c50914f101d6042800704f602f42a38afd11b6037c1e5817b1346004c31584cb069e15140dd891504a626b403a8225022101d61c5822500e9094e4c5813509660e0c23e41bb88da2fc45ca818900da08d206fc61b02f50216003828304f608c405e8547010a06ec2e5883f1162094c06f88bc837702140dd425384a618ac2658881056e05dc1dd803f06c607be17a89351401001e141827b017a151c1188b3504660f4400380850d86170c458885711022b6c45e85f30961032e0c48ca4800f0f44119854704f62cd406588570282001c30d8932819702742a3827b166a08cc14180bd15fa08c40f788af10fe215456d88bb0c56132c169801b01963174652429585fe1e0a0f7c28304620274119854704f62cd42eb802304b20a5428481fb03de0a145308820852b09ac0114283846202f446785d5013a0a0c11983d1109e1b0c466890d0bae35dc4ef4283906e08c4467809d115207ec14182990bae35da141c837119e027445485d5113609ec11885470d5e1ad44b186310506233448680110eea22d412988788507172c467427b846209a413d85cb028d09ee13d82830462175c13442838462152454f427b84f622fa140c233136d09ee11882690baa1524284809d04f60a0c6d78280850708c4134876f067e0224140c5d710c509ee3e4890d0806152444c4265949602bc4864257846a2582118c8d51192172c46985d5113a0274455840317de2c94105826b049e1fe435789630d4a13cc2f641bb904a0092092c991140102f605e85cb024906365f7889d115622346768da082e7225445488a510920dd462c414d82ea07ec1248b5a824b049405e8613119e235413484d7117a122428384df1102173c1ea8013083a224c549805510ae246441f83b501861b3a092c8cf11aa09a426b88bd0912141c26f88810a9a152c05e85cf1146208c3d787eb11620d8c06f8add11262a4c1d6805510ae246441f8b930dd21b9c52486fd0d5a052206fc8810a0e037c56d885681bf0f144408363123220fc14f803f07760adc17a8a6f0e722bda05ec12509ae037c05e4149877610a437a8ae2817b052404e88db0292027446a812509ae052404e88bd0b5206340a68c07008a152c2a68141114607ec42b80bd062a181c203826102e502f604e88810ed21dac38786e714921f6454082a305ca0b7400980bd11262a4c317883e82e7027444088230f5e1fac18a84090c5a189448c865911ce004c41f8145112600fc1da8289176a133a0a6c09d119d052609284d7180e06340a688c9119a22d443c889b029222a20a6c12509ae301c0c68173029a06ec45788a503ea21220ddc23104ae06ec201889715b6211a118cc1d03f608c412bc8bb10fe2b6c42a423183762f1c2c9417397de234c43d8c67113a22ac0a7803f07762acc20187690eda197c31880e108c602e421386bd122a22320a6c12509ae301c0c6854b0a9a0534457887302e62464418417383f6135c45284890b5222543e78793100e084401f82310812101c0b9860704c218b4312865911ce051414486b10d661264387865f09460b942674173807e12242d487690ed61c3c32f8a4914b6128c0b98a80846300fc0fd84890c720c5415487690ed61dbc387865f14920cfc52d8a81029605ce0b982e50c5a189432c88e7028a133a0a6cc07029a1eac40f88a1117621fc1b18a810e721cfc3a089190cee29bc318833f1a6a20f43108ab5150e11640b9840508022dcc611414d84220534201840d08162464401878f10e2225c41783631502053c01f83bb0e721cdc32f896309da2bb4267414d83f624640a686370f8621c43c3887500221da43b5876f0e1e292419f8a5b15022a1c0a5817304e62b520a6c833105e20ac0a4c01106c634ca092c18d028e08c412b826504d2175404e87c9024a22fc44c8509080607ec31b848d123220d2092c549121a09ec41b81251232213a092c1fb1496097c3b5876f14920cfc145814d0292049213dc3bb001109a666d88c684cb0634274425790ee152443c423191aa027445581470bae2fbc6a18022831b137c2728a91028e301c0c688b70086232446a8c67118220942aa85530baa027444e81811156100c5f788170fbe0b6c2f3814f0ed21db438786e70e36))) (q (q (ReplayFast.packedGroup 6 0x1744499803a80db233c46a88db00da02bc42b40ed956e2d92036c8cf11aa236c28480bd07aa001c09788811a1e27f426b892d0e721d04258883f0cee0cfc01f80890966280401182af056605dc2a1822518b601b205ec8b1004a02f441f810b01da220446a8363007e0eec00388cf11b614244f6873914de0bdc151871b0966135c63a88c6821702f441f88cf11aa009446d85091162001c45e8b01062a0ffc085888107b20e141518b850fb102f646788d5004a236c28488b1000e02f444089ed0e721c3c0a488bd062a1bac1ff8c6310ad052600388d5004a236c4678509029208cc3d8885682930f7446788d5004a236c45882511146094c48c85ab10ad02f601280bd01db186c49840bd919e009446d88bd062a0ffc6318afe812f1394158896101da279a012c02511aa174463540259162235404b84df11020d8c26b88bd008a173c45188230f5e1fac467800700162b6c39b873f10ae1c9431885d11232244c2818023107e067c0d08311004a052444940978b9e233c46a8007012e2a4c0bd8961017a338c027883f004b22c446a80251102042e00580a983de1cfa04bc8b111aa025c0548961017a1744671804f07fa20fc0128a87110207bc35a40bd92c20f1442b823517c20d4c45e8045069e02f40738a47071102f61e2891508a204e465480f08153228c458889315ba02a442b8be1117a02f43b9833d046902f642b8203112607ec41187af0fd622041a8800b075a1cec0bb8739080a100433b869b0dce06544bd8b5f02d605c46bc40a98ba224640de409782f6170c4498add07560f742e8893680ab0a8c12340538416008a003c27b0072151c05e8231000e0274467854d0a96015404b88570152082c36a820d041e167c2ce859911260f542e48233107e030c0fd850910461ebc3f584c909960adc0bb80530ed21dac3b786770dce1ca419f839f15560a240a581cb1102239c313872b06260a6c45e8501054e06d45cf4053818614242c985e90812101c13080530c4a1b9c4738435073d02a601c809d0a8e02f4118827b000e233c2a6854b00aa025c42b83d50b9208cc41f81fb1126115c05486b10e721da4044814b0daa0dd426484cb056e05dc04286990d3a1a7c4c9896d0d1223ec55588bd025e2202054c09d07aa1724119883f0d3626cc0424097813a224c28488230f5e1fac2d580af04be080c3b48bab0d36027c4bd88e703be2e3424a84970996188c0bb8d0680ab00e404e80bd1b36236a01cc007017a00e402a8893012e05cc4484097800e015444288930baa220c20182311116142453c878280ab0154118803904f602a43b88097109207d439588a4812f02a412585d500aa08c42f08039000e09ec3958771180e29dc0dc81f5108e28f43f987bb109e23ac1ba8403066a0c4c0fd85e70ed21dac3b1876f0e1e292435c833f15020fd452d83610ce2025c08585f0837329dc44b88051a4e0b9c45a40a98496175402a85e10072001c13d8231017a1dcc11a82110e56301c13180a9037216a444b864d106502a62a3890d080615342a588970b5202a2131c0550bc209ec01c872b180e092c11881fb114a16a414a40538d621da414480530bd102a60fd8403081a102c2c8878f0f9620bc6d883b1015217a4130863f0c9609cc4f184d10d6102a61d887690ede197c34d833f0152098458641b9846201542eb81fb004606e43b7833f15ad092e02a85e1007209ec03ac61b15bd015602a85d51595015601c8007017a0154549837507b21b0c4504055817a00e403a805502e70f64361405582e600e4003827b0462233c4588add117a1224283805510ae1dc42e881bd907e0ec449b417380721cac13d407584f600e43958231119a152c2a6800717fa228445780bd04f600e4603877300ea0ec441e82331a5101d603a82111a5101d63b983d91176207c3f387ab115e21543b8804f107a2f146d0864d147607ec37286ed080a10041aa89930cca1a8419f80a906120a2c0de8c9e807302f4118800702e6172c2ea8039111621bc4428891139614241b18075108a0a04416877509321bfa03ac8910b560a0a01cc2b50a8e02f4118827b000e05cc2e585d5007201d445788cd10fe2ff463e83ad050234a431582b7072a1ba40b789c3157634da0b7c4990dd101d6118827b02e6175405e82b5007205bc40387930f9e22a403a824b05022122125c5090a8e09942d582030ed21dac338869b0dce1ca424b84f709f225ec26484ff056e342a03ac23102de22a4284887304f605cc2ea80bd000e00e448c884904ca01d43b4876b06a219dc524817714020bac540416f807208c40b985d502de21e443885090852098c17382030495098e2d5824b9232210a0b7c547046209ec0b985d5017a0ad401c82a9075a10a42018a0b0dfa1b9c1ca82b7099100e611882b502e6175400385cb0072055e457887f17fa20f45e2815680730ad40b985d5177a00e412588948073151c118827b02e6172c15a85d5177a0afc0b783ad0852100c16380390b261bf437387bd171236f20b7c23102e6175415a8547017a09ec2e58bbd057e099440387930f9e22a4418854d0a960ed416686e90dda292433286a105a605bc452860704c6098405442d38a1205161af8a808153030c321863f0cae192c5c08145041e02a45db42cd876a1f3c3c988071556030415b864b0c56) (ReplayFast.packedGroup 6 0x5c00a883f110201c403b81c3118d015600a883f110200fc01288b100e2224c1d6809b01f2236c07b852b11aa01540a786d30cca19f419f80e30c42084c58640f98136005441f888100e203e428289f30149015600a883f004a22c4440807111260eb448d88d506c61d545828055118d03e62d585e100e2224c440802501f223542ec890881f3246c04dc015107e220401f80711126009441187af0fd622f42d6817501f2236c08f809b0e2619ec349848b032e2a5c0bb8123142e231c26d855a824716b429185250c86097c51b81650c4d026e44080711126009400a883f117a05d407c811f0246236c04d803f11620eb44c686d10d120bd4095845f11d20382095c88100e2224c0918015107e009445883ad1591048e15b82c1064e231a08fc8db0b5a235428c879d02862422085c881116202a457b40f9916203dc46a862101e307bc33d409b8bc222f40ba8015107e0094458888100e2224c1d688230f5e1fac0a0814f04be2da43d986b10dfa1da428285230a4a27a4568842f12f2292c31f862503da073c1ff8b290c96116c0918467070a157c1aa809b0b19021606181f0802b009448c8857010a03dc46d8c0501e2126c00a40f1804a246442b8071010a03dc46d83dd110222f427080f1119e12c42d582031162224c1d688230f5e1fac282854111da041c20c87690eda228c56e8a930d1e1a6c3738d030c622d7c1fb897b092e2c646bc40f1810a246c45e4085804a246442b83dd00e222c44408893075a208c3d788d5002e0d8c0fd80f1118e0b0404288bd0a5212d468682a315ba0e7417640f1802e246442b83dd01f2126c076c5cd028101c603888db019303dc2e68016810b06040ba82ad164101c60388919004a300c04285e1008a01c448c885707a2009407684d71266186c1a785dd03ce2ca406480371832114404f813901e103b612f85e1117a1d843b486071b8d021601280711232231c0c08857072202141ff87a9162e2a54073c0e716c902161018c191496027c3b489e70d3603b2038c3c500e2047c04287b90216138468c410b802e14a425a4085823e042c0428da91529047e03883c5004a24cc08c80170b9a186a08ccb45063208d2042c07105660abc08582b7078a00941c1808501ee30f446d85c9046a0c645dc88c70b021774670408587fe0a8c440883f007e22c41dd808505e5042e03883c5004a22c4440883f07762ddc1d38427027e262c54a838b07fe0a8c08588d506c606b4582410b878a0e9c5bb813f13160e2c1598a9519a230f42e489b1046901c61e2807102162ddc1d3810f827e262c52e410b80e222f441f83c5110200fc01288b107760adc087810b162e0e2c2108415013e236c58088a3023223540a78a2b01c6215c33080dd193104661b18a710021042e15b88b1110220fc1dd82a3065e0bcc54a86d3013e042a087c2b71162220441f83bb07fe2c5c54a82a3013e0bcc369810b8cca2662038c05900e20ffc5018b1680b30f145bb83a7027e0162038c83f110200fc01288b107760adc03888d506c60bd4042c9c30dfe07fa038c2b700e208d41e286bf12c20be404c407181ee2c0446d88bd004a037446387d119c21c644b185db062a233a012c0251102010446a80f70c2e236c68883d5118e021448c883f00ee159c03888bd090e042c08f82b70fa232cc38c80230bb600340e4410b86d6043a052c077118d021642b804111aa34444638b7b09c222f42438175004a22041ea80f711b6097c1568c950cea1c6458e82e10fa101061ea8579002e010445e808501f214a405240f9917a135c29740a58af2005c2ed8041117a15e400b84b109ae17345a84085810a010445e80a5182212c2052c579002e01044d388bc80ef224c1da8d9100ed021602088bd07aa15e400b85cd126615e4052801680ef224c06182c103022aac5c886ed0b3a1a8404240418af2005c02085cd11b50106020806d91ee008a020c57900ed009601288c700da042c30b86130fd61ebc411845705b622f446d8b0111aa005c27785db03f614642438023049e18245cd81f30ed21dac3b1854f0e1e2924351833b0256128c2c1816d063a010436d86dd0cfe192c31281a704de03e4121410f88362d02085cbb109ce005c2e68025014b176c5a8406d89ca2ec4012861700da005a012c0a5004a23541ef84df1a72005c08780bd8bb6008a052c3df014a04bc42b40a587be137c69c88db0b56009446a81fb014a008c51a82fe814b009403bc5db002d01b627282b10a5212ba029c5190f61009630b8bb2802f014c01d8857002e1da438788cf11aa1bac45e807709ae01b40124077919e005c3b488d50e3627ac463406d9b36014e46788d511b6142400b876b1492001c695403b802e1dac52488cf11aa001c01d88bd0a0e34aa01dc8d5002e1dac52488cf000e00ec46d85091a5500ee5dc80250a76184c3244017802e236c46a803b1602233c55e8261117a141c2f38119091202f422b88230f5e1fac0038d2b0e721cdc387872514b6323c488816d0c7e103c18983eb0c3e083c3384017919e235401d88bd0a0e02f400b885707aa16b420e85d100a6008c3af8385013e0a8c3ec871512a214f200bc0bd0c260f543c580bd07aa184c01d85d1083a235469c8c6b00e20e140528b410652080417c802900ee0d2c00b8ba8807702f41ea806d0c26)) (q (ReplayFast.packedGroup 6 0x17ac19181bf012a013400285e10422034c06c8b7e8003265c12a85ab1516039435289630b560954002804d0bc22af422e85eb010e0c8c04a84090042191c342810301fe0fb4316865907fe14644cb820504221b5c46c8b7f0fd622f459782190b660a5c03b809f00021d640428b95138622045b1866881cb258c2d58255000a01342f085eb010e0c8c22e8095132e0844060802116fe06dc06cc457081d03062d58255132e2a2a026c9970b5608144b180c901ca03b44ec82550bd606dc04a808706460d940df804d0e5a190c22b840f01b21f7c06980c10a4d03662d5896304aa17ac4cb80ed036e025410289d9010e0c8c1b281bf0c8e1a14316865904321a9455e800101f203645ee85b28207095410282411886074c5a540f9932e03b42d5820513b202544f740ed92c603942f08005042208ec2e98c0a81a702544b182550b56021c2f584091b0e0c8c04a86a504aa16ac10280d301da1b5a072c0e512c616ac12a85eb010e0c8c2bc80950d4a265c10286d713b206dc0f1849d178613d4135823e81a7125c28b80d281cb258c2d582550bd60ffc064860f01f210fc1e0895508fe04d40728b9481f3032422b85d5000a03e44b185ab04aa17ac0438323012a1a944cb8205125227640db81bf081e190c1ba87c701d903e644f8375111d03ce1e6877681c704f44aa40c9819217540028095132e258c12a85ab040a021c2f5850506460ffc3e08ad901c61e3c44a897901e614246c38517113a195c31f82190386226436f809f112a2c9c04982a305620e2405388710756034459e83e50eb20e444e18a8d06f903ce2ea80e30ba6226a071c5d5000a258c2d582550bd62b6406487c104aa16ac4b1893d0f261f3c2f58409010e0c8c04a86a5132e08141b28219037e191c32186850cae03b436b81610c9e0a8c15888730b661d644e180d30002313c1df803f01c62bca069c6a507f213d406940ed87da13c40ae8c4281c70a5c17940d395e60912064c9970f0903064cb82550b560814494849d02b1001600a800512c6021c04dc5d30019001603a89631496001404d8015013a22542f083c507ba272c052ccdd105d001604d8015013a295420183c507b20f743e78793110a20c4439800505d2229a002c3750b56081436b899706ca058412a8a370186026c1ec83c50756126c04a86a50972135c25982af0c8a05dc0c5869f0d120d040608b6d195e001204dc99712c609542d582050bd618a410c409592c6025440d88230b2202745a48806812b265c025804700be0184024805d012a1e1469040958b2229541ff8403100e265c12a85ab040a0864327809f05460ac45ca87fb0ffe16cc1d9875913862cca042c2b107a60e2a03bc291052501d62ea801480cf005446c40559282160a01ec8d500aa00f4440806700ee021445e82b1117a236c62b88d9116225d43a989631566228c03a84b2810b235402a88db11b229f4042407791b6236445883ab077a025441f8077117a021464b83ff146102165b0885680ef0ac45988be707fe1de442b4067807a015446a8067110101d626c8c8280cf236c28c88bd0a0a18ea01ec05518ae236446a88b105b60ee42d8875b0c62019c45e80750a0a00f442b8d0d096a2ca44cf81ff15ba20fc4d88bea807b315c46c88b1077216c43a9896311b6097c686803c80eb236445883b900aa315c46a85b10eb2292416d8af680cf236445883b900aa315c46a85b10eb2292416d88db0a322bda02ac8b111b2019c44088d50c3a015403a81050eb229242e688cf0a0e2bda03ac8bd035e00ac2fc406780aa187403388bd00e30ac40d7806b871a02d429d85f880cf173c02a88d90b9a019c388875911bd019e24d88d91162040c1518067077a02545f3883e80cf126c08182a3119e236446a85a511460b6c45885b100ce1d4c3ac87510eb61aec39289b90c6201ac25c807111262b745f68321169a0b2436282aa80e32f9c5ac8a6d107e0ffc079406b8e3a2924467848911aa141c41187af0fd6231c13487e917fe0734577891303ee15fc147806b02b606ca033c35b0a9625a202ac5d1139900f659485eb11b500ee41c8cbd111900962c9888a802f13944ad4015802e0c6c00a4017802a00ec42b802507b2005c07b84e711b6097c45e88c7090e05d42278c950d220a8c4b6871d163a1f4401e82b70609005e01d885701da005a012c03b10ae015407b88db117a05d40128aff0ed21a3c227402580aa009407b88db0076176c6014055802e173400a802500e900ee00a803b00aa1dc423980f700ce236a02ac0550075019e58080dc80ab009400a877100aa17742e780d28077231c01288b1123220fc01d856f19c20ff434d88db0d6203dc54388d48077009400a88c70302019c48c88250ba2176c01d85dd165100ee58088db079e22f4243803b001a1f8427381c905461c64470830480cf2464012805500ce17740694067918e03dc0334055907e224c4588add152615840de85d111b5005602a8857002a20fc440807100ee029418c84d7002e2ee43334077804a032446d805510ae005441f88bd160201dc06e88d50a32042a03bc071002a20fc052888080ab005441f8881004a01c44498055002e03dc46d8077001a021203bc055002e03dc00a883f11020094038889300ee1414042c8db007e22c41d688ed0ed2197c042407780aa) (ReplayFast.packedGroup 6 0x2144135818c812f025c0e341a7834e186c2ea87c0836716a445e41ad8b5208cc41985371a22069c443817b0c1622f20d3c8a50c9a00542ea8896833b0b4415040d9906a036444c41998baa166441c889d12b2193444685d7004617f413587f9074a2ba43584197950a236a0abc39102ad060e34c83ef167d05b60b685af181a08e40b685af087505ce01584b482db0e4c0b6417185622d620b6c5a70339059e00685e682cb00bc328415d8a2e1454030415b915a223c46c84290baa227a08fc59d0ea223cc00e811f158a020a084c0c100c100160028bc2805b00b4002810882b300b40028cae829700140168a828293001421c4143800a00b44914141805a001415d401d805a001400e413d805a00146bc413b800a361a09cc005030504be002802d17e90436002810c825700144e34123805a13c208fc02d149d042e002802d1701040e0028b7281f3001420740f1805a2b52076c02d000a116a072c02d0c450386002802d0649036e0168626818300b430f40b3805a00144734083805a001423a4081800a00b43254065805a0014032407d800a18b2038c0050c8501ae002862480c3001431f405f800a2a7202bc4e10661010610b88ba806300c41c24033927e2e52018c057005100be1058868805b00b43f180310fce168c378802f017601ac3df40318b961faa016c02d1372017c3e3802f00661fac2ea87cb06ea01841cf402d8cb61d8c03887c300be1f1c02087d700621f3c01687b70ee21eec56f87eb0baa18143e580cf0fcd00b6016802f029e0ec407040318ce601043eb8031005a344450087de80e31fac03882db00be1f1c01780330baa02743e587cf06ea01841d683970dd2270c177407180be1f1c02087d7005a00bc01987df1a221f3c1d687eb0baa182c3e581c106ea01843db83970dda19940f8405f80fa1edc02087d700be2c4c3e18071006200b41e2899d0fbe004c50080f10f9d01f602f8a150f76080c03887d3006200b40178175130d017e02f807d0fbe182c3f5407d80e21f4c3f385190af216a403e87cf00821f5c0fd861b0baa1f2c559876b149227f44ed8547166a1f0a038c0410fae135c0bd80b300e21eec13a869912c6265c525807f8d4e28a2038c5e100e201043eb8031005e0c6411987df0f6e1fac04e85d704521efa038c041168e1f5a020c081191a1c843508041006200bc117820b004601ae2eb87ea8083020c02087c7005a00cc3f1807f0b2a168c2d385a50fce1eec3e981af00e22fac3e187b7077e323438f86d105e60a8c0354083806200bc01980830b2a16640454083810601fe3f18031005e16cc3ac87510e3a01fa059c05f0fcd020e018802d005e1fac30587df140219cc48e807f91e6284c646404180fe1f2c1ba8031005e00cc02087e300c20e7c374871d0986020624787db0ba61faa030c4290101017e30287ea8083010403083ab07660ebc3e187cf00be1c6438e89930eb21fac04187d301661fd4151894717f216ca059c0b30b961f9a059c5050fa6146409d87df0aba0db43078588810701044c2405f808200c401984ab130a1f4a020c05f0fc60104040c7cf00fb02743f5404180821f4c03e87bb090e017c3f1808119fa0ec448c87b681030dd43e5807f8baa1faa020c05f0fc600c401984e109ca1f7c3e180410f9e0eb403f86c9123a26e4261859b0c79010602f87e309c21f7c04e804080fb00c401987d309561c8433e807c80ff1f0c1d682ee80fb1f4c018802d0fb9017e018803300fa1eec2d3805f0fa6250c255405f80c20ecc3e1807d0f76138c02f406180fa1eec2d3806080fb12e42d78c830f960dd4018802f006601f45c8859500c101f61db89bf0f6d018625c85af19061f2c1ba806080bf169c3ef84b90b5e320c3e5837509d60ac403083ab075e0edc3e787b7137a017c25a40618b6e27fc31e405f806614b43ed89431439017626e89d080ab28f4424404d81a22fbc4488bfd10fe31f40b78394809722bc450883d0c9a2242024c44b17d1001600280db103d011e2e98006800b0014674824f0fee175c41140058d6219dc02e805f00920184023804b000a059c040807d1af9001602480610096017c023805d0182190403f87f301b6207c0268005101501360ba8c89134a2c6a002c04900c2012c02f804700ba030432080b3103601fc3f985a701b6207c02a881709aa070c25980b3103601fc3f985a703b60a8c02480610096017c023805d01821904059881b00fe1fcc2d380db103e015440b89c3000a0ac43fd400580fa020c00282f70fde0ee4026880680ab0204041850900a9036e2e58822816702cc07c881e8167030403f87f300920184025805f008e017432080b30b56097c3c08ce88167018402f805d0096011c28289f3088501fe11283931036027c05987ef0206030440f80e5102e03b43a0833f0e7219dc32f808100fa01fc06d8c93044e0662081c393103603e606080f70ba2205c3fb80ed0e820cfc1358c9281db15e4003874681cb018402f805d0096011c02480dd063216a469040d98806193202ac0550b6503062e98822812b027400a40878b4601de0008d62809b150429a8b70800b0efc10e85b48003001402688d9132e09542d582050432030440787850fd60084000809512c6021c2f58323022e01dc5e140d385460e3a03bc0c10042258c04385ab04aa)))) (q (q (ReplayFast.packedGroup 6 0x1e0c052ccd70ff101fe001889701ee2624450404f962e069c54a4003814a16bc00a809d0c16000c423804f10e2139466f8825151e0ac41a3404f8006211c48c882f007e029400a860b113a013c44c8605114206044fd8782809f005404e88950006211c48c882f07760294305889d06c6135c01f85fb0375000e05280150c0a2284305889d013a01fc41780031106038404b876b10e229240274003814a005430288a100061dac524860b013a0c6c438804f8ba6013a001c07f014a005430288a104be16ac305889d013a22543c785eb04ca117447689790816141429c8871075a000c35880890179000e03e86590406097c2d5868f0d361b9c5148a1b12f6029c0b58003012604f203fc0a5002a1814450825f0b56182c44e809d112a1e3c068814f00fe220c6d883b1179e09c4139810f0bd611744768979081603c4282806b0a7203b4059887108ce0af437e86e71715043e00a809d112a029430288a10c161bbc44e407f802a027444a80a50c0a2284305889d078a01fc31880e10ed21a3c514809f07120c6c1ff877510e1038604e85d304c901fe12f85ab0eda1a4c03f85ea8197053c51040a5802a032c27080a502f6220a052c0cb01ee228436a809d112a029406584e107ba2a12065c0e11676032a070c89d0ba6226c2e588a10a121b5404e8895000e20bc66e87f911061acc00b8a4913da21c2065c5d311362264247809d112a2c7c0fb8870809f226c44a889d000e14244f640138026013c2e581cc809f05b400988d8809706840cf814a8027067400a80130096139c18d8c6709be174c2eb8007180e008c2b28d448097004c18d8c1d07b2170c2e48233009e012c1a9810f056e0e9c1d18307069217f409f846f08a2262c1fd8a948097004c18d8c1d07b2172402782330b86032c0cb8c670096175446d40cb821600d65758014802700542e580350ba6084c10b809d037e17540de85d70046004c06581b9000e07d43d5889110aa0c7c005873b0e6e1d042028725067e25c40e940cb802a172c01a8c1d11ca182c2708d40813320bc2148830806b00d41ee83ab002a175c01185cb013a1754009859915460264054824f019620b444289cb0ff209ac35887450d36223418c8bba819700d40098015013a175c01183dd0b9617541d58aa3015202642e985990b2e093c13580cb112a36ec0c18b368197008c135824f07ba0eac2cc859719ba1dec4178837080610a4070869b0dce2e3c115839509ae2b3a054c82b10de33744394035802a175c01185d30b9602742ea80130b2e246404c88e51a8e02a40ab8035177902a6448888b1396044201ac0150b96004c2eb809d123217542e9809911ca351c00380230b2e055c05488311152142401a40a98b2e005404e85cb1232175400985d70ba602644728d4702ae001c01180cb0152093c0ed8aa51431032e1d680150b96004c2eb809d123217542e9809911ca351c003859709ae24cc25885fb0a0a13244f682b7165a1ce204cc0e9162a05241d68aa30b52201403440578bea32a41c4402b83e22e641d6882a80270f1402b80cb0026067410c8217005602645b282110546262c54a83ff0232008c01f81b90b2a005404e85d3037e001c1dd836305ee1b2c3648963123a28341b9402b983a08d45a340138196004c0cc81af005605cc54a84b109ae069a0ccc0cb00ae005404e85d30bae001c01181991206077c0e581810151076e39c87370d36258c6628d1d0a1236bc20181da815320d443b80a91afd072e2ca81cb0d3a31941d08cc50a1227b439c873f0e3613040f7883483971654524871d1411066606583c5002a175c0118057013a004c2cc89330bf617f4529891502ee02e4092822f0d361ac40e5819911a5072e11480891079069e5858b64829321fc2d4887481d322bc2d488a48027015c00980cb002a172c633814910fe22ec0d3883c81972464065819d1839032e48c805701d2032c0cec5cb0029032e06580150396175c2d5880881970f14185819d1266186c2fd80490036032c52941cb90aa236c2eb8c2e80af0f1407b80571232307405ac8e50029015e07b83c500ae307405a82b7021e1afc26d81ca821f16642ca81ff0302130c39086a10456043c08cc5d70029043e68e85a918c102d61e283a700b2043c1d1405781ee0f1408c820100ae02d461b8a94843320f42d58826842f21fc2d58842842723342d5884e8423368c5b2420f952a2c5c04f8c9116c908361e283a713160892100c597183a08d401384e10eae25842d58d2283ff22cc2d488c483ef010c003871683eb16ac2018133199507ce48c8c1c83e30ec45cc41df8b2a163c46041db9132226c11e882e83a72c240a540fb8b32093407d8655050d073e1b1892a839b29f460641b390ea29d4530800a806b32f401a869c829316a443a8833002605220d3c8af18fa07bc39f867b1502127c310418f98ce16a4419810b08e6004c43a8149914a07bc1b1873f0d6a2a042f18d6a821716a44198b15036602740d3404b962a22ec04a883d018622843d585990b2e22bc0258bfd178a0ec46d0840514761b943768355066e264c33286a1061207c4117810b0546063c0a484a6839706b40cb41c78baa2a8a0dfc8af0b5621220dec8a10b56211a0dcc8d30b5621420dbc6bd111906d641689a910dd04964558873153620c401f8124831b) (q (ReplayFast.packedGroup 6 0xb3c305801880df0674004404181b61a0a004c8db008203b44c2800880830024575800907b2010407685c900de2314469810f013a22bc11a85db019901be02080ed001202741f181f30b9208cc037410f80120f6402080ed150a3512020c5d3001204e43b8810f0c161cac0204139821e182c004809d115e1754001883d178a04e4239889107623684376866513e22eda09cc009046a1dca087cadf001103b600484e509ce174c60384df198103360c0802311f20e82037c8d303f623140c088bb090e22bc3d58855187e080c4858b9f0cf2153c33a867312da09fc4c98997123a23cc3598a171436086c261818b13c6146c12e828d011a04e2020c0071a29002604e88af0baa000c43f800900822ff44488375075a033427084db00dd0336004860b0b860f740208891013a22bc43f83ad038d01be45d88c503022912020c00900de151c02685d7004603342708040819b1334004406f8012182c0bd806f0012013446285d3119a123c2eb80230c16180c66a844d0012138445d804d118a175c305887f1a3a24e442a8a15041901be00484e11176013446285d3119a123c2eb80230c1621fc3008d1d196624e415b885507460ea40378a150b8203346688222809b182c04e84db0ac627041b881fc8013234c43f804d001222ec04e88af107a0eec63e85d50006174c4668007180e15f439b873f0e4a18c40e78502809b013446285d3119a123c003887f11a6027438b88ae809b027445788d310fe013445d891910aa2b6c2e988cc8013027441e8bc5009a0274457887f0776234c63e85d50006231400484bd07fe22441078b170cc20a8c1c0404d90fe027463e84d7115e1754001810f11220eb425982a3009a20f458286c913723682026c4d7021e03b41a88177013a22bc43f8891075a1754001837517fa234c63e88550f5607ec258850513b601340b787390e7e0ae452b86770c6203140ca86f51632050a087c0ed10aa135c04e83c5069e079c15b82d10bae008c124810f0036012465281890ae6294a087c87f115e20f41dd8ba081db135c43f809d115e175418c88d318fa246441e803f07762a8c0dd85fb02f5026646b88cb11a2230c247854908a5015603a80550e72034c56e860b013203b402389fc81db01d40698add0c16026428485d30291015603a8add0ba6034c03a8add0c16015404cc1b7115501560a480d300ea2b7430580070d36000c2f0850901da272c20183e9080e102404c87b100a90266069807515ba182c00381490a12043c3c98919013201d40018433086a052428481fb01a62b74305800713fa2abc39b82610e4a018427d8081018616745b7410f8b2a13ec3928d4c81db052428481fb01a601d456e860b000e03b42ca801309f61c9439b844881db05240fd80d300ea2b7430580070b2620743b540dd89b6037410f40d382ae03b4069842700ea2b742eb802319561714087860302d6059c06e84cb046a079458781fc82d7008c127874d03da2bac2c5410f95ba151c2b18167030206a206ec319035a0372076c015021e059c2ea815701da008c12780d30bc205ac0c98ae11a8d05ae2f086e3187601520b3c8a701e22222087c15709de001c0768023021e175400181670baa055c0768023021e178459d816b0cc6351a0b5c00309de001c01185e10b2a004c27d87270e521a6c3b58daf1396100c6dd4167849e20142d4848917aa0fbc48741578292052e2e98014829322a4078888a821f034c282810f1156146425888a4821f141406981b70a3203c4258888681e310a400a85d50005034e00a80d30bc2175400184290806175c01180f109b613842e98889162a18640b340f181a6175c01185d50006100c21481b701e221bc1b18047021e1424088c5d31115043e4da8dae81e3178426f85be81a7034c076c5dd0bae2b72069c0150046093c07688a701a6229c24785d3115103b62ea84db09ae22ac40281fb008e1ada069c0d303a222aa069c88509ce32d443940b190920004053c6991a3d01fe6138c44804b0eac2d788dd0f4a00941d7807f114a0ac4053838b016214ec25a40a78b5e237401283af00fe22943da87a1075630ac2d382b116620ffc53d8a2480ff00941d780a7115616bc3da87a10b4e0eac0ba851d01da03c46158519146201fc25383ff013e034a078c025075e16bc3da87a10b4e126c05388ab0a3a17346b940ed8b5e1ed410187a0814f16bc3da87a1040600941d780a70b9622c2053c5af0f6a1e8401283af11ba30ac05385bd1149029e053817501c3097c47840a7932e35ba03fc17512a6237a012c5af0f4a23741d58025137e1e82012c203004a221c0ba84d300fe2c442ed824910b501fe2d38bc90b6500962d382b116621ee41ff898509c622342d9875312c6009425a405d8b4e097c10a8b7d013e12a41518386804b14ec29680251121014e26e856300ba0712001c0150006172c4504003802a174c03f889d0006225c28c8015013a225444d80070912014c42389fd0e721cdc32f821f0466072441782251106027c13b405380fe001c44e800300a6225a03fc07f108e03dc45080150006225c2e986d511361e144a58c8880ff02f401180a709ce21c4001889700fe226424380f711420054305809d112a0294659882f0582285444140bd84761b52053c07f113203dc45080150c16027444a8193105e) (ReplayFast.packedGroup 6 0xfa015c5d50005004e01a803b00320674004804d009e00542ea80d9012a006401d8035033a0024026804f0232008c00a85d50006100c02a808b1532016c01586f30dca0fcc0098100809b005401a803b012a01bc05a8167009901be0ce803b006a002400c85d50006100c04a81190046022c1c880f1015203546a340358636052c01d80190232008c01a88b3106a09ac03780f7024a0022037c8bf000e23046c18d12806b00d401d814b1522001c506811918d2008a02dc11900461a6c1ab805a809b006443b88c101a620d2025c605002900ee0ce803a807f13f402584fa807700ec00c80950232008c004803f009a21bc02a891902fe093c416888d077606d4382833f1619013600a89190baa000c06e806f0baa01341e2800309ae037400485c7031e01a2026cce301ba01342ea800312c201be004801908060464011824f00d2165c009806f01121e42037c11900461ac4357869b0d7602ec2bb83f280d3002400c8403012a04640118b3901d625ba026c09501bd00fe3b8803f02fe11ca01fc771001200ec00c80950232008c4168adf0e5605fc30d810b0baa2e0c001403b80ea052c48c8003003200ec1d883ad106e20ac0bf872b17de00fc419403b823200ec00c80f1072201a4001802302fe013441b803f17dd01361ba8cf68077000c1ba801901e20e4408c80230b5e0c64395803b14ae27d462880d717de013407380088077000c00c80f10722046401185af0dda1b9c35086fd0076019c2e580090806067a026c20b049e142420180fd0bd900fe08c8023041615e4283800713fa1ce439b81390331006604a81190046029c068804d115600644428dbb0d361ac4044806e803304640118095009a22ac2d780670032229c570824f016100662d78067012a013445580a701a2209408c8023003221cc01f83c501d204dc26b81770d8627ec0044137878a03a426b89330bf6132a074c5d30b9600240748136809b055c026801482ff03dc06ec0dd00110136575804d009d055e04a80f70012029c0688119110a015400a85d500062bac1ba8873076a2cda09cc013194104de4558119004622a40038ba6814f067405340e78b96019a053c0951062002407380a70d5e229c48c81bf07ba046401180891156136c5428062814f025400484b90232029c073c09510620464011800112322122065c5d50006025408c80230196059c4448877109a20d41d6814f01a6230407b800908061a5a069c579131e003c45940cb8baa0254065884510de20b41dd814f01a622342e586f681a7175404a8119004603dc30580091396034c34b40cb8baa000c21480cb01ce0eb4160813717de209c07b826d001104de2ea800314ce1ba438e89c305820eb40a78137001203dc01f82f50b9a2c0c0038924826f0eb451c40e788520464011887b108620ac07b82490762053c004821708062882065c5d5000610a408c80230b960024127840301aa20ac10b83b1019502d604a804f1182229c08c80230b5e09ac033800f09d222cc05a86af12c605fc05840b583f604640118afb053221346718834809f013c1e280b4809f03dc00480950232008c027891901ce229c41a812583fe2e0c0ab40e7872202960458014809f03dc04a81190046013c4af860b183d013e07b8009072216bc11a804f07fe019c045860b027102762ec8002809f0f141c48b1701ce013a045c5d3014a109c0c0809d0232008c09283c5122a2ddc05c82b70116001c63484c48117060408c802304162394548808a824b0464011805504d6002407b8136814b174c05280b18b960022052c09d0232008c0528885024a20c448c80b0824b0f1404e85e10302046401180d1009e0ffc1ab824f024a1a644728963001a03a42f740a58232008c0d080a5078a046401185d500060d5c127869915c2064c5f788e50019068608c80230342211448c80a51059068608c802300021a6462441958bae019a06cc0d9111104b61a7827d03d101660e0812c80530f140ca838b00520a7402c419f88c2118c1b18b6683331b9c1ba8da10ce2122441b4197967608d45ec4195878a29720c9c9630d76100c559818b8b2e062600983f2830f2acc2f4825f1091060e00f8021042904260118868819b0c4c187810881230244066417b829e2814234842705c505ce1e18b4e82db082406d40038006211c0b686d480a70db43078052817f02fc040416f84e602ca001c00314f905b61248003113e09ac0b6800314ca227a0b6c7530ea21d744cb88f3067e0b7c494416b8926036a0abc8c70baa226207fc403148503f63b487630d461ae41fa83f301fa03fc0098313062219c424b815882931e9c607885304aa17bc3b487630ce21a8c1bc837b04822d5407e81a302b104a60c38271045500e63ae833f0ea223cc1398127050d00b62bd802d050a04a4145400f807220d42e5809d114e175444c88c50806003a01cc5cb12322134460809d114e175444c88c50806292c3b58a49063621dc00585d30071003e04e88a7118a003c1dd887715f22612007c09d114e053c460800f08d21dd4256898510ed003e46086fd0df61bfc53789630e4a292400788bf000e164c2848595002613ea007c09d114e14a429c887706c6003a09cc8b312e608cc515884c821f138c15883d306da35c2076c48502aa32b2066c08d0459006626f8b13079e))) (q (q (ReplayFast.packedGroup 6 0x2404a80890b4e215a044c3fd001216d43a888f3151101ee03385cd14be0224004807b013e028e2e8881510ae028c4364089801202542dc875111e6215c44980891511028e1248906811716e43a889b91102224c15e8433157d022646a80670b4e22046c2875113720ecc467837504e2022c044854b062210cc15e83590689022e0988bde81130dd403385a71b0a1d444dc875914921d4c4cb83b30f5e02cc04082030bee0fe407280c507320e6c1fb808904ba028c483408980c20514081403f8406359201dc27102dd00d60918a2301b5004e00485050026006c08d82cb0076008c03385d70212000434c81c3011100be073803a8037004c282808b059603aa009c06701fe012c08f8019091e019c015802f01ee005c02785050b9600ec201801300520dd401a86870d12006a01ac029014e013c0c586f30dce006e53380348027019c01585cb0076012c017811f0032004c02c812d024a013c00d814f0b2e100c247804d04d61fe4358803f01f61a6c216842b02ba04a4040412d878e2f9c5e6832f186e03ba009c02b009e172c01d84030bae004a092c5d70211047e07b80170a0a070c08dc06701ff02d42e5803a806b251401a402f80ce175c01740618a1a142c03040fd824601c207bc0670936172c04540eb8096010c2838016816b012c2848042802b174c00880230b9601642d9875312c6215400a86f88023043c2b1801101fa13542508d808023043c008884901ee21440298011109203dc428860f021e175c2b180fd09aa03246c080eb0d02079413c80b5004d03f62eb88410ba6008c03f884b0b661d4c4b181ab001a365a07bc5cb01ee15e442a85d3026503de01180fd0b6625942e588550bd200562eb82588023043c011802b01ee210c07f811b1096005426e85b310a21d4c4b1801103550056015811f108a0dd422b8023004a046c08780f7108603fc00a85d311d627e208fc10f01ee210c1678be50ae6132208dc10f01ee362a07fc72b00fd03de01183b908ae172c02c885500af16d408c8752802b008c015805710a2172c42a8015108603fc07b40158046115c02b88510056172c00a88551462212c395810e80af043c01184570b32158c02b87530b96215408cc5d70005015e01184570b6a0ee40b18056821f213401185d7108203f4620410b891e1c245f94101891e154c49d40d5821e03546b640fd8b96016207bc5d3109d03ce0c08ccd18dd031e063811e80d301a40c340f18b2a078a077c3e7084901b603689c481d70b5416c40038b46000a074c5a31449037e4fb803a81bb2f0403340d98042050a06bc11b00cd03561ed89bc81a70f5c3d640cb993a00ea064c56311e902ee4a7804c816b110407940b192ba0132054cc6d0095001e003814880ff001c03f40a7800e056a052c00702c902660038098807b001c01e402f800e00ba04bc0070fa9025600382208117001c6ae4089800e32da03cc00701dd01d60038c7a80df001c614406d800e315a034c007181d016e0038aa080b3001c6064057800e1e8202ac0070f99013e00388ac809b001c3d3404b800e232a023c007046d010e00388d08077001c46b4035800e21f2014c007111d008e00388528037001c41d4019800e230a00bc0071171005642a84031091003e161800f1909004e00388690f1232da001c9630baa000c12c893d10be0324424400f83b2155a005c0070e3625f42d98d94801329f4003c015000e00ec0098019012a046401185d500060634005800f0e56135c0cb86050012096402a8403096214140c986af0df6120450580291089003e01d8013000e046401180950baa0634007884b008602c2007c03b0026001c08c8023012a17540c6824914ea046401186af000202c2005c00b0076004c0038119004602542ea818d109a09ac57d800f1335002e01d8013000e046401180950baa01640c64007800e005c1c884b90149001e00b80b50016001c1e280131266135c00d80030052002402b8256805304640118249007600642d5800117061abc53a8bee803700ec04a85d50b9e186a005c007078a00ec0098095109a24cc025861b0056004c26b8169078a0d3c0f382d1025a24cc01d8851012a006408c80230012186c2018049003629e403981e1194a06c409940078052004c4258017108600ec4288119004609ac00c81fb0086002402389e31746173c00185cd0232008c009803b10a21dfc00c8007109e2efc47580350015011e01d80190b5e1acc52480470015010e08c806c8053005c01d80190232008c026804317de22dc014814f0b5a027c3c6404d8232008c124826b002e00ec00c85af15f61ac4347819b0366011e0238066802f004c08c88150076008c026835304d6013c4af8017046a010c02d884d029a22ca02dc03b0026013c4af82350086005402cc0b100260464011825915c1013e009801506a60464011826b009a1754001803b0032181400480691872100c4ef8042809b00541e7803b0026025402689610d8608d404b8c1c809b005400984e50b96307201fc6b10d5e19c435d8188807700ec00a860b0026016201dc095007603dc00480130232008c03185ab0026215a01dcaeb00760f141ee80130196006201dc0f7001200642ea800308062bac009811904b2239453b804f0ba600342f787690d3601e41ba8c488027246400940358e46) (ReplayFast.packedGroup 6 0x1400780110ba600ac00b8059004a02f4074820301be123c0eb80d50189009600285d70049009e1018d5b0c52306a012c00f002e006c00280110ba600ac02c8259004a0354013402581aa0092013c5b50ada1d4c3ac875112c6265c000871d13721794058886310ca216442d815d058224bc55f8ce5086a0202012c07700c9006e002800f002e009400d80df000a003c2eb8a630ba603a421f895507820e8c05c82b701e5006e002800f002e006c012c56309aa03244e0868101c6014200dc005001e183c2eb843f003632ac002843f002e03541e080b70745006e0078005087e183c2eb8cab079a096400b80d507460b5c1b78a0f13ce0ffc04f8a4d03b9003e002802b002e016400785631b020adc00d80250b6a1d444dc8027017a2fb406e402780b2009402b401b802e001400780c902ee0164355801b00aa16d43a9875111e6009c2eb80ea804f0464002401b801e005c00285631b02135401b8afd0d560f1c024807313a634040558078801f001400885d30056016400780250b6a1d4c00d82031482100c44283750175006e01580bd01d2037c1ba848f01b5003e00280110ba600ac00b8059001e009c4d780e901fe037406f80cb01ce123c2da80db0eb21d6c2cf837b06f21c744c6801b018a04040188401080a060406c89e0806316d43ad8631131a1d4447987590e3a028c0bd805f0985006e0b9801b013e25aa013c00f000a00442e9802b002e0164412801b004e01542da80890ea61d643a889630e3a23cc01880cf114d00c64b1820300d201642f2815d0a2a145c0228ce501360614558822f0aa602fa00dc4e3078605cc158817102420c241b48030801f001400885d300b2006c07480df040606042d987590ea21c74479800f18dd006e06880050022174c01580170036009c0228877012e229a022c0590b661d4c4b1899700d2179410189d902761b7c32b8c9b1451009e4548403004d006e271801a804f02a4520401b8562006a003c059005e17bc3b186a30ed61ca4084804d0032123c38680a5000e0dec1bc812f01ca068c12283f10a01003e11782b701722722002c00f002e001426a809d00c61cac58380470066009c0838330804f009c04a805900de019c4498881107e233c4ba8a4104be030c10181910ea6101c1fc8aa901420362019c72b008a01b40a9803280db13541eb8bcb02aa0cc2019c72b008a0f5c26a8331006604fc0694065822a2162007c017000a018c1e0800f08820e9409a803389aa070c08d8586801f13541e08767138234c40e185410a6a02b4019400580ce027400b805900da045c0378857093615e446387af1126220412f837505820ecc6c28c1b0ada1d4c3ac87510eba101c2048963132e1c744dc833f125e277421a8005010602cc032808100d61cc40ae80f1001d001612f810b03b203c4002406d80c60164037885704be16cc60d875307fe265c1e08389013e01b208dc41f0661045e03180d5002d03be04a8d2f0ad90276033805900de215c2d987530002027204bc40307722902031c06700b2018c03788b110ae097c60d84030da9006e1e387b91a31005e0068017004603bc2e980970036175c4eb810881df00340334031806203ba082c03118e1032e01880ca813300c404c41038062051a07fc031178901b6018806c81fb00c463f40fb806235ea07bc0310fc903b60188c1680b300c402c40eb80620e82074c0311199039e018883c81c300c446940df8062231206ec031115d0316018887e817b00c4448409d817a21b2007c6d70686003c03d409b932e1b7c51780fc80df00c446d400d801a174c04d800d002a00c403785b30ea6258c062409b80620274006801500de16cc3a98963013623b206dc75304061b5a04ec031001a005461f809d04ba134a04ec031002a174c6438c3f11be1d4c4c98c09132e1d4446680df0a2614443d5802b00de01f403886590d82080c01f83f90ca2326c155812302f2075202ec51f080e03a2006c03110ae236c45e809d1162003444081050ea6264c4b1899712f200c446d88bd16f21ebc03781750d9a122c038807b01c1003616d8031013a22c43d788bd11b6017442b806f02ea237c3a9899312c62de44bc86cd00e21b040068aac813b00c402e88bd11b6215c31984570a4a148c05e8259102a306c48380d7003e03e202ec8bd0062215c03788db0f6600c446d88df0ea6258c5bc87af13261b342f28071132e05d412f805d149612744788403095201ec45882a507a62202006c09d0019035e1338c1b022e241a062c0311176003447640bb914e1b7c45440a780d600ec059817d0455028e216812708c5023e0f5816b0dad022605d877e80ff08141248b53125101ee103816c8063172c2e8800901ae172c20e803107ae01fc03d861506da03b203dc07f00620f5c20e89490b9a01ea03fc0670062107403f8b57013e0024051407f8b9a002442b87af1102233c44985a71b0a080c1d987530ea21a94479897b0ba20ff452f886d03ae0ddc4f2808b0492125c062815880f72d7406e4031883a00c41e9807b0c2a0db45a08485023a0e2203dc0670062107403d85cd02e22d641518bc080f71734018800914be252403f8857117a20fc46788930912080c1db808e806301ec2e880310112019a018c615083a00c429885f880630f0420e83850c2a00c414e829e8113)) (q (ReplayFast.packedGroup 5 0xc02c800501c216cc3ae833f14c6092453a40038022001c015800b00060034395825f000a01642d98c1b00ba1d4c3a8875d080610244b1899713720cfc22e80af001e01f403581110ba619bc1ba84bf03f60dfc1d9820300720a2c01d815101860d02008c00b00060034003872b04be001402c87af007a220444984571b0a0ecc1018c1b01ae1d4401c87330ada23cc28f80f90116029a005c003001a001c395825f000a01643d188d5111a21ec015820306ea0ecc2da8a410ea61d4401c84070812258c4cb86d711e626e42e9844f01e2058446484950279000e00185d704be001401e83c1004d000e002800b102a097c001400b91aa1ebc086886c800f005c0878007040600640028043005e01d4026802b00b2004411d85db016a012c04c88ed091e15243b48671155e1c6c005837b03f22ac40d280350d050046003800500b600ba003c017021e00ac0028059000e26bc06f80e114ca080c00980bd06ea0042009c005000e038400b810f01be29943ac871d04060164015875303d61c944d780130492096c12e8a630bb6040c074801b15620dec06680c100c203da009c00701be005c0878203000a29943a888f302521d6438e89af001a241c01c809f02e60314009810301fa006c55880930281004e00380df002e043c1018a650ea223cc094805900561d4c0f586a5132e26bc27785db14c60414075807f012206140204007800e175c00b400780b2001c009879b10c604ac2d94013800e205400b810f04be004c001ca651836356c3a983ff013e2e540014007802e043c002800680371d6438e80df002e043c0028059020603f407d84bb01b5004e00b810f04be0034015805914ca017460d87530eb21d742048963132e000400187650e3a0cfc22e818310b6004c0388375190a01ec6ad808f013e0234042815f10b1005e033800500de215c46388d50f5e299412f82030ea61d643a8875d0072306c06b896314921c74479833f08ba23b4094851f002601ac0598181067229fa009c0f5005a044c035401183021d4c3a8801d0dae23cc2a780c7045d003e00f8021007d001e0438866800b00140088017001e00bc00380c902ee175c08480010d322a6a003c00f005e01d400285d30026012c00882030056016400c848f000e00a41ba86510ec617a2003c005001e00bc00880070bae0424000826b0d320b144f24007800a174c007804b005e01d40098011040600ac02784030bae001a007c0050056005c007801b004a158c0648d8102ee0adc0298033018a02f41ba803101ce2e740764031801e006c01880248067001400b80530bae09640778031802e011c01940258036) (ReplayFast.packedGroup 1 0x12000400181948003000c0028043004600bc084800104d61abc57d40038006005442b4003800e000c2eb806e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h27 h32 h52 h59 h61 h63 h64 h82 h84 h89 h91 h94 h96 h106 h122 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u32 (R u27 (R u20 Z1380 20) 27) 32)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1215 u84 84) u96 96),Z2331,(R u125 Z3253 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4112 u63 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1595 32),Z2485,Z3519⟩,⟨(R Z602 u5 5),Z1847,(R Z2725 u61 61),Z3762⟩,⟨(R u27 (R u20 Z907 20) 27),(R u106 Z2158 106),(R (R Z2884 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4012,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u106 Z2372 106),Z3318⟩,⟨⟨Z424,Z4138,Z424,Z424⟩,(R (R Z1687 u105 105) u113 113),Z2560,Z3579⟩,⟨(R u70 Z677 70),(R u6 Z1923 6),Z2768,Z3792⟩,⟨Z1019,Z2214,(R (R (R u57 Z2929 57) u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨Z163,Z4049,Z163,Z163⟩,(R Z1451 u61 61),Z2415,Z3373⟩,⟨⟨Z481,Z4154,Z481,Z481⟩,Z1754,(R (R Z2616 u52 52) u59 59),Z3635⟩,⟨(R u71 Z732 71),(R u7 Z1976 7),Z2801,Z3832⟩,⟨(R u6 Z1077 6),(R u106 Z2250 106),Z3098,Z3952⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4083,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1496 32),(R Z2456 u64 64),Z3436⟩,⟨(R Z552 u28 28),Z1803,Z2684,Z3697⟩,⟨(R u1 Z802 1),Z2025,Z2836,Z3868⟩,⟨(R u71 Z1146 71),Z2268,Z3158,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1226 57),Z2339,Z3293⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4126,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2493 57),Z3542⟩,⟨(R u6 Z638 6),Z1851,Z2755,Z3774⟩,⟨Z937,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2906,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4018,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R u27 Z1343 27) u28 28),Z2383,Z3323⟩,⟨⟨(R Z446 u42 42),Z4142,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1705,(R Z2565 u52 52),Z3596⟩,⟨(R u7 Z694 7),(R u70 Z1944 70),Z2780,Z3806⟩,⟨Z1032,(R (R Z2222 u105 105) u123 123),(R u57 Z2951 57),Z3934⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4055,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1482 32),Z2421,Z3380⟩,⟨⟨Z504,Z4158,Z504,Z504⟩,Z1769,(R (R Z2641 u113 113) u123 123),Z3652⟩,⟨(R u32 Z749 32),(R u71 Z1993 71),Z2807,Z3839⟩,⟨Z1110,Z2254,(R (R Z3102 u122 122) u123 123),Z3960⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4087,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1534,(R Z2461 u64 64),Z3446⟩,⟨Z559,Z1814,(R Z2696 u84 84),Z3721⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),Z2049,Z2840,Z3876⟩,⟨(R u71 Z1156 71),Z2278,(R (R Z3180 u61 61) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1269,(R u106 Z2356 106),Z3301⟩,⟨⟨(R u1 Z376 1),Z4130,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u1 Z1649 1),(R u57 Z2502 57),Z3568⟩,⟨(R u6 Z647 6),Z1866,Z2759,Z3780⟩,⟨(R u20 Z963 20),Z2170,Z2910,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2389,Z3331⟩,⟨⟨(R u106 Z460 106),(R Z4146 u63 63),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u106 Z1733 106),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3616⟩,⟨(R u7 Z706 7),(R u70 Z1950 70),Z2790,Z3824⟩,⟨Z1043,Z2230,(R (R (R Z3073 u52 52) u59 59) u64 64),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4059,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1486,Z2432,Z3388⟩,⟨⟨Z527,Z4162,Z527,Z527⟩,Z1786,(R Z2645 u123 123),Z3658⟩,⟨Z761,(R u71 Z2003 71),Z2813,Z3858⟩,⟨(R u7 Z1122 7),Z2259,(R u125 (R u121 Z3138 121) 125),Z3964⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4104,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2467,Z3483⟩,⟨Z575,(R Z1822 u52 52),Z2703,Z3735⟩,⟨(R u20 Z856 20),Z2060,Z2849,Z3881⟩,⟨(R u20 Z1170 20),Z2294,(R Z3184 u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1292 u28 28),(R u106 Z2362 106),(R Z3312 u96 96)⟩,⟨⟨(R u65 Z396 65),Z4134,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u1 Z1659 1),Z2511,Z3574⟩,⟨(R u6 Z653 6),(R u6 Z1912 6),Z2764,Z3786⟩,⟨(R (R (R u20 Z976 20) u28 28) u52 52),(R Z2193 u59 59),(R u57 Z2918 57),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4028,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2411,Z3339⟩,⟨⟨Z474,Z4150,Z474,Z474⟩,Z1748,Z2594,Z3620⟩,⟨(R u71 Z721 71),(R u7 Z1965 7),Z2794,Z3828⟩,⟨(R u6 Z1069 6),Z2240,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3944⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4078,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1491,Z2436,Z3417⟩,⟨⟨Z540,(R Z4166 u63 63),Z540,Z540⟩,Z1796,Z2676,Z3680⟩,⟨(R Z789 u96 96),Z2017,(R Z2832 u63 63),Z3862⟩,⟨(R u7 Z1129 7),(R u106 Z2263 106),(R u125 (R u121 Z3148 121) 125),Z3968⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4108,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1581 u91 91) u96 96),Z2477,Z3512⟩,⟨Z583,Z1828,Z2713,Z3758⟩,⟨(R u27 (R u20 Z900 20) 27),(R u57 Z2081 57),Z2859,Z3901⟩,⟨(R u32 Z1178 32),(R Z2302 u61 61),(R (R Z3210 u94 94) u122 122),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3997,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 (R u27 Z1220 27) 57),Z2332,(R Z3262 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4123,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R Z1608 u28 28) 32),Z2486,Z3521⟩,⟨(R Z627 u69 69),Z1848,(R u125 Z2728 125),Z3763⟩,⟨Z911,(R u106 Z2161 106),(R (R Z2885 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4013 u63 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2374 106),Z3319⟩,⟨⟨Z427,(R Z4139 u63 63),Z427,Z427⟩,Z1693,(R Z2562 u52 52),Z3589⟩,⟨Z686,(R u6 Z1925 6),Z2770,Z3801⟩,⟨Z1022,(R (R Z2217 u105 105) u123 123),(R u57 Z2947 57),Z3931⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4051,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1452 u61 61),Z2416,Z3375⟩,⟨⟨(R u27 Z484 27),Z4155,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1760,(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z739,(R u7 Z1978 7),Z2803,Z3833⟩,⟨Z1079,(R u106 Z2251 106),(R (R Z3099 u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4084,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1497 32),(R Z2458 u64 64),Z3437⟩,⟨(R Z553 u28 28),Z1806,Z2685,Z3716⟩,⟨(R u1 Z804 1),Z2028,Z2837,Z3873⟩,⟨(R u71 Z1152 71),Z2269,Z3176,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u27 Z1229 27) 57),Z2343,Z3295⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4127,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2496 57),Z3563⟩,⟨(R u6 Z641 6),Z1852,Z2756,Z3775⟩,⟨(R (R Z945 u84 84) u91 91),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2907,Z3919⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2384,Z3325⟩,⟨⟨(R u106 Z451 106),Z4143,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1715 u42 42),(R Z2567 u52 52),Z3613⟩,⟨(R u7 Z697 7),(R u70 Z1946 70),Z2784,Z3816⟩,⟨Z1035,Z2223,(R u57 Z2953 57),Z3935⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4056,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1483 32),Z2425,Z3382⟩,⟨⟨Z507,Z4159,Z507,Z507⟩,Z1772,(R (R Z2642 u113 113) u123 123),Z3653⟩,⟨(R u32 Z751 32),(R u71 Z1994 71),Z2809,Z3840⟩,⟨(R u7 Z1113 7),Z2255,(R u125 (R u121 Z3132 121) 125),Z3961⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4088,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2462,Z3469⟩,⟨Z565,Z1817,(R Z2698 u84 84),Z3722⟩,⟨(R u20 Z847 20),Z2051,Z2841,Z3877⟩,⟨Z1158,Z2281,(R (R Z3181 u61 61) u64 64),(R Z3977 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1286,Z2358,Z3302⟩,⟨⟨(R u1 Z377 1),(R Z4131 u63 63),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u1 Z1650 1),(R u57 Z2503 57),Z3569⟩,⟨(R u6 Z648 6),Z1869,Z2760,Z3782⟩,⟨(R (R u20 Z972 20) u28 28),Z2185,Z2911,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1417,Z2393,Z3333⟩,⟨⟨(R u106 Z463 106),Z4147,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u106 Z1736 106),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3617⟩,⟨(R u71 Z714 71),(R u70 Z1951 70),Z2791,Z3825⟩,⟨(R u6 Z1060 6),Z2231,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z3940⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4060,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1487,Z2433,Z3390⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,Z1789,(R (R Z2646 u113 113) u123 123),Z3660⟩,⟨Z772,(R u71 Z2004 71),Z2818,Z3859⟩,⟨(R u7 Z1124 7),(R u106 Z2260 106),(R u125 (R u121 Z3142 121) 125),Z3965⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4105,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2469,Z3508⟩,⟨Z577,(R Z1823 u52 52),Z2704,Z3737⟩,⟨(R u20 Z858 20),Z2061,Z2850,Z3896⟩,⟨(R u32 Z1172 32),(R Z2297 u61 61),(R u125 Z3186 125),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,(R Z1293 u28 28),(R u106 Z2366 106),(R Z3314 u96 96)⟩,⟨⟨(R u65 Z399 65),Z4135,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1661,Z2541,Z3575⟩,⟨(R u70 Z664 70),(R u6 Z1915 6),Z2765,Z3787⟩,⟨(R (R (R u20 Z977 20) u28 28) u52 52),(R Z2194 u59 59),(R u57 Z2926 57),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1428,Z2412,Z3341⟩,⟨⟨(R u27 Z477 27),Z4151,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1749,Z2610,Z3625⟩,⟨(R u71 Z723 71),(R u7 Z1967 7),Z2796,Z3829⟩,⟨(R u6 Z1073 6),Z2241,Z3095,Z3947⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4080,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1492 32),Z2437,Z3432⟩,⟨⟨(R Z548 u28 28),(R Z4167 u63 63),(R Z548 u28 28),(R Z548 u28 28)⟩,Z1799,Z2678,Z3689⟩,⟨(R u1 Z795 1),Z2019,Z2833,Z3863⟩,⟨(R u7 Z1130 7),(R u106 Z2264 106),(R u125 (R u121 Z3149 121) 125),Z3969⟩⟩,⟨⟨⟨Z315,Z4109,Z315,Z315⟩,(R (R Z1582 u91 91) u96 96),Z2482,Z3514⟩,⟨Z590,Z1830,(R Z2721 u61 61),Z3759⟩,⟨(R u20 Z902 20),(R u57 Z2083 57),Z2863,Z3903⟩,⟨(R u32 (R u20 Z1181 20) 32),(R u125 Z2305 125),(R u125 Z3239 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1223 57),Z2333,Z3291⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4124,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2487,Z3524⟩,⟨(R Z628 u69 69),Z1849,Z2753,Z3764⟩,⟨(R u27 Z913 27),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2891,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4014 u63 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2379,Z3320⟩,⟨⟨Z433,Z4140,Z433,Z433⟩,Z1696,(R Z2563 u52 52),Z3591⟩,⟨(R u7 Z688 7),Z1926,Z2771,Z3803⟩,⟨(R Z1025 u5 5),(R (R Z2219 u105 105) u123 123),(R u57 Z2948 57),Z3932⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4053,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1453 u61 61),Z2418,Z3376⟩,⟨⟨(R u27 Z490 27),Z4156,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1763,(R (R Z2619 u52 52) u59 59),Z3642⟩,⟨(R u32 Z745 32),Z1979,Z2804,Z3835⟩,⟨(R u70 Z1099 70),(R u106 Z2252 106),(R (R Z3100 u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4085,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1499,(R Z2459 u64 64),Z3439⟩,⟨Z554,Z1810,Z2687,Z3718⟩,⟨(R u1 Z806 1),Z2033,Z2838,Z3874⟩,⟨(R u71 Z1153 71),Z2274,Z3178,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1231 27) 57),Z2345,Z3296⟩,⟨⟨(R u1 Z370 1),Z4128,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u1 Z1644 1),(R u57 Z2497 57),Z3564⟩,⟨(R u6 Z642 6),Z1857,Z2757,Z3776⟩,⟨(R u20 Z952 20),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2908,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2386,Z3327⟩,⟨⟨(R u106 Z454 106),Z4144,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1718 u42 42),Z2579,Z3614⟩,⟨(R u7 Z701 7),(R u70 Z1947 70),Z2785,Z3817⟩,⟨Z1037,Z2228,(R u57 Z2955 57),Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4057,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1484 32),Z2427,Z3384⟩,⟨⟨(R Z521 u91 91),Z4160,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1778,(R Z2643 u113 113),Z3654⟩,⟨(R u32 Z755 32),(R u71 Z1997 71),Z2810,Z3841⟩,⟨(R u7 Z1116 7),Z2256,(R u125 (R u121 Z3136 121) 125),Z3962⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4089 u63 63),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1536 32),Z2464,Z3470⟩,⟨Z567,(R Z1820 u52 52),(R Z2699 u84 84),Z3724⟩,⟨(R u20 Z849 20),Z2054,Z2843,Z3878⟩,⟨Z1163,Z2283,(R (R Z3182 u61 61) u64 64),(R Z3978 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1290 u28 28),(R u106 Z2360 106),Z3304⟩,⟨⟨(R u1 Z379 1),Z4132,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u1 Z1655 1),(R u57 Z2505 57),Z3570⟩,⟨(R u6 Z650 6),(R Z1874 u5 5),Z2761,Z3783⟩,⟨(R (R (R u20 Z973 20) u28 28) u52 52),(R Z2191 u59 59),(R u57 Z2916 57),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2395,Z3335⟩,⟨⟨(R u106 Z466 106),Z4148,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1742,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3618⟩,⟨(R u71 Z717 71),Z1958,Z2792,Z3826⟩,⟨(R u6 Z1063 6),Z2232,(R (R (R Z3075 u28 28) u59 59) u64 64),Z3941⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4061,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1488,Z2434,Z3412⟩,⟨⟨Z531,(R Z4164 u63 63),Z531,Z531⟩,Z1794,Z2674,Z3670⟩,⟨Z778,Z2011,Z2819,Z3860⟩,⟨(R u7 Z1126 7),(R u106 Z2261 106),(R u125 (R u121 Z3143 121) 125),Z3966⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4106,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 Z1545 27),Z2473,Z3509⟩,⟨Z578,(R Z1824 u52 52),Z2707,Z3746⟩,⟨(R u20 Z860 20),(R u57 Z2076 57),Z2855,Z3897⟩,⟨(R u32 (R u20 Z1174 20) 32),(R Z2299 u61 61),(R u125 Z3187 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4010,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1295 u28 28),(R u106 Z2367 106),(R Z3315 u96 96)⟩,⟨⟨(R u65 Z405 65),Z4136,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u65 Z1670 65),Z2548,Z3577⟩,⟨(R u70 Z670 70),(R u6 Z1918 6),Z2766,Z3789⟩,⟨Z1004,(R Z2195 u59 59),(R u57 Z2927 57),Z3928⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1430,Z2413,Z3351⟩,⟨⟨Z478,(R Z4152 u63 63),Z478,Z478⟩,Z1751,Z2613,Z3632⟩,⟨(R u71 Z729 71),(R u7 Z1968 7),Z2797,Z3830⟩,⟨(R u6 Z1074 6),Z2242,Z3096,Z3948⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4081,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1493 32),Z2440,Z3433⟩,⟨(R Z550 u28 28),Z1800,Z2679,Z3690⟩,⟨(R u1 Z798 1),Z2022,Z2834,Z3864⟩,⟨Z1132,(R u106 Z2265 106),(R u125 (R u121 Z3150 121) 125),Z3970⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4110,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1583 u91 91) u96 96),Z2483,Z3515⟩,⟨Z596,Z1831,(R Z2722 u61 61),Z3760⟩,⟨(R u27 (R u20 Z903 20) 27),(R Z2086 u42 42),(R (R Z2880 u52 52) u64 64),Z3904⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z2324 u105 105),(R u125 Z3240 125),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1225 57),Z2337,Z3292⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4125,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57),Z3531⟩,⟨Z633,Z1850,Z2754,Z3773⟩,⟨(R u27 Z916 27),(R u106 (R Z2165 u105 105) 106),Z2899,Z3915⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4016,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u27 Z1339 27),Z2382,Z3321⟩,⟨⟨(R Z443 u42 42),Z4141,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1699,(R Z2564 u52 52),Z3593⟩,⟨(R u7 Z691 7),(R u70 Z1938 70),Z2776,Z3805⟩,⟨(R Z1027 u5 5),(R (R Z2220 u105 105) u123 123),(R u57 Z2950 57),Z3933⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4054,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1475 u89 89) u94 94),Z2420,Z3378⟩,⟨⟨(R u27 Z493 27),(R Z4157 u63 63),(R u27 Z493 27),(R u27 Z493 27)⟩,Z1768,Z2630,Z3651⟩,⟨Z746,(R u71 Z1991 71),Z2806,Z3837⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2253 106),(R (R Z3101 u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4086,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1500,(R Z2460 u64 64),Z3441⟩,⟨Z556,Z1812,Z2690,Z3719⟩,⟨Z814,Z2034,Z2839,Z3875⟩,⟨(R u71 Z1155 71),Z2276,(R (R Z3179 u61 61) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2351 u42 42),Z3298⟩,⟨⟨(R u1 Z373 1),Z4129,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u1 Z1647 1),(R u57 Z2499 57),Z3566⟩,⟨(R u6 Z644 6),Z1860,Z2758,Z3778⟩,⟨(R u20 Z954 20),(R (R u106 Z2169 106) u122 122),Z2909,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2387,Z3328⟩,⟨⟨(R u106 Z457 106),Z4145,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u106 Z1727 106),(R (R Z2588 u113 113) u122 122),Z3615⟩,⟨(R u7 Z703 7),(R u70 Z1949 70),Z2786,Z3823⟩,⟨Z1041,Z2229,Z3052,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4058,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1485 32),Z2430,Z3385⟩,⟨⟨(R Z526 u91 91),(R Z4161 u63 63),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1780,(R (R Z2644 u113 113) u123 123),Z3656⟩,⟨(R u32 Z758 32),(R u71 Z2002 71),Z2812,Z3854⟩,⟨(R u7 Z1118 7),Z2257,(R u125 (R u121 Z3137 121) 125),Z3963⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4103,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1537 32),Z2466,Z3472⟩,⟨Z574,Z1821,Z2700,Z3733⟩,⟨Z854,Z2059,Z2845,Z3879⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2291,(R Z3183 u61 61),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1291 u28 28),(R u106 Z2361 106),Z3307⟩,⟨⟨(R u1 Z385 1),Z4133,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u1 Z1656 1),(R u57 Z2506 57),Z3572⟩,⟨(R u6 Z651 6),(R Z1901 u69 69),Z2762,Z3784⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),Z2192,(R u57 Z2917 57),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2409,Z3337⟩,⟨⟨Z468,Z4149,Z468,Z468⟩,Z1746,(R (R Z2593 u82 82) u122 122),Z3619⟩,⟨(R u71 Z720 71),(R u7 Z1962 7),Z2793,Z3827⟩,⟨(R u6 Z1067 6),Z2233,(R (R (R Z3076 u28 28) u52 52) u59 59),Z3943⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4062 u63 63),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1490,Z2435,Z3415⟩,⟨⟨Z534,Z4165,Z534,Z534⟩,Z1795,Z2675,Z3677⟩,⟨(R Z786 u96 96),Z2016,(R Z2830 u63 63),Z3861⟩,⟨(R u7 Z1127 7),(R u106 Z2262 106),(R u125 (R u121 Z3144 121) 125),Z3967⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4107,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1546 27),Z2475,Z3510⟩,⟨Z579,(R Z1825 u52 52),Z2712,Z3756⟩,⟨Z898,(R u57 Z2078 57),Z2856,Z3900⟩,⟨(R u20 Z1176 20),(R Z2300 u61 61),Z3198,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4011,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u106 Z2368 106),Z3317⟩,⟨⟨Z421,Z4137,Z421,Z421⟩,(R u65 Z1673 65),Z2559,Z3578⟩,⟨(R u70 Z674 70),(R u6 Z1921 6),Z2767,Z3791⟩,⟨Z1013,(R Z2196 u59 59),(R u57 Z2928 57),Z3929⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4031 u63 63),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1450 u61 61),Z2414,Z3372⟩,⟨⟨(R u27 Z480 27),Z4153,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1752,(R (R Z2615 u52 52) u59 59),Z3633⟩,⟨(R u71 Z730 71),(R u7 Z1973 7),Z2800,Z3831⟩,⟨(R u6 Z1076 6),Z2243,Z3097,Z3951⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4082,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1494 32),Z2444,Z3434⟩,⟨(R Z551 u28 28),Z1801,Z2681,Z3696⟩,⟨(R u1 Z800 1),Z2023,Z2835,Z3866⟩,⟨(R u71 Z1142 71),Z2266,(R u125 Z3155 125),Z3971⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4111,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1589 32),Z2484,Z3517⟩,⟨Z599,Z1846,(R Z2724 u61 61),Z3761⟩,⟨(R u20 Z905 20),(R u106 Z2154 106),(R (R Z2881 u52 52) u64 64),Z3907⟩,⟨(R (R Z1214 u84 84) u96 96),Z2329,(R u125 Z3251 125),Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
