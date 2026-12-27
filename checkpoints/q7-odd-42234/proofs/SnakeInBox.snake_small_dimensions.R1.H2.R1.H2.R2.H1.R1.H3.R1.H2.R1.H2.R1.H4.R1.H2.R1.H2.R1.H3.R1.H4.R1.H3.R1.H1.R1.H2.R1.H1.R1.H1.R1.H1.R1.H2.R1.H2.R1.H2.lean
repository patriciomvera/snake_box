import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 2031633) (lf 3154452519) (lf 3154452519)) (lf 140200686117047) (lf 53332690034719)) (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 1572936) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93089501971846011145191444) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 12684861589) (lf 16107217008) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 999917878962077846) (lf 1007715))) (node (node (node (lf 172037) (lf 3522835) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 16644243480) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421857) (lf 140202833862871)) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 17046683720) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 129757943185604)) (node (node (lf 48930482233367) (lf 3539315) (lf 48930482233367) (lf 48930482233367)) (lf 846777897163456660) (lf 5839151123) (lf 69826572574827)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 136904298930391) (lf 974935))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 53332690051161)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 131956025983066) (lf 132504104607919) (lf 132504104607919)) (lf 14832738507) (lf 7584161865)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 64327672045589) (lf 140203773485263)) (node (node (lf 123708011454617) (lf 16107044871) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 121510733439179) (lf 1933500))) (node (node (node (lf 1417349) (lf 3162411) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 119858981978166) (lf 129205167022243) (lf 129205167022243)) (lf 13758931139) (lf 106390194929469984315408416)) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 7449731143) (lf 109412288176133265261412394)) (node (node (lf 981871590655615122) (lf 12483338298) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 8338730055520019054755) (lf 1572881) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 12839352759550854397980) (lf 140203706269886)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 92369177608216) (lf 3691372583) (lf 3691372583)) (lf 140200551866551) (lf 69825498701855)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 15033958496) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877768) (lf 1859747)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025196665124454420) (lf 62128917192777) (lf 1941739)) (node (node (lf 2214846487) (lf 17046741118) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 48934106603593) (lf 811059))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 129757942939812)) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 14698586323) (lf 69826572574799)) (node (node (lf 14966841503) (lf 589831) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 136903762026649) (lf 16712007896))) (node (node (node (lf 237585) (lf 3178785) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 117659824472116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 53332690018337)) (node (node (lf 29139004497941) (lf 3539285) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 131956428636256) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 16712081641)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530086) (lf 102762974726248130400632852) (lf 1144046262788145326)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 999920078253867162) (lf 2089087))) (node (node (node (lf 1679533) (lf 3522861) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 16644489270) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 123709890961617)) (node (node (lf 7822230220957683957892) (lf 3440993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 14027448519) (lf 130307900334251)) (node (node (lf 1946378261) (lf 1089608) (lf 1946378261) (lf 1946378261)) (lf 136902151184567) (lf 103367511432038939215151126) (lf 1085498367919390896)) (node (node (lf 95119098552483) (lf 14227767313) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 14832853197) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 12886147096) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 17047224446) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 15638225093)) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995733) (lf 1080978823360118928) (lf 1974509)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 32439015923739) (lf 48934106505241) (lf 1859763))) (node (node (node (lf 73735) (lf 3375385) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 117659019165736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305052832) (lf 140202699612319)) (node (node (lf 14161191059) (lf 3539273) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 7449894951)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (lf 34638307581975) (lf 14430134467) (lf 7449960495)) (node (node (lf 53328528777241) (lf 14362001415) (lf 53328528777241) (lf 53328528777241)) (lf 846779546229620890) (lf 52233044189211) (lf 8523833451))) (node (node (node (lf 368645) (lf 3457315) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 8338874188302428700867) (lf 53332555735073)) (node (node (lf 83417800140907063963435012) (lf 3473751) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497287824) (lf 16644915306) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1695823) (lf 136355549880488)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 121510330785941) (lf 111225898279995991999184976)) (node (node (lf 2886000675) (lf 11274616849) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 1810525) (lf 115457138711704186634616894))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 5302198343) (lf 1013431976714764448)) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 14966972619) (lf 131407411765419)) (node (node (lf 85837127663781805736280084) (lf 14362386518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 122610110882003) (lf 1007733)) (node (node (lf 11611218085) (lf 14630469649) (lf 11611218085) (lf 11611218085)) (lf 11732412989545260630046) (lf 15101304989) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751483038) (lf 123710025195727)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 15033172040) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 15906709701)) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571364) (lf 5704933443) (lf 1941709)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 53332287234073) (lf 204517015191604))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 131952670539816) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 9371954918371161129118)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 16644751446) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 13208364209916231598118)) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104703966975552176150) (lf 8043744303020015894674) (lf 8523735087)) (node (node (lf 123708011454623) (lf 15033171975) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504349) (lf 104576584825607806998102042) (lf 8255266875))) (node (node (node (lf 1286289) (lf 3424553) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 12886392886) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 106389051217826615441096736)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 17047683198) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 58830516477995)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 990910679573217476) (lf 111225898279995991730552880)) (node (node (lf 11476967587) (lf 12214255633) (lf 11476967587) (lf 11476967587)) (lf 12953559197) (lf 51133398294605) (lf 17114710238))) (node (node (node (lf 9961593105864873607174) (lf 3506485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 128655343566906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98530627489893313900199942) (lf 1859683)) (node (node (lf 47830836371475) (lf 3506535) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 14832345243) (lf 15033475168) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 122609976533143) (lf 1007735)) (node (node (lf 1368103) (lf 15704342545) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1826911) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 3691323431) (lf 2031761) (lf 3691323431) (lf 3691323431)) (lf 140200686117039) (lf 69825498701911)) (node (node (lf 1433735) (lf 3473719) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 14228652116) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485877828) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3457387) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93091568025198314593337380) (lf 53331750395977) (lf 1639370194860736556)) (node (node (lf 14832345237) (lf 2031621) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 999917328870719638) (lf 1007699))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 123710025162911)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 129757943185572)) (node (node (lf 48932092846103) (lf 3277173) (lf 48932092846103) (lf 48932092846103)) (lf 1499191) (lf 6107586627) (lf 8523751535)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 123709622509721) (lf 974903))) (node (node (node (lf 79790579942186610048679940) (lf 3277083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 12886376500) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 70925010329693)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 16644784218) (lf 106114751766697) (lf 106114751766697)) (lf 15906480331) (lf 7584161833)) (node (node (lf 32437539397651) (lf 1089543) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 64327135043605) (lf 140203773485231)) (node (node (lf 7084274890716363292816) (lf 16107233392) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 121510733439131) (lf 1802428))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 123157516910646) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295802051) (lf 123710025212121)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 7449862223) (lf 109412288176132714901618730)) (node (node (lf 981886983952629915) (lf 1572869) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297269) (lf 1761367) (lf 132507057856689)) (node (node (lf 1351717) (lf 1573009) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 123709890978005) (lf 70927023743073)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 98966247473176) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 69825364451415)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 15705047146) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485861384) (lf 15772442819)) (node (node (lf 118208171548823) (lf 3375473) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025198314593222676) (lf 132506252353743) (lf 15906726061)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 48934106603545) (lf 679987))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 12886278184) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 7449944163)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 65424767508503) (lf 14295916739) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 1105992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 136904298930329) (lf 16712007864))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084346957107568115856) (lf 16644833376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738501) (lf 16175145129)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530070) (lf 102762974708232082422267924) (lf 1144045712696787118)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3522863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 123709890961569)) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 14966989007) (lf 130307900137643)) (node (node (lf 2214830101) (lf 14227767301) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 103367511405016791359471638) (lf 1085498367650955440)) (node (node (lf 11342749859) (lf 14228267092) (lf 11342749859) (lf 11342749859)) (lf 69823216705567) (lf 14832853149) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 10201137176) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084410014100092207262) (lf 69825364418591)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 14227767368) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 15638225061)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447589) (lf 1728595) (lf 16175177901)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 53332287332425) (lf 1728691))) (node (node (node (lf 188423) (lf 3408153) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 119858042454056) (lf 97318121824421) (lf 97318121824421)) (lf 869299194036617376) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 7986536487)) (node (node (lf 119309428007063) (lf 3408255) (lf 119309428007063) (lf 119309428007063)) (lf 65425170161687) (lf 14430134419) (lf 69826438324303)) (node (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855786745484361882) (lf 51133398212635) (lf 8523833435))) (node (node (node (lf 630789) (lf 3522851) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 16644472884) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 70925010313249)) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 139653681234026) (lf 1466419) (lf 1466419)) (lf 5436465227) (lf 1925227)) (node (node (lf 102814874558611) (lf 11274616837) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 121510599237829) (lf 111225898279995991999184944)) (node (node (lf 3422871587) (lf 11275477032) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 53332555817045) (lf 115457138711701987074490430))) (node (node (node (lf 253959) (lf 3391797) (lf 253959) (lf 253959)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 5839069255) (lf 1013431976714698912)) (node (node (lf 30238650343447) (lf 3408231) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 119311441748119) (lf 958563)) (node (node (lf 12148088997) (lf 14630920282) (lf 12148088997) (lf 12148088997)) (lf 11732696719070832476190) (lf 14832804045) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (lf 9371806279240076607646) (lf 140202833862875)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 15704342600) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 15906709669)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 5704933395) (lf 1941677)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 123709622509781) (lf 1040503))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 16644374568) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 9371954918370892693662)) (node (node (lf 14161240211) (lf 3457357) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497029) (lf 13208400238713250562086)) (node (node (lf 7969822186296669536392) (lf 3539327) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93696104730989123407757334) (lf 1744981) (lf 140203907735787)) (node (node (lf 106113677893785) (lf 15033491552) (lf 106113677893785) (lf 106113677893785)) (lf 1423171021246398492) (lf 122610379350227) (lf 8255135803))) (node (node (node (lf 1417361) (lf 3457321) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 12214403126) (lf 129204227498147) (lf 129204227498147)) (lf 11953832472922519257092) (lf 106390194929471084095537184)) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 5302214727) (lf 109412288176133265261609034)) (node (node (lf 120409073901723) (lf 12214255621) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 990910679573217428) (lf 111225898279994892218925104)) (node (node (lf 12013838499) (lf 12215001142) (lf 12013838499) (lf 12013838499)) (lf 12685058221) (lf 51133398294557) (lf 17114710206))) (node (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 876643)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 15704342533) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 999917878962176198) (lf 974947)) (node (node (lf 30239321546787) (lf 15704662122) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 53332690034775) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 17046683665) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117023) (lf 53332690001951)) (node (node (lf 1695879) (lf 3506487) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 14362869846) (lf 15906250925) (lf 15906250925)) (lf 99135164195684672269221896) (lf 1925347)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 62127843418185) (lf 16175177963)) (node (node (lf 14832607389) (lf 2031749) (lf 14832607389) (lf 14832607389)) (lf 7084382990303170461848) (lf 1777753) (lf 1007667))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 57728185999397) (lf 98967321215016) (lf 57728185999397) (lf 57728185999397)) (lf 106115557171377) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 127558517031076)) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638441930791) (lf 6107586579) (lf 7584211023)) (node (node (lf 12819095703) (lf 1572871) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 136903762043033) (lf 7986667575))) (node (node (node (lf 684626317392527492) (lf 3375389) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118005452542083208) (lf 12080185396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 53332690051105)) (node (node (lf 46731190509587) (lf 3473749) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 139652607492186) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 7047028777)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 102762974726248130400632900) (lf 1080995317913600174)) (node (node (lf 8264866511433774596240) (lf 2031623) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953559227) (lf 121510733373595) (lf 15839494332))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295867589) (lf 123710025212065)) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 1286173) (lf 1572997) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 52232641470487) (lf 1085498367919587536)) (node (node (lf 29139809902627) (lf 589841) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 15101305051) (lf 211114890608752)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 16107700336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 15772442787)) (node (node (lf 118209782161559) (lf 3408241) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447603) (lf 132506252353741) (lf 15906726093)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 53332287348809) (lf 111830139851395718072385586))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 89464347826474012186542088) (lf 11274879016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305118384) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 16644735060) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 7449944103)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 14295916691) (lf 8523735147)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 1008925627905638552) (lf 16711876792))) (node (node (node (lf 630801) (lf 3244321) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 123157382692916) (lf 58827831877675) (lf 58827831877675)) (lf 15235342531) (lf 70925010329633)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 139653010145376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 16712016041)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 102762974726248130400518164) (lf 1974385)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 990912328639266970) (lf 115457138711704186634747998))) (node (node (node (lf 253969) (lf 3178801) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 12886425658) (lf 3020251173) (lf 3020251173)) (lf 4899528771) (lf 123709890896033)) (node (node (lf 17044108140563) (lf 3490145) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 16040730831) (lf 131407411962059)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 103367511432038939215052822) (lf 1085497268139327664)) (node (node (lf 11611185315) (lf 14362001425) (lf 11611185315) (lf 11611185315)) (lf 69823216672815) (lf 15101305045) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 105784551419033653416149022)) (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 14362001480) (lf 3154468903) (lf 3154468903)) (lf 58829979607107) (lf 15906660549)) (node (node (lf 7895918115861830975622) (lf 3506545) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 5839167571) (lf 16175177933)) (node (node (lf 86441664369572614550798358) (lf 11274616839) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665754) (lf 53332287332377) (lf 15168323762))) (node (node (node (lf 319495) (lf 3424537) (lf 319495) (lf 319495)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (lf 869298094524989600) (lf 140202699579551)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 128657222615126) (lf 26941189365801) (lf 26941189365801)) (lf 6241755211) (lf 13208400242012188328006)) (node (node (lf 88520954912905) (lf 3441023) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407855654) (lf 14698569923) (lf 69826438324271)) (node (node (lf 10625756950164884652048) (lf 14630469639) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1548349) (lf 104576584825608357357961290) (lf 8523833403))) (node (node (node (lf 368669) (lf 3375401) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 70925010214945)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 16644964464) (lf 3691421747) (lf 3691421747)) (lf 5436465223) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 11275378728) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 119311307415701) (lf 111225344864161882050265136)) (node (node (lf 87650737709102135901454371) (lf 12080021521) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953559221) (lf 53332555817037) (lf 115457101795695841518534718))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 5839052867) (lf 1013431976446263456)) (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 122610110881943) (lf 958547)) (node (node (lf 12148121765) (lf 15033171985) (lf 12148121765) (lf 12148121765)) (lf 106115691405495) (lf 14832803997) (lf 3293443)))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 128653061865496) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421881) (lf 123710025195679)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 16107044936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410282221763) (lf 15637979301)) (node (node (lf 18143619768341) (lf 3473779) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 6107619411) (lf 1957999)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 136903762043093) (lf 8523800663))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 9371950412022486253726)) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 123159932829786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 100344827939109294114947140) (lf 13208400242012188098598)) (node (node (lf 7969822190145161576584) (lf 3277185) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730988573316399126) (lf 51132995625029) (lf 140203907735759)) (node (node (lf 123705863938201) (lf 15704342535) (lf 123705863938201) (lf 123705863938201)) (lf 1423171020843745308) (lf 122610379350219) (lf 15906611389))) (node (node (node (lf 1679505) (lf 3506473) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918561476612) (lf 106390194929471084095471648)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 7449731147) (lf 109412288176133265261609002)) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719541) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 15235080355) (lf 12482723857) (lf 15235080355) (lf 15235080355)) (lf 12685058205) (lf 53332555767885) (lf 17114579134))) (node (node (node (lf 1433745) (lf 3359031) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 16644522042) (lf 12684992683) (lf 12684992683)) (lf 113263053914246) (lf 811075)) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (lf 31339638464533) (lf 53331750412361) (lf 1941613)) (node (node (lf 12684894365) (lf 15704563818) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 999917878962176150) (lf 974931)) (node (node (lf 2751782947) (lf 16107044881) (lf 2751782947) (lf 2751782947)) (lf 106115691372719) (lf 53332690034767) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3691307043) (lf 17046839422) (lf 3691307043) (lf 3691307043)) (lf 105015911309487) (lf 69825498701903)) (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 14631305306) (lf 12684992677) (lf 12684992677)) (lf 99135754527523827993837576) (lf 1859779)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 93091568007182266614972436) (lf 62128917192781) (lf 16175177963)) (node (node (lf 2214846491) (lf 17046683653) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 53332287348821) (lf 811091))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 31339370061833) (lf 100066832859176) (lf 31339370061833) (lf 31339370061833)) (lf 106115557171361) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3375433) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 129757540286628)) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638441930775) (lf 14430150867) (lf 7584210991)) (node (node (lf 14966579351) (lf 1572999) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 136904298930389) (lf 136904835801273))) (node (node (node (lf 756683911430455428) (lf 3440927) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161584323) (lf 70925010329689)) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 128657893703776) (lf 132504104607917) (lf 132504104607917)) (lf 14832771277) (lf 62129453998121)) (node (node (lf 50029859659795) (lf 139269) (lf 50029859659795) (lf 50029859659795)) (lf 105015642841239) (lf 102762089264516544363790356) (lf 9372026984762365821102)) (node (node (lf 8265006124671624773776) (lf 2031751) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 999920078253867210) (lf 15839494332))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 131953610063926) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 954875284410613892) (lf 123710025179297)) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 14027448523) (lf 131407546245291)) (node (node (lf 2214830107) (lf 589829) (lf 2214830107) (lf 2214830107)) (lf 106115288719513) (lf 103367511432038939215151174) (lf 1085498367919587504)) (node (node (lf 29140078370853) (lf 1187912) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 14832853205) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 102264782405656) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 69825364451359)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 2031808) (lf 1433647) (lf 1433647)) (lf 58829174317131) (lf 15906709731)) (node (node (lf 118209782145171) (lf 3441009) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995749) (lf 1008921229322190992) (lf 15906726061)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 67624193450011) (lf 53332287348761) (lf 1859795))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118368) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3490121) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 7449894983)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 30239992635415) (lf 14698602707) (lf 7449960527)) (node (node (lf 53328528793625) (lf 14228185172) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 1794139) (lf 136904768684216))) (node (node (node (lf 237573) (lf 3277089) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 14161633475) (lf 70925010313297)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 119311307530437) (lf 62129856716849)) (node (node (lf 6644080675) (lf 10201735192) (lf 6644080675) (lf 6644080675)) (lf 12685107357) (lf 999919527894007962) (lf 115457138711704186634747966))) (node (node (node (lf 385041) (lf 3211569) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 12482838586) (lf 7315234859) (lf 7315234859)) (lf 47834058006599) (lf 1013431976714764496)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 13893198023) (lf 131407411962027)) (node (node (lf 6241394717) (lf 14362001413) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 103367511432038389123694614) (lf 974965)) (node (node (lf 12148056227) (lf 14362484822) (lf 12148056227) (lf 12148056227)) (lf 69823216672799) (lf 15101305037) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548574) (lf 123710025195735)) (node (node (lf 663569) (lf 3277119) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 14630469704) (lf 7449468971) (lf 7449468971)) (lf 12175256455500821782594) (lf 15906660517)) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 6107603027) (lf 16175177901)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 48933972287513) (lf 7852433461))) (node (node (node (lf 581639) (lf 3473689) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 128654135607336) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 8265145767599913156766)) (node (node (lf 14161207443) (lf 3244363) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688745) (lf 131955757547606) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 13208400242012188327974)) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855638) (lf 14698569875) (lf 8523735119)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 8255266907))) (node (node (node (lf 9887797121271134814212) (lf 3408169) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 106390194929471084095537232)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 139654083887216) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 61030076801099)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 121510330671253) (lf 111225898279995991998988336)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 12953559213) (lf 53332555816989) (lf 140203773386943))) (node (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 5839118407) (lf 1013430876934635680)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 15033171973) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 122609976631447) (lf 958515)) (node (node (lf 6641602578041397330052) (lf 15033573472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 8265136760400524181660) (lf 3326211)))) (node (node (node (node (lf 73733) (lf 3358995) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 131951596797976) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 123710025162959)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 2031688) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 15906414757)) (node (node (lf 31338296188951) (lf 3506547) (lf 31338296188951) (lf 31338296188951)) (lf 846776247694688404) (lf 5839151171) (lf 7584211051)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 119311441764505) (lf 8523800631))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 100067638165556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 1843297)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 128657491050586) (lf 106114751783081) (lf 106114751783081)) (lf 13758980293) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 57349) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091763) (lf 51132995624981) (lf 140203907735727)) (node (node (lf 123708011454621) (lf 15704580202) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 122610379350171) (lf 1933532))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 117659958689846) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 106390194929471083827036192)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 6375989319) (lf 109411845445267746617638954)) (node (node (lf 837756402579759250) (lf 12482723845) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 12013887651) (lf 12483436602) (lf 12013887651) (lf 12013887651)) (lf 7084401006900703232156) (lf 53332555767837) (lf 140203706269886))) (node (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (lf 117661570228358) (lf 811043)) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 64324987297813) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 14832378013) (lf 16107044869) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 972895731106496662) (lf 974899)) (node (node (lf 30239724216359) (lf 16107315312) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 69825498701915) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2176899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dee4b58b798b3a1eb25bbc3790f592dd6234857e96e7152c5b8c30716df231c5b6c8ef10f12dae4b18b6986fe1eaa5b3c92d11812d962d087a896c7149c2cd857d0c42185c4c387b312e52d86498892e96af18ac2c14b558b4e1ea25a4c2f305e2006a001c38d00050c2e1b487aa84631eac3d483750b3a255c4b58797060d000e001821503f2047c0d6818d01d6008c00f8b5501ee256c4c18b490462215c3fd887316b2257c1778b5706990c06180877706152d665a089571292008c01082d706020ed44b1836916be1eac04584350d921f0438d82cc9693256c0fc804f128e000449f829116922d8403c88170fda20fc5a9c14d0f76053a5a4c1f912b62d641488b4112ae013c4a38001127e2d8403c88170fda20fc0a682d716a62d241c98889900a22225b0c4d112c62d7e4a4894106d20d3c1ff83fd01192d5600181f9023e0634075804f0046007c000893f12de080c4ad810310561fb441f814d029e1eec4c18b4112ae2d7443987fb10ae2d541184b5d85ae008c01083070f2e25ac4b1859d16b70da43d64b5583f22d044ab82d716a62d244028b5516b30f841a78b5786d2258a5a9c2b3035a2d4a5aac2b3035a22241c98b53876a258c1b4843496a3121c5a1c85d07232004457421f8e121f02001c1f9052a087c1018003071b1b144b3400392b60634001838d0722047c0758b42969f1f545a6c8cf124e24d25a1c0230042007c11888570ff621cc5a1425386ea1eaa10fc18d052a000c1c6839103f2048408f80eb004a008c010801f043e080c4ad825312de260c5a08957060221cc3fd88a91697259c23984869693008c010887116870c045a1895684a7256c14a81f901d6251c0118021000224fc2b18103105a1fc440c807913062d044ab830110e61fec454825312cd2d1e28b854a84a7009400f8252968b0f5421a4b4393062d061738363069921961ea87c084a7121c26a848a8007014402780030002053412988431212219259fc2d506aa080c18386bb10e22cf649888f09677132c0354b398b561eb2593c4c1164d2cde293859d0af92cd6459892911392cce35286a3099a1c4e389806a96631a9435184cd08cd2cbe27b8b2e91fb24c447e4b2f85620232596c4a704c2006a1d1c9f707461f0c1e78979079a01ac595c7190f7d2ca6478893110a92c9e26187be964b1e4c1d085c884af095c1d74b1f881a102c04643a387462b1c3db8abd0bd227dc4bc85eb00d60f3458f4b238d121e52590c73d0fb12c7e3db8abd0bd227dc4bc85eb00d62c7638d87c095cf03f407d8ae69633286c0668a4c96170cd435b8b0791062bde48988f695cf081c10486f195ce001a373c0bf0a910e8e1d186f115990e8e1d18af704be098412e89f7137625e43d98b07157a129c25284a11616006c046806b02ba0bdc2f586e68de32bdc1d186f104be27dc4dd8b19081a023427887d896332bdc1d186f10fb51b9e1d681a90b910e8e1d1878f0dce1c243794b0d81ee0cda374c20306690e9658c88ca87470e8c3e183a513ee25e40bc870f07461f02373caf707461b9a1d2c3a315ee098412e8b0d157a1ecc56686e90dce0e9258dc7db0dcf1b9c3e046e98dd21f021d2c7db074a1e52586c9f7137625e42e68b0d0bd601aa377c6310c5e02321d1c3a3159a2bdc1ce839f04c209744fb8979079e0f2c58a806b16361e5437787da96371e3c3df84cb159625e458b4b19900a22fa58bc6a70d421b340fb4b118d7e1ea21d1caf70746098412e89f7137625e43d98abd079e01ac586c5e90b9a2c2e29b853500352bde4fb897915ee2c2c3c7879107622c345888acd0f662af41e783cd0b9a2c4e2f4806a96232c3457b8b0b0f220ec41d989f7137625e42068b03162a1bda586caf716161e441d883b313ee26ec4bc8b07159a1034205808d09362c42585caf713ee26ec4bc8b0d159a2c4c58186fb162e0ec41d782f505ee2c2c00d4b17937627dc5868acd16262c0c37a897916292c4e5868acd15ee27dc4dd8979081a0ebc1d982f505ee006c58986f9162b0f3c3874b1393ee25e424f8b11879e0f340354b0d95ee27dc4dd89790f662af458684a7160e0ec4587c2f505ee006a583c3cf160d2c3637c870f079e17ac1d887930b992c2637a86fb0516130c0354af795ee05dc4fb89790e1e2c2257bc9f712f22bdc0a98b058e1e1f0257bc97913762bdc17a83a700362c1455e8b0d0f66068c3ee8acc960b27dc4bc81550e1e2be257bc97913762bdc4fb83ab03422c1437a86fb09862c2c00d8b0d02aa1294035808d05120ab40f04b0d82c205e43e14b0b93ee26ec25384a3157a02343d9840b15992c160d089f7137625e4158808d0e8213cc5668b050f662af40aa870e96132c144fb897902ee0f3403584c10f7d2c1e4fb89790f662af41e684a100d52c164fb89bb12f21be437b868b0d1a006c0ae8157157a1ecc5668b038e861d040464b01902e2bfe02b880b8fda202a57ec71f0d6d2bee3f480c70fcf1f9c0034af98d16129c37c4af78d161a3400d4af5800e015c3f3892910112bce49487e695e324c443e4aef91e21ad2387c70f0e1a01aa576c2e9077e0eb2575c79f07ce1f3a574c7a10d692b9e03c87eb1256205a572c81700f12b8e22484450de52b86298853300352b7e5568ab90b0e2b2a56ec15f001201aa56dc029015a05d40af807b00d5) (ReplayFast.packedGroup 6 0x2e3c4bb4bc38ba215361da87c28a8f151c3ba854c978301e40a78817046724ac41f41ab8f52080c08fc6cd12a5000e0c680eb023e048400181ab01ee08ca377c6ef08020fd44c38bbd8f6a257a377c94912822d4c4af87b50f721eec4c3897b12e61f6c3ee87430ddd2d4e17783c507592d0e027800116a508ce4b1895b046625dc5a18982975b009400f8b4b8f561afc5a54b4386d20094011801f0f561afc36686c912ce254c4bf8509045a2d0c2454b778d9e25fa11bc3690f5625241ea82e716820c6421a823705021b241664229847208a2119c96312b606b40278947000218fc0da88490fd220f40a68b7713060da4011802104661eb44ab85a705ae25ac3cb8bbc846725041fe83d505ce0d7421a8319069a075c119821096ef258c4ad80230042260c1b48b2d085e255c1da83010f5a2eb42d38b76977f0b242194bbd975a0c1a114c22912a52eee177834a97670f2c1d64baf86320c741ee80e6862f0c5c3534bad8046007c43988790ff6200442b88c716f625ac2d387ad0f520db435f8b9b845a254a5bdc02500422dae28a854a965b0b9c1b1834a963721dc1168aed8ffe216a199c78d10e224c448b41ab835a06340a080eb129225040278947003a000449f896f06662bb41f0838f12be053441f87ed102e20ac08189630356261c3d987b107da25cc4bd8079078a14bc26883ad075e0bdc12f8b2d011a18b42e74aed866625bc001811f035a050407589491282258c5768b03130e1ed43d987b112be25cc4bd83f907ee14bc0468629094a173a581c94912820fec201840512be02343dc863312f62c0c3ec4aed8ef21dc40d589870f6a257c57683c512ae0eb45cd82ef12b506ae0d589730f761edc4af897b078a2c6c1d74b5f8c421f72199c96f035a05040758b5f07c20ccc4c1896308be261c5b5895f07ce256c1b48b9112ae1e5c5bd4b6b9292007457689570f2e25ac1e28b6a88bf25244a0801d175a255c3cb896b17162cdc2ce852707b20f5c319857f00d611f42f9845f0ab12eb61ba83d5085d2e2e4a4801d16d71f0c3e085f30bea0e3638d806a86672d7c1f0896f0242047c0c680eb009e00940118021003e000449f898312c60ccc4ad810306d22e44415834b12ae1fb41698793060e20fc4398879029e1fec40088a9118e2d1c4b5859d0f5e15fc35f8b8a8667000c090811f031a03ac199832d12c60f840a08051009e251c0118021003e000449f838d130e0f9c1f6895f029a20f441f87e90fda21244368817036a01e439b860716d6254c5768957060e21c443988050ff624bc42b87cd04521f8c15e438d835a008c010801f035625cc5d48953071a255c18388730ff6215c5d7438d8046007c1ba87ad071a1674116896b10be2d1c40188c8974317cc3df41ab92922504297862b0b92173c2c181ab0fc2112c26084ef160612aa5bbc79712d52d7e5bb87770ee61dbc4c1896f0006047c0c6811b01d6013c000893f1766256c0818ba3105220ac41689870fd21fb43f88849107e20640a6814f16be254c5d689770bfe258c1b48bb11742255c39b8b5d0faa2ee65b08870975b008c00f85a11756255c5d68b5c96bf25bc5d189870ee61dbc4a48941009e251c1b68963036a17fc5d084d10e6e2d7c3ea820d125e023440283ff10e22e445dbcb5d12ad2e864a3893f00f21ce43ea89350ffa23d45d086b6976b1b343d74bb38046007c19a887d100a21545b58953175f0e341164ba986fe2e9e36687aa96ef25bc4c180030242047c0c6814101d6013c000893f16ee256c0818829105620b43f487ed0fe22124436883f103205340a78ba70f36261c5d1cba317512e9e5d38953023601444a380230042007c5d48987175e25dc2ff89631762255c16b830710e221cc40287fb125e215c3ea82290e461ce415e4bb186d2250400e82e716822e441568211002a075c18c831d07a62de40734baf8046008400f85a11756255c16b8307175b21cc3fd8857162208b25d5c3630f592ea60d6894112c60da4200834b069e10cc17882a104212e9e02789470046008449f8ba3130e258c0da85ff174e255c16b830710e2201449787d50e6e2e1a5d3c9491282251c00e893f16822e44106820b07fe2b8404684d100f21ce43ea892f100a22fc5a3896b166e167427a857e968f00940108b46974b16843d64ba386da06b44b18401069e10cc11c87aa96ef1e8c5bb4b9f8b3a1ea25bbcb77173e254a5d0c6bf0f552e7e1c680250046008400f822d10aa215c40287fb10fa23c446083350f121e2c35d854b08d225ac2ce8b9d8a4e15fa5cdc02300420b54183833517332bc44384b9586f21eaa5bbc96306fe2e644c38b7705a60b5416e895712be0efc0f9831896ef2ddc4bb802500420cd45ca887d1102167440287fd12d622fc49a854d0ca619143e84b9992c62e6416a82dd12ae257c1fd8aec97332ddc4bb802500420cd45ca887d0b3a20144b588bf0a9a152c2e885d30a2625cc31585c896ef16845ca82d516ed2e5e3fd88f2972b008c010833510fa2014438830716ef2ddc4ab4b938b42188433a857d0b0213a4298847c97230b9c1ae834a971f149c2cd8b8d8c4215f25c5c4691713121c4b34b878e7201e243dc80310f52e161bf82c9048d2e0e31a873f01192e06388876c96ff0f5c03540038006254c4c18b6b8d9a2daa5bec801118d)) (q (ReplayFast.packedGroup 6 0x1442d0859d12ee25ac4b3833107c2258c242c45f1182231c3fd880110f208c44ad8369102e2cb45db895e88bf25240128021003a151c2e887c30f7e0f641eb871900d50cc64b3859d12d616844bb8485130e258c01280210662117c2a388c1118e1fec400887904622e8c4ad42318caa1eac11883750ca119564548857004a008c00f86bf178e08b424589530a122dda242c5a112ee16744b5896712c60094010801f090a0cc422f86550a8e230446387fb100222a443c848b0d7e1eac118836906ea256c328c2d512ad12162d089770b3a25ac4b38963004a008400f833108be151c45f88c1100a1fec49788a90ca217e432585ff090a25cc234852f0b0519463cd87d088bf008c01085d10f860ed41ea83c512ae257c18082d710ea0e543fe888c86630094010801f025220cc3fd88c10a8e17443e183b507aa2f42028c96f000a03ac01280230042007c4b18bcd16b6255c4ad82d508be261c37783310fda25ac3cb830710e621e43fd8801106622a4463812900a2151c4b389770ca22c4424547ed804a008c00f85270afe1eb43d4896708d20dfc35f895316a208b222fcbcd12ae2d6c4ad82d5004a008c010845f12d61e5c18388791002231c5a3854b12e6144c315857c88bf2f344ab8b5b12b60b544a489410042007c59b84d90c6618d43ff808d106e21dc20181290c8606b422f46ef96b6256c3cf8b8f17951ab64a489410c4216043ee87d9165e066c5c944d98f521afc293857f08d2009400f88ad17110e3e221847c86571e6c39b87cc83570d8c3d74051804a0084356400580a200144c1412387aa1f0a090c80310bd00164b781230b0a008c0108963179a255c5ad895b05aa00141988b9b10ae1fec43983010c860ed43cb8b8b12d500162c2812302420cac5e28bca8007249c42c4001800a000407b895b02821bbc4b14001930613640c68005168620fc3f6882b127e0004081896f0f0a1dc400181410046008400f8b5d025206ac41983e1071e1fec4af8873060e251c4ab4b5d86a60d645ae41ab8f061dc40128021003e04a441987fb1182152c4b5859d0f0a1de4418880510fa06ac19a4b638b0a1ea226cc0eb000a13644b7494785d22eca26cc9670b32165c4bb8b6312d50016002898287171c443e0404f8e2a1c4a002c003000a014407b895b01d6013c1f08b2d12ae258c1b4881712be0e243d584d9023f0d6c08f404f81d60634001800501ee256c028804f06a6258c1c5885b9706255a1c5c0eb05ce2d0459683fd0f561b344a0821103ae0f5418c422996f625aa027c0230042007c09488370ffe216c4568b4b12ae13641da804f130e258c1b48401085a0d3c15981f904521eaa027c01f004204a441b87ff115a20c4402892f1696255c26c88330ff621cc011896306d2013c40b895f07160c1c3d587ad0f2e25ac2d386c912ee1f8c4bf481787ea2eea027c79d009e251c000893f0fa21f3c308860b029e20fc3f68817170d2d2e012801f06c62d2a5e8c4d912ad0cbe301879d0fa101462c88966800b013c0c68001127e0144191810310561fb441f814d000603ac4c1800507c20e245968957065e13641a98b8386b62d765d3895291231f343f8cb6111c913660118021003e04a418084871065014e3ed8b830fb900164c1804f031a000449f80510646040c41587ed107e053c0a6882d0fe2206445a896f000603ac012802300420cbc26c835312c61eb42d0859d12ee25ac2e985170a8e22fc46088c7100a1fec40088d7125e239c43c8005130e1004596834b069e255c169835b0f2e0c243d58953076a08e4216400580a6251c002893f0bfe16d432c84d300f2126439a879b0fa920f6156808c89b30094010801f025220cc3fd887311822d744ab8bab0b4216744bb896b0ba6151a197c98300a21614196cb5b12c50c9e36487a880a325bc001818d12b6258c197832706620cb40288982877713643e6405192c600940118021003e01440948833106e1fec3ff887310b622b411886bf045a259c4a9848b06fe1b3c3d6897f0b4214244bb405192c6008c0108585179a255c5cd88570ff621cc180838900a2013c000814d107a1fa444883ba97371614011801f12ce16644bb8b650f5a1afc1bf8b9a979b0dd43d646438046008418387ad06ea255a243c92d10e50cbe001818d01d6008400f832b179a0ca41978bc5025220c44198837100a1fec3ff892f10e623044568643130e260c012801f12ce08c435f8bc7090e25dc23486210b421602118c023004208c25e3c025003e1afc5e38bcf89162f06284897e8c87190c4c146ad8a962d1c28989730c9f185c2be4643804a008400f896717822e3c2d0859d12ee25ac2a3864f0c86122c35687d49783009400f8bc10fa225dc2fc85a116ca160435f8469090d2f164c18585171f1eb41bf8bc4865703ac01280230042007c3b7877d0efe0cac3cf8983130e2e3c09488330ff621cc46083070a96255c4b5837516f12f360018bcd179e0d4c1ac8953174e260a5e7c0250042007c0948831106620143fd887d11820cd43bb878b0a9625ac4c1859d17952f362c2812313062f2e011801f0f5a1ea41ba837f0d7e255c4a982d5045a0cd457888549783013c4a38001127e1f443e786070bfe0a645e0483991de20e25c7c9670b32165c5c74bc9925220f25e3c6cf178b080c4a94b8f92d6) (ReplayFast.packedGroup 6 0x305c1a987c10f2617e403e805b07c2302c4698801110a304c4ed80f7066e1c2416e82650762277a60ccc191821306e21889e2983322fc40288cb0bf2302c3d28a03182b276c606c36913c5302e4f585151815301e2dd805d00b217dc33189eb13de17e42e88c07139e30442c58c0d1196201445f8c1513ae1e5c5de4c1587aa278a606c58b076a145460689d7182a305e3d28a0306c6276a60ac56901ee276c609cbab140530362c585150f2e03345f28b6f181902ee03d805901760582608c7ad1405303e07b8568981b0d4c182877f18172fe42b34c0980f6263c05b8114980f026c04c807b131e300c6008139027e02dc08c8c0586de280a601c7ed1405300602c894d016203a25ffc8bf0f4a03dc40288cb0ad12fc65f8830497fb006400a85bb00ba01642fb86210a712fee3d6841d00fa01ec1e58bab08252fe623989e697ef17443df4bf58a2a15125f9cb99066d2fc632a887097df1c843e64bed8a6e057a5f5c36913b52fa62d48a0297cf0ed43e24be58a2a15225f1c5e50f852f8625585ce97bf1cb435a4bdd81ee273a5edc5090ea12f661f083e717af10c41e289de97ab1cb435b4bd384061aea5e8c5190a362bd25e7c2eb05da006a5e5c87d126220c2580c7b905ba1e323f5c92b0fd52bbe5808078896f11cc2848751121624c43d08aee892f1b8c36e84b7092d2f1e1bc8248819303241824b6b819a2daa5e2c5f90b91202640480568fd317e42ff87e897830fec2184bbd8a2a2eee06685488fd3171c4f947e78fd21f9a5dbc4730acd2ece06683048b831e542278b890b821efa5d8c24d04a216dc2da8145029612542488af4916724a44594bad8a5217225d1cb9d16fe1c545d04b9d8f861f042fa804e973702d40894b7f87b22dfa5c8c4c9098a1a825c5cb8b165717bc5954b8b871a2e2a5c7c1bf0be219c25c5c7bf0f8217c45bf4b89964e12a25c3c7d90fba10145974b838996119a5bbca990b422a525b9c09b013e27bc4fb85a10ce92d765ae8a390d8228b25aec6c50d862a725acc03b007e160c4d94b4396221c6438d8b4296a327fc3f18a06969b1b144b44b4b96221c5c38a8b43927e01ac589c3d90f852c463df87c107ae24fa581c35b008204a24afcabb0b3a2aba4a9c5ff1585251e29785cf0b8e160c05985eb02bd24fe2f58b12918310043ee489787aa0c6a42fc59f17391c4e0bf84cf0e25216e48988ac90070f9c197466b850e01aa194c37b0f5500164c18005065219aa3fccb670a8d0ca63b9876f06a600044a780eb004a007c3d587ad0d7e16142d485ab0b4a25ac4b3897712de1e5c4ab86c912fe1424239848b114e201447886bb03f20ca440146ef83f20d32335c6ef0002253c02886bf004a007c2c285a90b5616944b5896712ee25bc3358b7a8ddf0d4c3d542298b4a1eba002c9830002253c002895704521dbc3b9879712d616a43d68001129e16a4075836f0706256c4a9885b12de1ea435f86ef12ce215423987f890b7149c3d4857f0d7e1bbc23488550ff3080c40288f10d7508a6000894f000a255c3fc896f10b6009400f87ab0d7e1eb42c285ab0452259c4bb866b91821fec454866b0915216e011802106de0e0c4ad895305aa0c1c43988790ff6200442b88c70dde1ea4114c5850b5208a242cc73b0fb11fe6000894f0b4a1eb4000894f0b4a00144ab802300420dbc1c1895b12a60b5418388730ff6215c3d486ef8046007c35f86ee8cd71b245e040058002253c33587f90fda00144b1483f969a159a22fc927119d0016000894f06f61eac2d485ab12d6259c4bb800508bd20761d285668cab24c44654005918223143fd87ff0caa00144ad48039682256a3fcc5850fdb0dec3d646ef840608b2356c37b0f5d19ae000894f06f625bc2d287ac800300044c143f180f20fc4328c81b1212225a327c1f90d79190e27d867289b311cc35a44858d0a1e521ddc4d707750cb617483bf063108de1b882c9085508c603c87f9103900164568b4a800300141a9885b01d6000407b895b000a0d4c4b187ad02362cb417387ab07fa08c44bb83d5046e0c64335869b0f8d08c659683ff07fa0b9c4a4863f07aa08dc18d817b0389047e4788931114d001600f8021000a03ac00080f712b6047c4b18369102e257c1188129004a008c196895705ae12144bb85a712d614543cb8b72890b0da43d586bf035a205c4af8025003e12143b787730d921b344b3897f0a1211cc24588a7115220143fd88f110e61aec0fc8b58890b0da440b895f05ae008c010830710e61fec4548bac865b000407b895b01d6001408f896306d2007c010881712be08c409481ad17220ff411b4231804a008c010801f106620dc3fd87ff10e622b45a5895705ae0c1c3d587970d7e25ac2d386c912ce2f3c4bb411f865a256a000c00501d625bc000811f046225dc2d086ad130e1ecc4b983318a5e193a118c7850f061dc4012802300420cc42ce896b12ce152c46088c70ff6200443c830712ae258c1ba848504622c0c4ad8987102e2ef2198c7850ee2258c321887710f21ffc40084d9118e117c4b5400192de00140758001023f0d4c3d58331023e255a198c3530f561afc4b1805112ce16744b585a112ee046c0128021003e0cc42a388c10ff622a4245850912fe1b3c4a98bb106b2256a198c5d1024501461a987ac800325bc002800101d6))) (q (q (ReplayFast.packedGroup 6 0x1f403f8c1b1866280c5ee8c3b0e92016c02c807f0f821eb43ee841d17f60f7c1ce839b0b821be261dc07d00fe1d125eec07d00fe2f72619c07d00fe1a143a24c1d85da1e525f4c71116e7027c04e86c90ed92db6293857a900302c4400863f17d22dcc50148c7918e2db41824be9940620042d389eb17d21e5c60e483f8e4611cc41f87cc9807301c19b4be9940620042d389e70b56273c4f589f30a3a16142e88be9140e182c6018c1d93ae30165a289e298071e740668c0297d3200450185ab139e169c4f58585016217443ee83e113c630e44ed8b4513ae23de1ab88f6968b027404d837516892f7638487449703005400c853891ef03dc3d280cd05aa2f9419b88cf95e222fa40cc81900f120064f9805900ba17dc5f489f70b0a02c42e889cf140616744f389ef0a3a17ec4008a070f66233c503879d0b0a11cc2b388d311de24e447b86c9183923de503809f013a026c03e807f0e3a1d2c3ea870707c21db44f187a70865233e503879d0bf614744ff8b510a12195c47488ad924e233c5db48018b3a27bc4f385850fb21f7447b89ff0a122e045ee87ab0f4211cc2b388d1122622b4244804110012f761f0859d13de16144f18c3907f6276c4ef8bfd05ba234c6028bdc97031b044f348f78e3a027c04e8c330f4211cc2b388d1122623dc35a86bf170123b647788ec97bb1e941a9838117ba0cda61cc09d0136100461bc369086530d632a88e498671cec3fec67b13f502c63fe80b100fe01ec2f38af38bda18da457c00715e621223fec7fd115d30c63a88c2f925e30b6498890a98530ba41d64c0d81c204fa604c09b013204345bac36f027922be058807f00f6179c2f686388ffb02c43fe87a313b6280c2ce887d981a1eb23fecc2901621ff4501485d8e3e215633d86b4900b0f8419a47fd8b3a1ea43fe88018d9a274a3fec59d0f521afc3d6835313fe18844fb852700b2253460489e713ae14244f183690702276c4e7820305aa16640208801045a078c42a8805114e1ff242ac07f131e21f461683390cf219ec07589fb0afe1c241c786a69003215442e8805100221f44578339091203ac5ba4c278dfa1f023fec48b0912114c234855d0afe02ac07247fb91ce23a43fd87fd10e622ac183848b017e309a616c87d11e20cd435b83e10e3a1f6a615c10d10bd30a60588a030b3a0c9a613c4530ab93096226847c820b1c443b440b180ba016405881050c4218ac2fb4105820a306c4ff4bd7813a026c3e987cd07c21ed45eb4c238d92280a610c5a50fd9307604f809d0ed5306e04f809d14061b245c0410580ba016408285f70b7a02c429789f7140e27ac2fc85d11836276c60e89e697df1ec45f74c1d8fc6304c4728805125e30744fd87b10e42307e3cd87cc983b01f402d87090d0a1be43ca82ef05e2098a60dca070e9a27ac2fc807f00fa306c3d889fb0e121a143a486f298371e7c3f1809d0136279c60988e5100a24bc3e88bd913c530660668306982f080c35b4c138b2630462848656820b281c05889eb0bf21744331861713e6280c3d687a9181204144eb4b9784061e3435b8b971231041635f86cd0d92279c4e989ff182a1c8c3cb879b0f66145c10189e30702273c06685970a9222fc40288d711e224bc2da86b7091a0412607c335181724d4440c927110130265e689e2919724d431ec92711e9041633c867b13f61c243e086f3078a1c744ef83e70fa902ee0868367027902c603d807f0c7a18dc2de80bb016217e40828a0313d627dc04d809900f6263c02c894d1812232c00a82eb05e203a408c81370b59232e3d589ef0b0e145435f879113de027404d807f131e016c4a686c908fe279c4ff87a108e614242b388cb100a229c241845308a2278c00d843505da1ef458b4c098b5a0e044f147ff80b625340ed81f6820b18f44f589ef13ee161c05d80b10a2a17e44c7894d0f2a04143b787770f2e280c4eb86870d12006c3ff835306f60de41b189cf13a6276c07b8bfd022e301e4698c0591de22123ffc7ab0d2616b406a831c820b02c403d807f0c7a18dc2df80bb0bf217440824133919a24b448c41058f2a280c33c89eb13de27dc2c38515131e25343d086870d12006c4f385ad08e6159c46588d1100a1ffc45f88f717ca02fc05e8133020a1eac4ed86bf0d9a1aec5fcc20313a518f633180bb94061eb405d89ef13d617e42e8809b013218f44eb8bf9139e04e41b780bf13b61e944f5879713de14544f38589180711cc40ec81d17c92fe631e89d70f2e14542c580cd17ca22fc40288cb17f21e842b34bfd8f4a303a31ec37513c502ee50189eb0ba217e405d89d70f2e03ac4f785150c7a273c2c580cd17ca22fc40288cb0f4215a231ec9d70136026402c894d0c7a04141b780e9027d18f607589eb13de145404d809900f6263c4ed81190f4a0b54055813f06a60e0c4e98117110a200446985690b12279a08bc203067102ee04d809900f6263c05d8a031756045c1bd813e817701ec4c780ab18260462058c9ef0ba201fc03d898f00ba01642dd863d0bee2ff433180bb180e02c405b81191812300c04d80991802301409f40b18f8202c44f5809b0132302c2c58c1081631e4c4f58059129a1e5c50189d70f521fb434d831f0162039a605c09b0132302c608c9cf0272300c6004c0b93d6304404e809b18322f9406689d71836) (ReplayFast.packedGroup 6 0x26c0e24b2f807e2cba089c03b0225045601d8114823300ec08c4467805a119a167c09d059d071e04d81c6842700f41094211807a08420fbc02b03ed30b604d8c2c984b12fc6124713878a1c4c21a4c79837610d263bc76709da1db263acba91559240e489890290eb249c43a48ff925a23fa0b9c173085d31ce28686728e271f0438987c298e309741d54815902a01e2637c27f04c92156239885488bb1224245843908b90a6614d829906690fbe1f78c6d8c121f42408c05711c62042488c911122623aa437c2d50f4a03dc1ab8339180e15b23f5c7eb000d202e07584690b010aee15d8057101621ba44fc92b113d31ae1e287c08ca330bc3a942078f46081c33f86b687e71c9439380790ca20fca634c72d0f99319e13083aa98cb07cc1964c63856607e41234c5f8a5e1e52616c19702e60712478c751185a23c211cc2390865315e28e8aa496130ecc1d581771611312616e83e7072930fe5758a5897d714a42f387c3175a105e2e3828b02ee2c9c0354415882e021c20a4b9398622baa5acc0f70b2215aa598c5f50be601aa58fc5ef0be201aa570c06700d20f7a497c58717e91d76598841f805a1a92029c41f00a600ec01e80810106266c5a0875d07160f545f5475d80a6107c4cd87db125e1d743e083d5134d24be3ed8053083e266c4978be918a61f743108c4901061eac1ba8b1e925f1b3c5ca405398a62fa4029892f05461cfc5f487d90c42314c3648c56923324643c6492f97d2314c0468635080a10440cd81a50fb22e4c624892f0a6211f42c085a50d92107c5708be90f560e1458fc711163d2b863c786cf0f560de44ac8ae10e2207ac3514b1f8f821db41ed82ca925f18d40d2841117d2314c58f8c3f0b060e3c23e844d0f2a1c443e0830f18c11cee3d18203125e1ad220fcc5317d2158c17d841f0c5614bc3ee87d916b22c7c39f808d0822069461f441f85f61cec0088013128a1b2438887ab0f521efc3e0859d0b4206145c1841f079a17dc63084c703ee08ec3b6473b98a62fa40298c5317d22c7c39d483d807a20f2629c63316411cee20f838a8aa700a4016855c883f107c39f873d0e762fa42b18c5b0aa618ac29785e90fba2d6404681a1034a173c2c1844b0955154e62d87bd030a2fa420f873d0e7e314c0348061050e317c00986c918c21ea42a98b8298bf023431a87dd033606945c98b370bed314e62d87bd030a314c20f873f0e7a0bec5f483df18be18d40468011128a07dc5bf84cb18c31b243544c5f8fba107462ec6c90f55316e38887be98a72fa420f873d05f61b3c3d587a906fe168462487110f7e1db40c2828307bd31263af8c48883f2fa43ec87db0c4218cc31a841f0d921eac3d485a518a60db420982a318af1d9c3b587150a1d314e17d8385081e31464d3808c989b0b5c16a8a569897149c2ce855a9893143c26387be883f100c1eb83d9083e02344a2804f00d61efc26387689887104431a87dc987f30fc2c14b01802e006461e444f8b92172c22784aa82671e94580813317f920564948814984b11142554bd78f1a04cc2b34b458bf623da587c029005a157a181c2d7060523de3d08c4290fb2fa44ff834117ba179c4f585e513ee161c3d080b10ba221f43ee8b0f07c2278c5a28c3907f6275c4ed89df0f2e0b5c47b89cf0702279c3d584730d821b344e9820306aa1af4497cb07066921f65f489ff140e1c8c5ee85e513ee0d043018b510ba2179c4f587a113c62f5c497893111ca21f44f34bcf85aa2c325a4c7ff0f292c3e38e87230fb2281a4a3c94d131e2f3a461c927118521f64ff8a0716a2180c609487385de1e521a0c98f129a01ec0588bdd13de280c2978b0f0f2a21cc2c1887d0b4a2e6c5a482ef128e11141a082f105ce027404d805b162e1ef421a89e2961f27bc0588a0317ba21cc43e86850d0e14bc2c185a500f6263c03f805d18a2314c0894873931e01fc612846917ba27bc29780b100fa25344c7807f0f2a31244ed8c570b9e312c1d383a9161e0ba4626844313ae21cc37d8af90e0e1d22439ca070f3e27bc501887d0b4a273c1ab8bdd0bce27ac06687970a5e1e5416989e70bca27dc4fd8c1b140e1cb433d89ff16a2142436086b511e623c4496893110e6242c183875118b3078c37e86a698af263c03f844b08f921f6501887d18ad20d649388349893312462c8b4898ab315449b4c598896173a62bc0b117ba27bc2978a030afa278c03d898f00fe01743d6838102262e6c2428c509157249c45548879136221a62acaf70d69314e4a6898f00362d245914c51802e02cc5f04c4f8f621f3a626c0b10fb9312e03d8059017302e40af4b49929a263c5a44c4980f6016417782f302bd311e1738794988b01044e94c438ace1ad4620caf711a130fe23e80170032113461ec2f90f292fae1e5841297b3027404d83e117b22fac2194c15813e027438e87690e0e1cb44fd4bd9813a026c5ec4bfb8b1a30425fcc8cb0f992f761ce8a0291eb14745db480198622fba082c09f013a04121cec39d100227cc058809f01362fa44ff8bdd13f61edc5fd867b0e3e19d44fb87ad0fb2281c3cd8a0716a217fc3e68935124e23d45fc8c149877244c4884bfb90021ea25fcc6bf0d9a2fe435b4bdd80fa016c4a6807f00ba1c2434286f50de612a400c8445089e098c58b85c185d21e521cec8010162)) (q (ReplayFast.packedGroup 6 0x1172069c2d7196a034c54389f312ea333455f8c69126a18f4678878719e933de1f3833699eb28cc3968cf50d6a1b1454b4cf588e62a5a069c2d70a3a034c515895513a6333451b8cf18cf61cb44478ceb92661f32069c0d30cf233c46754cf386d22a32678c67b01a533ae28e8cf319d61b2438886a108a633c423986c50ace2344423885b1272120c3e684fb0e3a1d92679c51d19d224d422f856708e633c65408cef953625a44f38ccc99d31c8c3e640d38a3a0b5c29d8bd7111e207c42288cd11ce24cc43888510ad21f443e6800501a6078c3968ce919db1c8c675cacf151a27fc4c08ccc99d31c4436486a308e61a1454d4ce394a62b646718ab899cf27bc4b887cd150a33343968ab499c732546738ce290c321843f3868104a9339e547867b19b93396295846308a1338665a8ce099c70b5c65a8ce3111e14745614ce3926633863e68a8f0e5a337266fc3eb07d22bba66ec985140633345684cdb8b1a291266cc7ad06d20dbc5084cd78b5233561b787ac99a3052c57a44e18b5232aa069c191199e00dc1f487cd09c201e440a8825109e034c2db865b028a3342069c2d70bae175440483b706120c0c050835b01a5334e284848899a30e240d9835b0605333e04b80930cbd333665985f50be6332e3878b7f0f8133264f98013001e004445e4cc791da159c662ccb10cad330e22d8cc1800e228a658c43f0a9215140638481097232c265fc887066932f616b888e997721a447e8bb10db932e60c480a502ce053265bc36f0f5532d63da87bb158932ce3df87c307b21c3a658c45b113a19fc3f34caf8b5a1eb2656c2f1042132ae1c087ac9953271c4478932994f2c9c2288ca5899a132c3df4ca38dfa1efa650c7f7109d327e37e8bf6993b292c2fd8a4899372a9c55285fb15450eee4c889cd143628640b5c5170ba6195c32d83bb00f2213c0d9816702d616dc2a488c311b52ee65dc87d0993308cc572489b9136126264bc7b50f6629d264acc95192e2af43058ab2992f17fc3018ab0992b2b3455d85fb1589324e16e833498ff31fc5364b0984c22c22648c5070a022bba647c0e307a60c6a646c19d0389322e23286a699130aac15781e0990f29a453e89c715b1249e04584f10df6249c1314c8589ea13c42284c83807e00ec2bf4bd58cf61e6c5ea4c8187ce296263fc9c714b131f64e38a6717de299263dc71f0db52d4e0d1815e939701fc03d863a883f00ac20f49c78f3e0f9c3e849c394462b3451e8aa10b3226fe2848041091126ee0438748936f13e43a489b3810e18ea4d7c02b00520c724d5c2eb0f29269e295868b0f29268e0d38114933f2b2c5108599153d266e0d38118932f1c7c56340478132011a4c9c985140601aa4c7c00900160be24c6ca1901ee29824a2c01903be12a437d49418aba060c2ac493185da14b43ca492d95962ae42c78a20925700ac0148320924b0764492492994160dbc51f49278de609fc37d492584f607da491c87d0f7d006e4c0801a923f25c448f491d92da247248dc965123524664ae8918922f25e448b4913930a244a484c989121123be4be88ee91c725a447148dd92b2237246cc95111b1235e4aa88d691a7258446948bd92ea22f2490c3f516a502364a6808c9177253445d48b5929622d201cc027007100be4a1802e9133007444c4047804e011a022c0270089010e0488031008502364a2808c8027004c046401180220232007c00f0119006e4e1801a923f26cc00d491d935e006a48dc9a7003524664cf801a922f26ec00d4913938e006a484c9cb003523be4df801a91c726ac00d48dd9336006a46cc9930035235e4cb801a91a7268c00d48bd936e006a45dc98f003522d64c6801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a44cc94100350216042801a807700ec00d40579132015a003c899000d209e44c88268feb238c3fa4079921201e23fbc9090fed1fce48487f29143242445047ef924a1fba416c9251059226e49588b490c724ac431486192522182414c929105120864938820911f24b448c488b925a2362435c92d1115207e498881e901f24c440748699262235a14ec89b053909e644d82789027226c40940a9913602a2429c89b111d20ee44d883a90a323bc46e484791de234a272c91309c912f648984bc83ab244c0ea479992461e623c6c9210f19211648f878c9043246c3c6481f922e1e3240dc91d0f19139645e84e4897b22ec25e429d90d60a7213cc86904f1075642881d49027214c0ea4195908e06520b8c84502e102a641080a8901f207c0544079903601e202bc81300ad203640680568fef203c02b40078fee001a3fac7f5000d1fce3f980068fdf1fbc0034bb18f722ec259fc7a3167d0fce39183f295cf00cc5734b87807e2e1a1f7c79f07dd2d663d28b5890071ed440141018066040215ec095057906ce04981b2836b024c0da40d38042034a575c7b515d5040e019810281ff00cc07f4479806e11e222dc02508b5010e00f804281a30084068432d86ea0cb2632c37118c930262d28c08871f00fc1c74b83805a2e0a5cdc03b173511fe01f847e88fb00fc23e40478072011a287c09f0a1d144604f851081cb00a407240e78052039a074c02901d10b3604e82cc8597027416542d1813a0b420e1c09b0385011601c8044838b) (ReplayFast.packedGroup 6 0x34c56549538a4e167c086857c81a7034c10b8953042e2b62291c6810a46223a0eacaf705ae19ec44785250a46267c35b873110321fbc12881e503a9267e10081fd0de1034e10b8ad9042e2b2c10b80a114a632d467080d3126a24cc49c863d10d623b451d8ac3151e336c5348a01138a260c16b8cdd0e5a19ec6788a9f0d8a041435a899f08d230aa082c5230a4a19ec39682d70d8a2f5435a820103fa11c43f78cc70fce20641f5839507720edc40485d51a2d034e3e680d30e3a1cb438881050eca1d9c68982c71a2a107c6884ce199c224e4476893310d624d431e86bf0a4e32d468c858514762a3c66d8cdd14d21cb433d86b508d215fc086899e9a331afc16b8a3b15862a3c66e872d0cf633c45ea86b5040207f42918983138a14943f787e7199e0b5c3688a9f0e2211c440c8cc707d60e541da83b9076e1f1c40485d11a2f140c32b4d158d0a25f45d14d1392ca22cc54542898d4a1a8414481f697232e442874d1196622e445bf87c697cf2f9c2ad4b898ab21f1c2328b7e914b04341a54217814216743d486c90d7e1eb42938553042e17e45b68469114a281c56b88b315a619ec38f86b511f20e4467989c2914b2e242ff89f7159222cc3918ac70cf61ad457b893715d622925c4c9f315821c8c4598abf0cf61ad457b893715d629841b48a8691671c245c48b310f7d085e2ce87a90d921afc3d685270aa632d410b8a55144a275c06989350c7a290c6668369149e28fc1cec20317a9085e2ce87ad196a085c4598acc842f085c2ce87ad073a2a842cc8a2319e70e04548439d842e167465a839c998f149429181490de10e763d6839d19b613542cc8cd9141a1fee1c08a58873b28ac51684e10b32282210bc2d70b3a1eb41a987a90d921afc2938553073a2b345038a3d15ae2a842848cc70ba22cc432b8b8911d223ac569863d187619ec38f86b70eb2085c10e87fa998f16743d485270ab211e634c87be873b0b5c2ce87a90d921eb42938553196a034c49a8933127221d444588ed198e17441ce8b3104d62e24459865708f22b042848a96916728d466d88a594c60da4544447986a60b5c43a8ced0c7a220436486bf0b3a149c2b18ccf0cae22cc3c385250a4634443968bd50d6a11a42bf80eb08f20cdc26a850919e6299a26aca8106d2296a23cc4d5006a0fac1f4823115ca22943f5847903fa142451c4d11959e142454d4b898e361a143e0828704fa1a9c37a86f908c613cc5c448b3904216d42db8cf10cfa12c42698145093222cc4044ced8042008c1834cc78b3a1eb41a987a90a4e312c5f3c559017e1a645f3830481a71f343968cec8143034c0504bf78b0e145449a89391186117c66388208143028456c80a1157232d464a80a115be2fda686c8ed0cad2fde5fb8a5299ff293c67ec71d11192fde5618acb05ae14745fb87cd0e3a33c4662c88d15a12fde28e89351272230c22f882111da159c2b48037000a2ab42e98cc4911b1a1438486f30f7e1f045938ce28143325465a80a1159a2aec5578a550b0e145416b8bf71a0233f2413c88d11b62ec41c940a1992a32d40508aa315622924559851705ae174c3558d0119e22ad2355c6c9156e2a5408ec7231122304a050cc95196a33fc68086ab149e291c5268a4b0a2a161c2e98d0d126a24cc49c88c308be222c47685490a8a159c2b485b50b6e195c32d80a1087212440a28481023a116c0688827114534364e38ce7947e0c2c52146ab9a0e0b5c6808c95196a343428e86ab19cd343e4e38a6306162a22686c2d7154a2afc685c51519e134261c08a868d570b5c6808c95196a147467886ab1535340634287090f7e1f0435084cb19c706142fb46ab8a3a0b5c239856717ae23444238ce30cf2216c49c87110f9a1a8438e86ab08a61d9427d848299ff1b246838d01148e29345258cff14a2291428a85d30ace30d45fd4d079a0a2a9c2c48a989a0b161c2c68a929a031b246808aa5152e2b0428a883e9a031b2428e8d01159220fc54c4d018a3a0b5c3648ce30ace15a40028d0099c723344238b6712721f343918ce315560334681c5d30a91340628e803708e62a4c54e85d30e461f3449a8939118620844768cc499c7211c32a893911ca1f443e68ccf07d60fa43918aab138205aa069c0d319c5336e4e383e706aa302e1018c0a81a7325465a80d3159a2aec5628a5519b616345504cdb85ae1474503898917ee336c67ecad30cf62f5c2398aa099b71a1438486a30f7e1f041438b3097ef1b2456b8aa108e6159c5eb86550cf623945698bfb0e122fda069cc95196a034c5268a4b1492336c67e4c0b9816324a67ec51d19fa290a67fc473148933f64eb8959199a293c67e830b147e271c49a845f17fa13845054cfd8d7e1b245288a450e4233ee33d8cef88e623da069cc95196a0b5c0698abd156614746778a8899eb1b243514cef93ee25e46668ce799e22b1a069cc95196a034c6778a3119ce24d431e8a8513de25c42c28ccd156a33d43d44cf987ce1ba267ac5850d7e2a545ea85990406336452f4cef8b1a2a5c16b8cb50a3a2a046788cee81a7325465a80d314622ac46738935126e24e44768a85187618f4455888113de25c416b853b199a2ad467885250a460b5c67a830b14be0f9c1aa86e899eb1cb44d8896f0d7e1b245ea8ab7152a07f428480070cae1d6445185d5043a)))) (q (q (q (ReplayFast.packedGroup 6 0x34c05045e180ae237c2f040d381a6192e50385b1155d034e069864a882f1f0c3df84170b91192e4b689eb16862a0a258ccb30bd217ac66540d385ae0e1c29485e70f861efc14585b100ba12c462580d315b62f122d8c5e70f861efc1458529161e2fac384871900d605dc0c085cd0abe13c461244b18bce1f0c3df828b076a0e1c02c89ef13960f7c5d68bd902820cbc36b8394820b02b45a940d385160ed4587859d189615643d680bf030213341a983df00d60c145ec8bb8814332d406980a114aa294c5268a47020a291c5268a4b0ba6145c2ff864b127212c447682dd0b62339a357c3691485192e5268a4b0bfe31a467f87cc896324d449c88c3104223b42a2867908a616c43508711096116c636484b1948a304c52841058b262912050c10501422b2a1c4c67f0de102860698105154e2af428b8a35159a0b5c0508cb509620e244058a1b019a192c2d8887110f2207c5be85490ba21abc446c67b158d16c628b82d7060a0ed410f8ac70b62152445f867b103d1cd63908aea8b630b5c18283b90c1e18342ec85b10e69202e2d287ad07022a2239ac9f512ee26e416b8307060a079c1da8aff043e2b9456383e9049e1cd41cc87cf0daf214c49d46af93ee25e46598a8889630d4c1ad87ad0b4a286a1c4ca3505ae0e2450d80cd096224d446188750c960ad62a485d10569192e2cb8a988963343c3e686c90e462b221c4c5a50f5a0dbc66d8a62856b1534182410581a6028465a8105158a2b6455785d30a2e28f450289c9130e0b5c1808a230b2a0d6c06686d517760ad40f188bf118a23242fc881f1876216c41d887b0cf20c141da8a9107122a840208b03024a06b432580eb09621a943ae85310886160a258c6bf0f4e1b24244843515ae1abc15987588713288c51e87a90d7e1b245508ad70082270c40581248603169467987ac856b174c28b82d70b2a1b545dd81e503ce22fc5b38869103e239c2db85b50cae05140a5844109622bd2082c0d3014232d40828ce082d7177c2ee8afe820b0b5c65a810502d617fc3048607154a25cc4da89f115860ad45728819102a227c416888d143216541ad80cd07120c044828bbb03ce2314464885b10f60c141dc8809152e010422c85030d8a122a322c72315d50c06066835b0b2a0b5c32285df0bba20241db81e7060221c443c881f16fa20e42a58b03087a116a1c4c6090bfe0b5c28c851b07121b5a446c5a50f521eb4364836f07022b043918c3e8daf26d44b987eb03ca08cc4f882d70ac616541ad80cd060e21c443c888916fa20e454b85471606010422c81b1024a2bfc0a78103076e312215ac3e90f9e1c7439a82b48c83049441d88fa87131e1c28989f1136a25cc2fc86410c8a14fc2ef85dd07760e2450c85a50f521eb42bd86bf06de11a459f8a60877707940f38bd087130d6c183887910722c0c54b416b996a1f3438e816b18d20ad64468abe82d732d43e6871d0fa20fa41f583e105ae0e1c15a8aad130a27145008c87151e145c2e98389144204341b3834b069e1e4c17882f3007a0eec2c2816b11d2239c410888b0b6a1b5c66243bb8afe15f423d8639010e084215accb50f9a1c743e883e907d60b5c15a85170ba60e2468885850b4a0eec44688e911ce2874410888b0dae16d21c4c5d30a2e0b5c1ad80cd177622fc464886910f616dc1c48304920b0d6c36ac0cd16e22eea15ac7cd0e3a1cb44468aa8820b24cc445893505ae0e1c0828aad130627145008ac30a2e174c2ff88210b6e16d433c81450296052424682b515a2223438487c10f7e1be40c2827d055617dc13184cb03b21a9a15ac4411266222c49d8bb10d06124424986d50fd61f9c4048ae5076e079c15a8278820b24dc61d893505ae04142ff86090c0e2a944da89f112ea27cc68a86bf0d9234245608a97157e1c8c28487510eb21c2413982b70f822a1c40a8b7f120a12bc3814d1593e226d44b98875106a230c16b87a90f5616142d2835314322a5c0668307060a2c0c0f281e7077219145dd85471a2e11644044d0993e226d44b989350c7a24cc35f8a970cf62f7c5ea888f08da146c4cf4105927223b40828aa51a122afc68087090d921efc5608a970ba2304a684c9f1136a25cc49c88ed126a21d416b8d090b0a169450c8a9706b60334183830503ca079c1dc8d15101233c468bc5190a361f9a68ac5dd1a2d342649c88ed126a22ac16b87a90f5a1afc3648d0915822a5c50c8cf10a12164c60980410a7a122a457c5a51955041649c88ed126a230c08288af0a2e174c5dd8d110b0a169432b8a1d1426142468086c9143d34463d68cd918220e0466d8a0c9823336c52c48af93d625b45418aa91a0232cc68886c90ba21eb45558a930b0a3042082c93911da34542d2810506a60d6c3d58a1514261b242e98c13143d041649a88c31a2a161449982d70a4624e4476888b10ea33b408285170ba620842db8bbb0cb61a0c0a2814b0292264445781b2820b24d443a82d719da34542c28a9319e226b449c88ed199e24cc43589350c7a041268ac2d70f5a3444689c51719e13446541836919b6297267ec5090b32195a670ca3b146617fc51785d30a2e338451b8a2b1a2222fc5b08cfd0f99344668887ad070228245ddc595177534462c285a50a9203345044ce185ae33c266ec523111e14943f742178a121c843a840d3842e) (ReplayFast.packedGroup 6 0x222400e894312960e541c9829700f2206441781010607257418586c90971040619b8335014a04040fd87ef0a322412115c64b178a1f043df83b507ae174443e8303127e21dc4388879005600b45768b6111da1f444e383e112ba0da418587ad0d7e161432d81ad08660acc11581f906921e44353426b80e60e1c665826b0bf2180c60a426b870e332c325807504d62dc449a8bd896e321d418183b516e21f0a135c71d070e1f043df83b50ba217ac18183df10e221e4135828316c223b463f87d107d60fa46438a1106de21043d54c8792c626944f085950cb6195c0d884fb19221da4546407583c601d45e287c10f7e0f5c43e893f005a318425cc723130101d603a81e703ca008c1c384b90bf2180c6658c15990e3052665c05900b621f41ef87c2990f218c384871b0e2224fc20b852f156e1c8455a4c158e3a0e1c3e087bf0bd60f7c141865d0d921d9a25cc2d7070e31fc4f089a510821eac1b78a1109722f66384871117a32a2c5f78a8c89731f043df83b50ba212e2420c6c90cbb1c8c54644b98b2a0334182887916fa23b45dd85470cb6195c68b81b10972202203ac02305ae210403a83eb0c121972420c93510ea2f1429f860310812f164318b43182a1c244ff872113f5218e384871112fa1c844c04841926a117c43a87bf0a7e17442c385150d57159c01b8bf680eb1aac2fc86070c0601d2355c6ab0e121c443b1ca8b0e422a32355c2d719963042039c64b05ae01cc2fc86090c0e180c3b186ab0f9e2bac1f0884117b22fac1b4830b0f5a1afc5dc80cd060e21dc61d88630dfa2d0c004800b001a1b245e248638f821efc43183d7005624fa5e2c98117b6238a430c38106d22832420c7cf07d22bac16b8c3f12ca278c4f089a5150a01e42978cc5105e105c2ca80cd0ba20c1c48288790a3620e4081812500822a02355c2d7126a24dc43a8c3b19da202c5e48303076a1f0c3e0887d16e21aac5a1476380e6180c30386090bf2192c16b81e3004607940f388410f9e2bac1f0886117b22fac1b4830b0f5a161443187630f860ed45dc80cd060a21dc43c8c3b10722d0c004800b001a1aac0d88b0311c52ee65a189710b4a25423b1c82d0f7a10bc21682850ec60b3449f808712e216940e2486386161afc1b487c10f7e14fc1eb8877127e2bdc01686a70f221a141a4897d03f22f52430c7cf07d20b5c61f896513c627844d28a8510322b94297816b082e24fc38d87c1076a3314066830510f22df45dd85190a361fba420c64b03ce008c03986030c0e18242fc82d7126a24cc49b887510d630ec40580750a7e1aac5a1887d13de1f0c29783b50b9205045ec8394905b17ac58946ab8dfa250c4a5871113022d345dc453f8f821efc1da83d710fa0c1449f80cd044725c4457895080eb24d443a880b126621ac0f381e500460b5c2d7807507d225944f189e1134a2a1440c8ae50a5e105c5b887c1076a0c14063886315b61fba03ac07512ca278c5428b710a5e105a03ac93510ea202c499886b11020b5c2d787c1076a0c141ca80c7019a053c420882d02020cdc5428a11190e2962039c64b05ae1f3449a887519da2f24111807300ea0c0c18383b5019a1f0c3e085d110fa2dc45fb8b4312e225442d28d1080eb0fac3e6807500e601b449a88751792202c16b8ced127223b4499886b1102078c0f2865d0d562f143e183b5060a0e541c980c7019a061c0c683370a7e196c2c28cd913b62faa29fc5dd0a7e20244308820978b1f3449c88ed0ba221f45e246ab87d624cc435893511020b5c3e087bf076a21f41ca8bd10d5519760f2807300da24d443a8bc910160b5c676893911da24cc43589e319c22dc438487110f862a2c54683b515b60c141ca80c7030e1fbc40685dd0a0e1972670c93310d624d444082d70f82332c1da8a59072a2f460c6833697930edc0f383028447192c3e6893510ea202c16b8bc907ce088c5ec8bd106060ed43e18ce10f812f463e6893510ea33b449c88ed03c607943558beb06d21eb42c28ccf19c21f0c1da830517a22d0c06385dd0a7e250c40488210e121f9c340897c99c317445e846ab926a21d467687c10f7e0ed41eb85d1060a24fc066802d128625444ae8cd90d522fdc2d286aa84470fa43e6893510ea202c16b89e31902088c18183b50f862dc43e04223934a278449a887519da24dc61d8ccb0dfa1c445468c910ea2088c3ab4ccb934a24d443a8ced0f821efc1da85d1060a2fdc0668a85198b2844643c5a519b12f262d7864b0f9a24d4499886b10ea202c16b8ced190e0ed41818305072a079406380cd029e21044218bc9109206cc6628ccb131621f43f787bf15b61c244fd4ccb968607940f1893510ea202c16b8ced005a250c4a587ef0fee14642ee882117a219e43534cc5927223b44f087f70bba196c2c28d10990f1f343e187c10ba221f45e88b7097d725745a14bd1927223b45e2cb430e222604609896897731d4c3a882b719212dc64b28b538e3624fa59fc36f18b92b6e28c86811041272e61d88c4938714542b4480b85ae0ee406783048c9728ac4aa89d31685034e05080d30f6a192a069c0a101a6202a4bbc19d0861237e009800f0079218e119886304aa0e5c051814e8e171a1438586a6913f0104245480b955a179c2948b0f151e1b5e5018b42820b0f645bf8b27099a1734082855e81a7)) (q (ReplayFast.packedGroup 6 0x23d654d88f508dd264e3da84e50e42336c52d86c710a913963da84e491c31ed467445a39a921c2449144e599b6299207cc7b501f22adc2d087ad06d2336c53340f985ae03e21cbc5a70f5903e61c388e1130227fc3da8d3719e22b3a05dca3b151e2b540238023072e17e44c28a03153e03e455c84e5155a2ae42d186c714022714501898513061ed416b8d3716862b4456187210c1a183c28b80bb126a24cc49b893b10ea2b6c410886b187609e440586831a22337c57f880d0fde2b940a5824f073102ee28b860f0c1a1c8455c85a3140227144c1863f10962bac40a8a69109202ec51080cd0b2e185443c8b7d1072152458185db036918562cb8ae50d8e2f244058d1f0c2a272c68840f98c1603e4561484b8f6a0fa436cc72b0f9d13962cd84e5171e0e3638c838c8b73026c04f89f30bca19ca237cd49157e25f45a1439780462a7c23783971571168e1ad8355144202ec53443978d8e28045018985130618fc69b8ad117de1c8449a8937127620d443a8c3b04f234441cb85850b46166c5108aad06b6032402080cd1a3e2c0c092884b031206d21cbca03130a34dc568872117de24dc61d8d110f6a2d0c56182d71266148c445886b126a28044e289830b72264c556851710421a0c1cb8af51012337c36c87e702960e624c9ca03130a17b46a284e50dfa1c6438d8751132613ec0bd86768b73280c4c28b43158634dc5688a01138a260c27f84930ea21bf42728aad0a2e2bd4341882089cb17b42938b8888df008c54f86c714022714501898513061ed416b8d3716862b445618bef0e42147449a8933126e24ec410886b1116148c61d82790d063444237839719be20243f3814b09ca0e621cbc2d7077205141cb84e58db216e2237c4ff08de124c2724d499a6e350e3428709005600b435340b18162350a6a3c029005a25b42f685608163026c04f80b10ced35162f685270ab502ee0e085a30175350e04d809f0ce925d65c7800912ea17942978d390b9206e40af4d4192e227bc5a18ab09a7f17b43e14d3d806e00cc2b54225844a27c269dc67b111d34e62f286170ce12bd62dc85b5029605142ec8af484f30edc0f382b9049a1c0413c4afb85ae2f24405830715f6202269bc21f07b22e2a470c98113fe145428e8aab020a2b0230ac07915ca238430a851715fe11642ec85449a6b11cc699c6b50f0e159a67fc2f119fd1d6e15c875a9a63080c6494d2f8cfe07f435b4d2d8a0e12ec3a84d2b8d021fba235c46b1a4934a6149822e9a4f14a42f3855a97670d6c5d9432b8e6e11c462a832a9a4b147c2b34c91812e3242691c5150acd34866098a8096eb04342d28b749a3f0d6c0648bc915fd3476284889e9a1334242e34d1b8d4e249437c4d198bba0eea687c509153d175e2eb8d0e9943196c32b81890366141c6504d158a122fec0b7865e9a23141437f87509a1f05142db44b58b6e12d42dc4d098346173267fc20f069133de0ba80ad01c9334e01b803119a626a2679c5d31585339e38487c499c31c2435340c985ae0ee40644ccb95ee1af2643c3eb07d22b9263fc2dd19ed275e4eb800f0026004446e4c158d061f9a604c5270ab9110626e84410de1053e0c680a5029d2fce0c8818b024d2f6600888d6977300444894b7b800a33b45f9895a90bf167c42f4b718d920c2a5a9c84b15ca06cc27e865e90bf04341a5885f069e0bc41798559088600f2482c021003e000409247338e660952456c87910720492417c1e515e91f2e23185588a7f146c063854889732bdc40d40a1902a12e457240238142008c29f41058bce1efc3e18529020a105a3a9ca4f0e42294236bcc770a1d1aae3918a508c971f0c5a987c08a7f275c4ac8b43148512e640480730fd5120630189c2804702840118a8913ee25e45a1445795921c84563443f8a32146c3f54103814a040a184c6850d450c0e40a8ae510321fbc404816b00e5034e15984348047034c05080230f6a1ee456983871312281c258853b043e1c243428ae10f7e24fc13e828715f209ae23386a68047008c13542fd8a2a2aea10cc88f115223cc24482190d7509ae1358a90852f169466a426b940e26245a1407581f22a3a011c02301f201d2115c21f12fa2d0c1a087c2844b252c0478b42844310f444740f9930a1b5a03ac023151d01ce28c84570a89008e325807306a60d541ad807505ae192c01180f910fa2f143df40f985ae192c0118355178a1f043df83d7060624fa011c35b06aa008c30180f90203276c4e78c0913dd03e65f58bb919b1008e1aa835b02021bf41a987cd126a24dc49c887508be30ec476822b0f860ed40118309017e03e404c809b13b6273c09b813f181203ac2c289c313dd03e65f58cd90b0a2ee428a8567168611cc4b4402386b60d54011822503ca079c11082fd0ea603e45f489fe81f3117c4618beb19b216145dc8ccf17ca14542b385df0bba05ac41085690a9600dc21f880900ae212c3f388a301f2116c0d984810cbd08ae3e6893508be230c1aa835b0ba221f45f58cd90b0a2ee428a8b7b0d5504063e087bf07ae174443e893f00120074005800d12862544457891f0c062fdc3e6407594b2331466c87ab150a1614540860300ea24d442087cc80eb145445640738c9601cc03a826b0456182430386030f962f1416b87c10f7e14fc1da83d70ba221f4438893f15e2) (ReplayFast.packedGroup 6 0x18dc3a185e712fa25b43dc867b0a2a161c5bb82e711ba1e5c5eb847311c52dde4c78b7718222592663c7dd15bb33744b243a78f26003400580090bf2180c2fd8989117a1f643ee82b115ba10341d38ce901192b763ec87dd05621e4c4a6806100be018c6638411011a2b74674c4f30b9d331e3ee8cdd0fb20ac4663879308262ddc04481a10f821d1437285ce99bb0fec200898f16ee304266dc3fb0fb9336635d80f5133d331e3c9800d00c61f6442c87dd0e7e1cf4255808d0342173a608c37512552e3e2c3851517fa0e945dd4109971e25943df830b021226243c98b0f12da25e44b886030b0e1454605c96917d71afc431870919f625f25f3c67b11ed2ede27885cc82131e4c587806100be1f0c5c782e705de0f7c460836908022d6c3ed84f90b5a2edc0848131011a0a942194bb78052009c1a78137055e06dc0464b8f8f862e265b7896496f71e9c20f4b77931e0c3457e4b6f801600241ea83c505f12cee3c9859d0aa52bf64c78af592560f544b24ae9929a003400580090f4a03dc19b8885108e2ff44e1851d123a16c445e49f388fa160a4e5c47316b1264e0ce81c6922f1e845db48f58e3e2ba2470c0e1063522b63d0856b18821aea427c7a108e61b1402086bb023f047c244447788ea11dc378484187b60f74035466b8f821efc1ed83dd167518563e087bf0d46061433546118a2a162c06688c70a95109e0f986a283ab17b43df87c30516075403584c90cde19dc213819d038507560be818103a916e620483aa87470e8c3dd8a768acb0e8c53b454d93ee004400789168a470d8c1a44505860a2dbc2a444eb833e044a21ec67b15f90e1e008801300750cc60e0813e84f315fc136c4f5071d095627b838e8433169c5ad41cd812e024424589e4836b17b42f785e517ba25b45bf8a8281f3145c2db40bb839a09b412a401f8042007c0028ced115a253a03cc023070e02ec03c89d312aa03e42fc82190b4228c43058a33168606d2112cb7d10890866515895513a617e45c78b8a81f328e407c8a2a83ab17b42b086770ce213ac262851081f325544e987b505ae34dc51b80f90b4e16845178d0b146103e64aa89d31a6e28dc5f78935110221d43da82d716b6289c1f380f914621eb41a9833701d60cc451981d51a2628ba0eac7ad06a609e207ccb5b144e25544e98d37146e2fbc49a888101f2014419b40f996b6289c07b8cab141101e605d802301f207542fc838700f216840da8225150906d62f287bf0f862b8414583df02ee05f42e5867309ce144203cca8d070e17e410c822500a210f44388b61109621e441c8b7d0f6a18fc4f089a5150e2a14306860f0e4601e461f884f19aa336454085051506145c0668597160606d42a445058bda351459b8671015605ec072443d844a2a1c307860d0c7e10f454185170f6a1c8c540850519b2320452c8c0b187d141639189a513c20b5c67687b517660ed410f8a8b0cf618544108935109510f616b8a8504f315345cf42258c162a1a10cc5e50ce21efc3e1817d05160f7a0dac16f0369075613c81d50b42169c2d582d70c7e168c112835b04320c8c1f38b7b087a2ddc55189ed1362350455a860d0c1e1c84575893510ea220430a81ff192510f62fc860b0b72148c2b28934844b273c50b89510c162d0c50c42198b4607542d085a70b561ed416b863f04322ddc50b8aa312de27b44d88d41156a145c306860f0e4219ec40f882110e224d44258614843307542d385ab0b0a17e43da86110c1616e4237843d0e420c2c35f822511e62bdc243893704321f3a112c225168621544b4422590aa2a5a10cc22508de0b5c10c85e516861f0c4a8896d076a2eca10cc2d719da2f243da8a19152e2a944da80c90a2a033433d847319be0c1c282821883ab014416b8841126a24cc49b8875110233b40ea83e71a6107562d18b5b01621ed4532899d14b6276421e86c70c1a183c0ea456591021ed430986110c160894237843d07ce0cdc64980330aca03ec0ff81fb103234ac41048418b4617e45c78b5b016221043908aeb12ba2e2a420c64514c9148e237872115d610f65f58a6084f327fc4c082790b422adc3058b43158109e62fc8b8f130227fc5c540f98176008c07c87b5151a258c4f089a504f216142d585a70b4228445418a85150210f449a8ce8887b010428a80cd06b60b5c461883510ea20842a58125060e03245e48459087a03c441744e58be21f0a13cc2790f6a304213cc2791266222c49a863d10ea20d449b80b10f6a0b5c19187a90f5a1afc1a98ced179225944f089a519b2135442080411a5e1394542854d15062ecc0668597076a2c0c092864b043e06245438a8b0a46145c0ea849315e915362f6852717cd139631e845f0b2234d213cc7b50f9a21043d440f98176008c07c82d711c224d443a827910fa02c42d585a7139e27ac2a68bb284f324dc61d893510ea0b5c13c85af0bca2d0c2d8846f0f861efc5a6896d0e420ed437e8bb30ea2254427d81c10b5619da13cc9350c7a24ec49b89330b461ed416b88f504f2169c2d08aa31a82344c55a4279987621ac3da82d716b61394390827919b61b0c678867b17aa34bc4ce8a5b12b62764530832b19ba080468881d5101a331c1f583b9072923d649a863d08be168c3da82d713260c2c5ad86bf0b0a169c47a8cf10cf62f7c28a84731525))) (q (q (ReplayFast.packedGroup 6 0x2c00483bf11ba0b541ab833904062bd65d4895495e700a40138381026d0efe084802900562dea0dac061036a090e20287dc836b003400580090c6218d45bb406192ba0184045873f0556100c3a182a5055e06d400680090016006c4ae897d0cf6244c289802d00520034005800917521f7446b8af5040624742a9855f09c21614331859d12d223644bc89710a12213a0dac97d16160efc006800900161e8c00d894d005a00a4013802b172e1e3c3ee81b50d1e26bc12188dd11ae1b0c5b78797130a24745cf855f0b622bca0dacb0b077e0034004800b0f46006c4a6802d00561aa435f89851752235c5b787c1135e1efc46e8797123a06d42a985b10b3a18da5cbc00d0012002c4be8b0b077e006c38e87a30cf60424016800d0016002401589af0f2a1a9446e86bf130a2ea446b820312b22dbc35b879711f62474443852709c20ce44b880f711b12c2e084800d001600243dc8b9711a52bd6006800b0012145c28a8af480c32574030800b011a1cf427c874104ca0034005800900362fc44be83bf16152fc6006800b00121b044714b0b8cf61f7438e800d001600241f08b0b12aa2ea44894b0b8f46080c4ac8b0a972f0fec5c4c3c5075526be084802900560f5418f495982120d4c1aa89af12b12dee1ba831c877f0034005800905ba0efc1fd88d296ef22f428e8970877f0424006800b00120b7416a88d312b20efc1d54109801a002c004810912252dbe38f8b3b8cf62e5a592c2a505992c3e3da83eb18d92c36006800b001217442f288bd0a2e15221cfc39f04c52bd648f862b11792b7630d87dc91fb08341fe834e87370e6c1ef47f98352068c1d7441f8c4a2c82084c10912b2107c57a46538b422f3220fc10912b20dd44b2416d848a092415082ce82131e4420f89650212158c006800b00121b3446b8add0d92006c3c8802b00c62cec135870912fa1c7c33d86fd12d21afc4b6879705a6252c4a1801d044603342cb80410ff2115422c816d05de2d6c4b085a10f7225e42848653161a22fc46288c911fa216c41d887b0dba12245818d1f049e11c40d78ae48ca7142416985d10f860ed4182887710f230ec41c87510ca62c0a586c0410b2e03343cb894b128600742a4853f0efa0eec43b887910b62bdc41c84890d6e2c0c23881af133d0eee3cb894b12860074183880b077505b62cb80cd0f2e0b4c4a58943003a25745b782030f461f0c35b85d111e623e45b38487107215241828307160605b41dd47f992d2042459d896d0ac6088c2cb80cd001a002c00486c900361e44015806304d61c244be871f0cf61b3446b86bf161a25745b782030f461f0c35b85d10ff223ca586c96902122cec4b685630446165c066800d0016002436688d715ba1b2400d86bf0f2e0b4c4a58943003a0bbc5ad89610b4225e4284889f11522d9c243854b0a8e0c1c4058d1895bb0034005800906b6088c48d464f8b4a0cfe1c187ac861b1f6c31a863308060232084c10912e20b4c3c9800d001600243278b0f0f7e1f0c4b683b5061a1eac3d685ab11b225a419f891905ce2374586835b15b92c3606687970d7e00340058009060a21dc57b86c90e12006c4be898f88e619ec47a433f8f860c8c5c4430d8c9e1e4c5878971001a002c004830d067e22f2495c7970a2a162c0668bf117f90c3649581090c9e1f0c004800b061a263c17c83a10f2600343df80630b9a186438484aa92570024005864f0f860c344c782f9001a24ac59288bc931f0c34030805f05de0da41ef492b8c9e1e4c587833f12e1193e08485ed12e20024006800b0bca22f419f864e90df1e94586433f86a625b428a82d30f2200b4006800b00c60024015826b0d4a1b3436487090d7e25a446b801b12fa1624239867b0e3e23dc2fc860b13121f741f0833f0e762572327c971021217b44b685150012003400585e5117a1744169879100c600ac3d685850b56236413587bd0e1224ac4be87a111ba1edc33d8797044a2ef2084c98f02121eb21d3c13f027606640e34109931e25c4327898912f20e9c3c88585021221ba57ec515122e30d4609486f90de1eaa084c585131e193c4c4897112f20024005800d074e04242e885e7117a25a43d9851d122e233422f888b11d224d42da848d15fa1f8c62e898095fb1e743c8800d001600245fd87cd13021c7439688ef0e0e1bca4c7c9710c9e26243c98791131e1e445bd897912da161c1d387910f5221be4b68515001a018c0158c0b04d5193e4b889790012002c00683a7021217443c8805f0052009c663864f05d20bbc46e895d133621bc57e896d0f2e2e3c4a8838113262dec09c4afd90de1e4c3c8898f96f6154a437c9710c9e0bbc4ae81090012002c0068cc713360ba446e8979074e1eb42c2898f0b5225a446c847310de080c56ecba712a9263e177895d0016002400682e911ba17444bc805f0052009c031896d0bee1e5c5c7862f0c6216fc4a8808d026e102c0e387db078a0aac1d7464f8012002c0068add0fb61c744b88109198e25e41d382d30f26017c03187a116ee18c40d388bd0bee14742a985850b5225a446c891711aa221c327895d131e2bf407b835306f20ce4608c20311ad193e2c28969122e234457b84730f4230443d5834f0d7e193a608c79116f52dde4b8800d0012002c3d08109198e2b743ed84f912c225e41d382d3011a) (ReplayFast.packedGroup 6 0x2fba084c51d0bf6159a02fc2a1086500b607586ee805714742fd8568805317e43ee401d8f3a1202006c5150ad5002e1b3810d102d0026006800b0012244c00e81cf001a002c00482991a8600a446e802b0f562e9c3d686bf11ae25a44b2897d001a002c004801b003a042401689790fc6262446084010fb60d2415784f90e8900b62c2871f0cf60034005800903a225542d088d90f2e03344b8835b008211cc28a88f511ee23cc47c85f916ce20e41c88b0d025212240d68642805700b4015898500be0a544c0405f930a017c3d58985039e007202fc985003a017c0e7c36912c9017e005898500be1b3409889690d7e350c4be801d02120d34004801d034a0cc4075871f0cf600a43d68585039e335c2d2896d12e21e84239851511ea31042b541cf92f214240d280eb001a002c00488d711ba007446c811506b601040e7896d0f2e0334092883718761d4437e891b18d610044b0898907771e6c01143318f5a16842d5811482630ab4108405f92ca00744c2810900be002c004836906920d2c5d387ad0422021c1508433026204542d081c480530074084802900560d8c18e430d8d0a3382170c2e10a36223a15ac58b17f90a66015802d052b1c44630401d803a259211fc5090eb1088e2cf8c0883971a3c3df414f83ce20ba031c721189d01863db867b10890156066858b118e2ef2013c7ad0f521b341c2401d92ba00340058009005601844c4801d130a0cb446e82d5078a1f0c2e8802712aa2f8c0e888bd11b21ecc28b8055123e16842d140558a2e1e5c2c58bbd0c162ffa013c01d0012002c00683c5130a1f0c2e88c6b00560cb446e806113122574016802912f2053c01388d900c6157429389710b1e0152031c9790ba2042402f800d0016018c004896d0bee088c48f852f0f521a3c3ca414f92f20f143e18c6b0dfa002c004800d0f3e042402f8063029e247c2ce85f712d214bc3ca86790d1e1eac1bf88d7169a218c388801b04061adc3f1850911e1053e2c283c50f8617440058009001a00ac19688dd00aa25441c085a912da072c4b440558c060b543cf8109001a002c004835701ee088c48e814f117a1ecc28e8569119a2354443833711160152111c797044508ae0928bcb0671088e3018b8e83a316ac198414f805a00a42f385290abd02ee2ff87b30fa201562db83e102820eb200ec00d001600244898009001600344b08061131225744d788dd061a25e402a814f06ae02ec48f801d123a073e2ce85270aa500761ab85ff0f6a0f9c16e879f1296250c00e87970ba6145c5dd86d5117e2d845788869103e1f5419b85b5039e0a6407980ef0881053e030898912ba0c344bc80550b5e017c031895104460e0401385850b5225a44b685f70f56053c3df405592ba0024005800d135e237402a835515e90156004800b001a25740308989061a25e44a688bd0b6225b44d788dd0f2e25843cf8055019a25441c087ab0d92006c3f186cd0045072e3e087ab029f14543018bea817725841f382dd0c062dea013c029004e00241c088af027e04ec0db811880ab25e41df800b001200344d788dd0f2e22f416e898900aa25441118515017621fc5b38487056902ee4c489790702002c004800d0f6a0f9c16e879f004e00ac19b833501d607e457980bb085208fc60840bb8c060efc0058009001a26bc46e87970f861f042e88be5117e2d845e287d480ab0efc0058009001a26bc46e8797117a1ed41f382dd0f3e042402a8305076a1f0c3e085d10dfa02ec5dd88bf15e2207c19b867901ee317c48f40bb85ba1e5c18283b7060e202c4b480bb10fe2d9c2a3845907762bd205dc51b0a320b744a58943003a0cdc19a80f3039610fc68b87f30fea2024421886708b2140c0a78547117e231444484bd07320a5405d848f15c901561df800b001200344d788dd0f2e22f43da83e705ba1e7c084894b1286007443b887110f2240c5b08af111122df419b833501e603dc077891f0a5e25a43ca8679103e146402a83b5076e0ee43e187c10ba21bf42a38459101a2f143f7822b03a21b7202ac5190f6a252c4a1801d072a0e4c0e88295087e1fcc3fa8ae51086219c303814f0faa0154399430d8016002400689af11ba25843da83e705ba1e7c186895512b21e5c2d185a10b5625d44b888d9117a03dc0668be3066e0ed421145a38016002400689af11ba25543cb830d0f3e0cc446c80cd0b46211440f8b7d10e20c141da87c3161a165c47145a380160024006867b0b4623ba4bac96107ce0b74006800b001216142d085ab12e223643058ae886630e04198495992aa003400580090a2a145c48f88bd0b42185c4ba4955801a002c004891d0b4e351a211cb9906090cc6014802706610c36014802706a60d5c4a889850b560cc2046c8870671018603087db16ee0024030830d133625740468985001600344d788dd06ae2544579895912aa0d4c013802b0806084c211823e811b25740308b77061a00244cd800d0016244c0058009001a26bc46e82d5061a25c42fc805f00c61f6c1f08403080a0234317862512f22dec4a884e115e617dc21087c296f7163c5744b7780c21f62585c38116710efe2c38595044506d607e856880c32574006800b001201840da8913080a003400580090fba17e43138635034e06744bc897115e623642c78bfd11aa221c07b87a5001a)) (q (ReplayFast.packedGroup 6 0x184a04dc08f013e27dc0e5807d00fe1a8437e87110e1227fc4fd87450a121b0438f898f0c7a243c3a88b511406278c43e87ab0fb610743e1408f9406301450186bf013627bc36489ff0d9a274c0478a0708e61e8404f89f70a1221f42c681cb00fa01fc0c586a70dfa1c244fd87450e3e19ec4c787d911f223ec31e87db0f8617e41c88887121e0f8449f88f709121d544ed878b043a089c19a418b8d36248a047c4730f42027c4fb85090b1a262c04789490fc6180c391898111ca242c4538d150cbe1d643a8848909060adc15c84bb0082087457f86bd16a62bdc0c589370fa5184e3018bee87e30bbc20483488137026c61189fe82030b9c08683610699026e2b183410d7e01f403d807f14061b344ba89d313d6026c4878935180a275c58f810113c6080c3d1807f00fa01ec4eb82d50646027c4fb85090e9a0fc437e870913f61d1438f867b0ea21adc5a888fb110e20143ed43f180fe01f403d89d713d6072c02d859f0d4e00540f18193139e0e0430941938f2e010458d8c188203158c4e9807f00fa01ec4eb8797013e27dc2c985090e9a276c08089df008220dc42d848908e2278c61c8a0716a21e6c58a872300461f343e7875903260a4c1f8409b8d7e280c3668563068225d4602800281330b9c433896d002a266a001c881106a27ac4e9874d0ac6026c04c807d00f6016403f89d7163e277c16a87a30406000c19c89cf01d6169409c8c0101d215fc00b847c93bf274c03f807d00f6275c58f8797013e27dc2c989db02020334020812513c603ac61c8369102e281c5a883bb13bd2c7e1aa8b1e9717158c1a087be95eb0f1457a4b7f8d92094a10bc6c7042d2dde06683570609184e02c80e90136026403d861316ee04da04ec6cd013a02640f98bc696f707cc1b883189667023447d40038f46080c16a809f13ee14242cc804100062204455822f045a0ce444f8489056e079421c847116652dde2d2811896af098437a4b4d8a5e2d5a105c20b06912d2e1fd87da917714cc29888ba96870b5419c4b339316023c4a480f301de1bc2598cb5b115e044a58fc35b02012c5e2ff87cc8a470b9c2914b15839601f403d807f0f6a1ecc4ef8b15199100762c3801c962b0bbc62f4b11889611f2582c5330f2923d638387be8ffb1474305891687e3262c04783f08c27026c04c8059027e04f405580e889c70d2c656834e89af03d430985688163135c2718750813f280c588809f01362c1433985f9016216142d085a713de27ac4f385150ffa245c4688af708e62fa438489ff13f61b0447a47fd8e121ff24bcc6c10cf625e2588c7bf160b17945ee41cb8396280a4b6c31d0156219a226c44d08f91fa63c883650695072e4f381cb140e2fa458241cb97d227fc0e589f70a121a144fd871f0d82017403f8687095621f44b6879b0f621fa43e689371876328c3a841cb8d0a27ec5f489ff0e3e1b040e586790b4e27ac2c2887d013e026c2d0867313de17e4586c51519dd2c263608bda8fd31e3c3f441cb90fa072c3d44af5813a026c5e0496d8d0a280c43e87bf0cf2027c04d89fb183627fc34787a90e3e25b44f58b0916a227dc2d085ab0ce627bc4f389cf0bf22bd2584cc1b14062c1643e87bf0d1e1eac61987c30fb610744f14af58a2a2bce360897892db280c43e87bf00ba306c34787a90d0e1a2445d807f09561a54619878f00f625b42d3855f13ee02b45a885cd0c6e1f62395c7830f990a761f6872b056e07fc14e4ae98b8e33224d7c2c90ecd268e1ec856a8ef31e043bc8bd293370d34098834a9313005c0734737863a0c640c0873687930ba418c83c7878e0f24035498585d61a2418e83190d461a940c084cd0e6f0a2c0354521967a19544c085670ada1cdc3c3851f0a4233624c0cb3d0caa34ca4bec851127125e62c88cee92eb149c4b649718d121a9a4b6c59d0ab125a6267818500d525864b085f110ee013c4b2c3cd0f8125863e187bf079e013a4aec56b07ba1f0a4acc7730ee21bfc24886da92ab1edc65d491993b60044007801312312546164876c91b314a45db8bac816f02dc4d14507939e0044009800f11b10a6628385dd053125365228a5114921b0423988f712971c7c527494394e61e8c698493f80b60164200840907bd19ae21c8d24801300243354841801221021c3c009070d0e36004838c9237002458248f18012333230ac0090c29075600481d4882f002420b464b8012192a42fc00910bd12c600484b091bf002458848dd8012237a082c0090209231e0048cb291670024459488980122c22041c0090105020600480808077002401d40858012021201ec009007921fe0048c82807f002401f471380121c4a43cc009166121de0048b1e90cf00245d7486380122e72027c009009d20be0048ba28feb00245a1473380122e2a387c00916fd1bbe0048b4a8c87002449f45a380122cca2cfc009162d01ae004806a8ad70024387455380122c5228cc18502f20eba281c7b30c161f3225ec4bf09510e7e13e839e891f05dc0af448184d20a32220c5ed0f7d09ee13d8262877f0efc004844106620f5404188bb02461f0414284cf059a01ac0c181f30641110600483d5117611041c687c088830f5421483bf086910a61ea817f0f85108e0bf81c4877f0dd4489433187aa0e2a14cc6030cad0a562008b5e83a3067c08a41cf8c16) (q (ReplayFast.packedGroup 6 0x2fc62e9859a97d704341b3834e97d31cfc3ed4bdf881e104400940e58aba25040724bdd841a0d3a5ecc36b008e04e25eac6770c3e14425e9c3f507592f3e15187689213003c00989088ed71dac3b282850595247e009800f0022247a073c18301cd0b3e123824505020b3a5e5c7410fc12f1e14082cc8a3307bc18e429f899e0a7c218842d02fe0e04035827f075e0eac616819705ee17940b0429f899e0a1403581790a320eb414f82f5059a1c1c1324bc586fe10b421782c302fe01aa266c0dd06350f461e983d100d506066258975030213340354bc18b3a2db25dec3cd18e12eee3dc87b714e915861c68699030215825dcc5f31081099e13e8266976f1cb45fc8bd497671f0c3df87151081250e52f894314612e663ec87db0352189420180108aa315441ed83dd173115463c9831f175e15441c687c4975f1e4c071831e87870f0c1e0806a975b0f3c1e6806a97471f0c3df83cf07192e762488aee97331e3c035838d19152e5e1fa8348934733cc56540038006268a4b4c00312d10f2600183c892c3000c4b0498580062612004c003001121060018840871b000c1c6446f800611ba48dc003123523c600188f0971f000c6a44615800618520eac00303a9105e00184168c97000c32545b1800616c246fc00311bd04160018104918f000c46348b3800622ca444c003111100460018010801f000c00740138006004a389c0030e2521e6001887890ef000c43b48638006218a027c003009d20be001882e8feb000c3fa473380061cca5c3c003170d1c3e001870e8ddf000c37746438006190a2d1c0030b4501160018044965f000c597406b800601aa2b5c0030ad5154e0018552971b14742fd89168ab703840be817f11c21e4c2ad49138d0e1a244894b8b8006004c5dc47378fb623f41a84427800607cc21386a5099a1cda5b9c7a3167a2bc42b6878906712dbe1018a6296a719c433a84c70a212d46001862116be1f642068b2f0af616042998112878f000c1e34b498006004c5ec4b1f89e614bc2e78b4d0b8e2c6e0bc899e962b02ac0894b1188e213f42444af58b422e32574c58d122d27fe38489fe84c71be437982ab04c527fe4ff87c107960f545364a0783961a9a501c6f314061bda4ffc95d13fe1eec10f83d5150d280e34682a904c527fe00185e90bd6210448d495d800625743df44b1800612c2395caf7126e23e442387230f3a16343f186030e56245a4fdc603107d15b610186c50d7512a623985910f4212ec251cc410ad9050e277844b0951031600c84a304c902a657f87eb018a050c05449f7821e0d424f7c0170229267e0cf899e93d70f9c16e833c93cf144433749e38b4215ea4efc3e713b7223c49987d493a7290416e8a3e939f130425549c78b0e17ec32b499f8166057a491c0030fba248c3ec43878006003c1c3494b929629424c5c7b7130312e442e4979841a0d224a4c40f127d251e31989458e821f6249fc7430fb524ae1588744924f0a8c1234923834a2cba47ec2af011d0446088857c811f000c04748bb8f0e22ea43ec6c310f901e610a807890cf1f24433485f8f36217a3ffc2d50ffd175e1ab85d689d71e6c27548dd999e328245dc773196121f63d18b6e80f31f2403c4477806e11da433c2fb00f11b563cb86d490bf1ec4678484f806a267a41ec7b518f9202e38f897880ab1e5c02a46118f2e1842402c797171d1ffe1ab892a8fa71e444a246ad8f6a30fa26bc79d09ad184e3cb8c188baf1e945e745b98a4e217a2cdc797177515563dd85d68a9f1e5c5d9453f89f2249a275c67b17bd12ee360898e89071e5c29f44798f2e202a223c7b5138d10763da8c48873f0d9447e439b8b3635121a0c2ef0b71040e0c6810284f71a1c67241d989de2c420e8c1df073d072e0ec827a831702cc275409f8006314204ec0b303a1026e001883c811f004446e40038006279a03fc1f70d4d01f641d88c880f70f143e1405d802a07bc433405985ea1e52001c9e30006027c4fb805d1406023c02c846700f61bf438887090d3227fc4fd8509173e27bc360818a80f7248c501405980b2000c223808f140621f404f89f70dfa1c4438489ff13f61424360807a80b3023c501800300fa01fc5b980590e922b8a02cc09f13ee280c5b989ff0a12000c23189eb0b26114c02c86c10906122c23989ef115e2ea462289ce80b3023c503879b013e27dc5a889ff114e2d8402c408f9406000c0e5808f002e00642238795187221f40918af505f1023e5018ba913a630e44ed887d0006017423384e1139e023c04d87ff08f2027c4fb85990006017423381cb173e1a8c4f787110e1227fc4fd8509040619ec427409b800601742338a030396026c3d4854f0f29026e501800310fa11e2047c375179a251c3d585550d3a0c7202dc5270f29016604f89f713f62e2c30989ee8007280c04f89f70396023c350871113fe142438489fb0dfa1a9404d834113de01f403f89750e8a1b0402c89d300b6281c5a8807b042e22ec48781ef0005016e0e587d90f521f0c3d5857106262d2202cc9ef0682072c02d8059013a07ac45d807b0f2a1f0c5d4839b0fb501ee33d89ff0e3e027c4fb807d00f601fc5038b510f361ec43a8890d121623fc5b086db17de12342fc85ff15d10ae62d286ac844f1ea419485ac831727fc04f89f7140e2d443ce87211862) (ReplayFast.packedGroup 6 0x24d449c863d11da2a046ab8c13145e29741018cba8893345c51c8a67040631221d7c3c3075d10666de8075074216ec2fc84cb0ba20d1c22984c515ba18bc31886430bd6179c46f899300121f043ed83cd04fa1c7447e841915f2005c00c844901d235841d2cd07074a1dcc3ba88551b1e1e5c4a6485591a22bdc6a743a59a0e1afc5428bdf17ce1e841d280eb069e1e9c5ec8a810f42215447988f916ce23b45fd8b6a874b341c5ef8be7074a128c54943a5874a2fd2251c85508e6128a5f3ca9b158e2bf45544bdf959e33346228be6898b0e842f28d69089226cc2f38dbd0bf21afc64184c51aa6358c5ef8d250f9a24d431e87f51a9d35d66b880231ae92f7e5ef83a09b7b1b2403a4257879a095a684c5e7074335a400b8535088a11243e285cd1a121e541d0848e9b7710c46dccb250fb51d1e27c87469a9f353c5454d9f9b3e1f326a1c4730b12350a6aac515122d354e6aa8d529b6f2b4c54d8ab5158e2b3c6b1872b09b136d65328ab50ffe2872633c2f518cd36ce6b187cc9b632bc45a1465197de1c843284daf95ae28f453589fb85aa21f230eca9b159e27ec563415b82b618742e54dad8de636143a449b3811626ca6d5c37f0f5936a66c3899a93d71ab449a888114b227ac6d3c2031455354e6a98aae9b4b289460b8a3e9b471a443ca4d37953634cc5164d079a0e2a5469b8aa29b431ed432e87cc9b3f1cb45454d9989ea11f241ec83d1b3229e26ceca7b10ce29426cdc0b300750bf617e8aae9b2f18746cb85ca9b332fbc53d4d97832e19ca6cac60314e50d7e173835f0631364e55a8bfd14390d4643e8a08841f1e4c1a8808f041e00f2139c75904e61d425b5caa7156629345b58a1a82e705dc0b94d91922e296a107c793041e0d426c7caa3154e2ba45494d8d887a2b1a1d2c3a51385045e52e8117145d362e66789f49b130b745344d87815600ea6c2c6f305561be20acc1590101360e15f842c9b03310456c4c4d886210b41b9842293a71a3412d86f8834731344e940ad834602b26bfcacb144216545564d7d801e057a6b1c7230e5a2b3a20cc7bf09961a4434e8418868f0d1c6afcbdf0f7d347612e86f897bf190c29fc3cd0c950d1e3df8691068e33ec6b48019082a14fc0d48012898b16f437984f90e9110662f3826a882b14d400b84a71abd0d1e34887bf08a6358c6b4844308c62f7c26283470bca06a420c43478d9a1b2469281a90b7617e42e883e10c52185c0098347082a16142d28c4707fa34746bdca91151235e63f18a8c9a3b1afc3f88d4d0fa224d449c88ab11da34745498aa7155635de67e8a149a3b2a346ba80230f2e28945228a4d1a3a282a6baca77182629ba6a6ca7f155e353452a47f18f362a42262cbdf1ac606a43df84c50bca106631d808b0fea1062262cbdf19d234946b484631ac606a43df85f90ba20f843148617002613145e787f11ae72b6456a87e315951fc65568ad9153e2b5456587d10fe2304a5efcd690032005c6b187bf0b761a44317879517be002417c44158fea10526b1c7bf1ad2005c29a8d629ae329c45578867148d35be0c18185063d35a63df85e71ad135960448d649adb29cc07b8a0e87a30f443994d6b85621f626b4cb830f7d32c61738cb09acf0b7443e4bcf85622f3a6b2c08b0835358e2228d5f9abe173a1a3c57f0f2a0d1c5cd88af082935864208c3c9abf05e40d0815e9abb11cc42e4d1f9aba347c5244d5d989a219c53c8ca114ae28a443e8a7a9a3f29445208a3f149e291c68f8a248317160c2bd85a50315344e6898ad899e729f456c8cf3147535566aa8aae8ea71d4c52a4d5b897e11142334d598e4629ea6abcac9158e298c6998a349aab2a842c48aba9aa72b4c5508ad7157611cc28a867b0e3e23da6a8c905129d12a65548aa314ba2a4c50a84a91555353e5428a8109762a326a6c7970045352e04584129a931cb43ea4d4785ce0c726a2c36d0f591316262850e9a87145447b4d378b262aca69ac03b133534ce101843c9a630b9c44b4d2b8a6a14dc0424d259a4a1ed43d88a789a4b29fc3dc8ad299d31e6c56c40ad815a33a268fc2dd0a2a21f268cc5350a6e020a68bc79b0f4629aa254c0f7095134561a187ac9a271e7c5344d0b881610340084cfb85620aa437a4cf380f2294a678c411081e0042674c17502bd33765248a4d14aa2944522872b19b9339654f8ab90b1a2b2a670c68905e21e5266eca49149e12ec522413d827604f40bd80e899b319ec35b4cd18f422ae2666caab0a2a2ada663c67b15512dbe5b78a3499772edc5544cb38e1e1f12658c3d1195b0d7418c4ca194e614545384c8b8c5e172a641c7a10f362aea63ec37311c131c63968ad098db2b5c55b86031591317655b8ad7159e3114628c72d17cd312656b8bb7159d31162398a9c98832ae43018aca942f285c6208a150b1e2a9a620c5870b16286a50bcab31546165450b4c3f8f461e8452f4c3994d21e9455c4c35898a119a5c5c00f171527ae3cf89ea98670bdc1d94c3187c60f94572473383e60dc419044e589ca1cca612c78f0afe15f427a844c9847080439886b69213004448449818cf6260260dc2bf07fa10ca60cc3db0e2e1f0246cc52911b230942e64c1180d60f442664c0b8f220c72604c1eb0eb9088e0708222980b05146684c018c6a18cc0474bff8f7e1f0c5fcc3d90719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120420c8d070c960ed428c86cd0fea057c3ee87d90e3a1afc2e886430f7a0a1c38589710d4e24ac6db8bd90cf21e4427983231636266c1a9836f151a24a454287a11a0e342469a8a7700aa2aca69acd35150a015616b87970a2a01545098a1d0f7212e269aca73145229bc69a8a0e9a13341c5498a2f15461fc450a84731a1124a65128a49148a293449487a11a6b11cc2848d098082047a372c7d90f7e1b942e5415982b21e3c37c4bed8fba10441588741013d2f8600b85371b52173a240c4810bca2f8c69487bf0e120e345e8c17702fa113c2e584e70ce5120603a87f50d9a1b240af84810a5e37443d3864b1a52146420b85eb0c861ef4143870b12e21a9c3c8868717c221546bd8a431a2e29b40118a078f2e2a0a42ac10f133512063fa86c91af61b34641848110aa35345368d070046237c5038a490f2e2a8a503c7750f6a20fc3018a8891bf2a4c3cb8a448903341c3fa86c90d9a057c35f805d09022a446b18d25190635ec503867b1b8624d45e886ad1a11120638484808a33192c694884080bb1b340af836305ce375c29b85351a6a0b9c0f7805d0a32237c06e838c905b2f8c2f2882d0e1e2c9c2648d9717d935d61128544898717945f187bf1082130c2648d971ae9376660c86431765375e36683630bc6311a4a1cc3f17be2c1c4a14dd586aa0d6c5064dd395ae1e6c42a4dcd94820eec52a44b98972136220cc52f0831215642a8ad6855b0ab410949bb811226ea6e1c63d1b9a2f7a4d5c68913552f86040808501062f826dbc7dd0fb2352c4954d199ac61c7c56945e38d261a3c46f45598a52178c2d38558823f047c35a4c1d80ba266a503cc831b6e2ad43c3861c8e930bac02e44818d0a1a9c24081f503de098c25287491a32307404147498e92281a20cc7dd1b861f6420c894705620e9219dcb5901ee0d6419d88d499ab16ac66a41d783ae00f26e8c52f0afa15ec0ec8b1a9b9b18f46e64dcf90362bdc6e6c4d91501372e38487be9b9312c45474dc39b861f62694c7191a51371e23989809b8b0d545294b1b8b8e2c6c2e74dc3963e24ac3ee4dc185ae1e5c4c04dbf8cfa1fba6dec403080a2e2a0f6c71b03da1a9a6d9ca370cf628bc5188a37144a14546404da989e612aa18bc3170f8921be55a886f1439357653d8a6f14f235745394c3d80321a1c61e448f8bca1f644e98db30a6e2f8c3ee848f1b5224aa6d9c5e5082d36a627985ca97b314dc29a8d2b17b1367638f8ab69a9702246a54d9594c6297451f859b1419363e27b84f308a202124e9c089010e1d120acc5cf13a605626bec67b19012c7e27b8b1e9aef1e443498318940f1a145034c7b8cf631ea215c2c3085535d603384cf17d91cfe39f84030fbd35a60cd8412940f281c37a4c818f72320212dc25b13c92f866be801317c1358620787da883318ac0d281a10832173a083c10700750c161da83c5060a0b5c53f410580f604126abc51519d71ed46758cbd8f6a32f2694c5e90f7d34266ca8a88999b05ec0be831a99770bd41d84977835225da640c2d7103d2fb62e38bed0b950cee443833a8a9b004c2a64c698a521562624c7b118d130a653b82d714990a3604b80930cc1082e178820a84b7025c04889ed08e612220f4c1e904b60a32608c37d17f7070421a48898d1a0bd44444b49801e2d225fac8410f8915963da856497a700dc01a86ba894312840fa864319cd128614387090d0a07bc42084a104c527ce6af838d079e192a4cfc903126d237e17386a7063a1a1c3448da889d7037419044df8cfa1ad2058c0b109be243c31e84ea90db030442743c1840234a20afc69902bd0eae1ad812484ff0f0413f83aa8ed30bbc5e945bd8c5e2c8229fc73d0ed1120629a84a708a21bcc27b8dac88870dcc608441983b2160a1d2c013070e27ca1d0c58919dd0af640a886d05790d1e39688f685a3065c2c142a998520ec4154826484d30d5416a82030325065e34386890075057e20c83470fba0e842f28d090a7e35a420c8535088612042f584450b9e267c2c184cb0d92237c366801702be021c16880190422065c04486430d3a1a442e8834708a616f46d68269051a0ed442080e9190633746a68d631b46358427182d3074a0d4c1b78bf50f2e2a9c3018aa297eb008c6b88a730c22283a240c419068e1f741d0853f1ad2132c348869d0032111432180170bd614d420c85cf02be02240438a8f0dde1c3c3688dad058612025f3cc8115212f7e5188ab514be080c66c4bd981061d1256ec7a314d11fc65538509152519b633684308a7f342420c83a10996356c23385350b9e05e429f806a8b7728bc1018a5c8833106431584190c5e18c41a383a100ea1f6c47e871d15ba132c68486c90b7e16ec2fc86bf0d221a741358d07002e006400987430c8617ac46f80090f82095c4c98a8301d235843f88a8b17b203ac5428a8109471e842514bd9869e1e9c5ec8a851502284428a880a96d72acc526861114351fc65ef8ab6883301d420c83a10d9217942dec8df1af5131613e86f88833342420c862d0c5218ac30b80751b7a0e842df85bd0b7617e426585d1068e1afc23386910d9a004c6d680470c8617ac46f8257132634942628c4716ea1fc46a68db3127223b442a8d7515f21e5c5268a4519fa282a57ccaa71aee2a4a42acaab14a21e5c6ce44c5952234942248d1717a2) (ReplayFast.packedGroup 6 0x2a441ddcd7b1506290c3cb83ba841b0db41b589f302b218b43148d450b4a15d402286cd0419026e04d8b2c841b2f641068927069d2f6604782ce87770eec53649cf86da2e9a4bcc5cf139e1722203c2ef080e25e25e8c0cd04552f166098d36807b00ec01e834c978705f40e24bb7981e1f3a5c9c2250b352e365e2829e903b2e443b643c98a2a20721e3c37b05d20f1c1e4831b03ea0374035423f8d8208fa26fc2d919850dae4f9836a88eb1e8423a84de937f11cc4df4b779a522eb22efc5df0362196a5b5c40b081a027a444c7d10f9a0f8438e88888c371fd430d4afd8f6a0b7465449b783e6261412242a182be1a9a122c249048a0a84109436b8fea0daa4d9c379174d18c651586ef14b10dae1b5861b8a32290a30cc40f17d1105e15787da86d71fd40e58a8e83d70dac5ee41cb839607ac3fa85e50f7e19ec5bb41eb882e072c30d85f90c3229cc53f8a7114de16f44688af7091e29ec39181ea8c33105c0e5861b0c3217e43fa85e50f7e1f0c14582fb15c20f7c0be848f1506144433b8585150a18c43da8a908c631e5c16b8c830a2a2f5c2398a8083d71b0426c41cb882e072c0f5462f87021eaa0e5c7f50395187660385d6839729b431789b30cf61dec3b9867905f6123c6bd89b70046187455a86cd0e120c240e586f48c3b18bc17d87730ef6123c6bd80230f021e1c33d8d070d9a099c30e8ad28c5f1fd4318862f0cf619e404f8a8b0e121d0c67d87da83d71fd40f5493f880624fa402c40317d11de6007801316d507ae0f5864b8f422a120f5ca6d091e105c2fc8a8303d635ec31786310c962a146bd879705ae14545b98d0716ba027c5408a2b08e616f447b8bd711a21c7457b87db0ef2103c52c464b950a105c2fc848f150607ac6bd86310c5e1e5c16b85150c960ed440241eb891e2a0c57e879715222a3439181ea95fb105c2478a830bf22bf4542851515122a342c38b7315022d74239885911ee174438f87bf16ef1c2454548e3801e004c00888e295fb105c318862f150617e432583b5150a1e5c16b8515100b2a24508809f0ffe296457e894914562a2c684854e8fff1ffc5e1880496e70e0c5d34b6b80222472595c71f15512bf61b68cae891f1b242474afb802e006417c451f8a3e11d45eb4a078f2e2dda20bc7f5082d20b63cb80cf0bbe1522348c0151059178e34885e28f7b1ec43de429f853e31aa14cc7e305311bbe36186ee93ef1d3468c418188b606024e3c2f313ed22ce2d888b289cb1394595870e887f1e5c5fb40a9887e02a2290c7a10a41262e3cb8afa904f1edc41344b98f4212e24b8c67b131520fe3ce883e917700dc45d44818eee120219dc7a5067525a661f8bde83270d6c0c941d58b4e075242cc59315f90cae3cd832a90ab1ed45c9482d85e6215215ec09505790aa617482a88f7b1e6c5db429f8f7a0a7a10bc7e3042d1dae1018b728533161c14c407985f601e213ec79d04f91c963d18c168ddf1e8c69945618f7a1582376c67b184513663d084d88adb1e8c2b646e58ba6271a36bc8b31a01172e3cd8c488b7b16246aa45778c4e090a168c78f05a1060614581808a17145c5f844e786ca306a261c58d171912f63cf8c7e83db1a240f644b18bce31a2255c35d1a61031604580c4816f15dc05b4477888a12f222dc28b12d1113e696845a86131c2418444198e4a2b9220bc159151d09f63018c4882b3056402a82678d0a1c243508bd90d4507ae5448a850c06355a0bbc12d1335056602a817702b232dc3d48419082e14bc2d641778bca130c5f187bf051620b45708bd107bd05660ac8d171a4a09f402a84ab0f7e105c3e1878f0a261e4c29783b50f561ea42c287f51a5214641c68d7b02ee113c0458d2b04ce07ac1c18cdd1a9a281c68f41eb8392068c6bd83531a2e34941c28a6d03d62f9c54186a503c22a1422981f916d62a446b186ad0c0624d44998939106a220422f886b11da354419a801d0ace0e541c98ccf141a2994078818d049e11da255c055083317a42f586430c960e3414386150d521a1c5c1427d80aa09f447a85e5083109f63778dd904fa17945f187bf15c2013c0be81770ce6142c227427d80aa09f42978419082d123e325871110b21efc3438643050e0a0c6308c350ed909f602a8c3d00aa09f420c86ef0f7e105c3e1804f0e2a14d40bb87ab0b96113c1c18da90116139c3b544198bd217ac321804f0f820b16141841484fb1bbc6ec805504fa14bc3d58417070a17a42f58643058a013c20ac6d70ed909f602a85ad0f5105660ac88c112e2056402a8cb70f5212ac20c848f0b59056602a87d90fba0ac42de84b10826068437285e90bd6190c20a891b0ad609f40ac86ed0c2916f602a87a9095610643d5848f1b6e0e042d644ab8fb21f7415885bd0dde12ac208809e9a13320443844ab8dde376402a87d90fba0ac420981a109561e3c42ccd290e221852255c5bd10b212aa24bc251092d26160f7898492872adc51886c31285322e37e8750987b1ea465b85ac97db19ec5454be183de1d725eccd5b163736140e586f892e32fb43ec44ab8b92173c26084ab17c230f2494c3630f551c2e1ab8a108dcf0a1c035448185a61e2c373831a80eb133c263876c80ab16c403a84810d921c2c2f280548e1734a432587dd0fb2105c3df85350e120e346d4892b02ee322a02ac0750d92)) (q (ReplayFast.packedGroup 6 0xed4377821f0a8d18be009800f002221fc297803f070e160431c84e5013d186e35487ab06261f0201cc09f0c3600e4029891e8073238c364825313ae34a448c87a3011e004c008800f00721b3c5a48d2b0c5e141a30dc08f0026004400780390d9e186c1df89d68d9f1b3c5c2461b85f6242406f8011002620bc02e8cc915ce247c30586c90c361a141444ae7905e017417d80110026003c5734d2b84060d5416a80f717e2301c5a14d2996e2027a68fc59d1a3d2b9e01f86c916ca0a2431c82d081bf238c5738585002600440078039070e347c48f858d0b22153428380df0bda349e1c687be9a3f149c43f4ae78022004c007891d15ce2e2c04f83810a0e165c4714ae78b0a1eb45c540df81be06f409c438981f62b9c35e86bb0e4e0e22213c2e7084d1d6e380875a838f0dec1738b75114a066c0e34d1989960c7c6b785570bed344e3378675135705fc0e1493189261cbc36d44c588b6061434586a709961114262806a8bcb180c2fd8a6b034229822e0c527126226ac3ca85c110fe118c0ba85e4896b1ad435b847108da213c572814b0a4a12d457f4d118e1e1f02687cc69137d34263c3883e8ab3057c2ac4d019076049a650c935110212f262bc60b1a450bf617e81a110b3315c42c8aa297cf2f9c5364c5790b2315a19dca0f14de29cc5148ca1067501f603e8128999f298c2ff8a608d5b32bc58a42299522358c3568935110208a2356c6ad14d908a61148a58999b1ec43d98abe997f29dc5378cfd14f509e62ce852704f132de3668b9e84f309e459b4caf8112069c5e0c38f17810396293855d01ca02ac00b8ca9966e36642bf4c9f81ee1e942c7802a97ef16a42968bf69923043409e4c7f94d6345c1018b4298d3229c32a84c298c707d403544ff81e603bc27f84890e9f11b423886f089ff1d3c27f86b71b7e20624d1c9a3155930d61488a990b2e286a5c8c7c10f7e0f3443b4b4d8d06223a58fc1a70c6d23be26585f68c772ab44d188590a9111463c8879308a118de31b81a10c75236626785f690b3145c28a8ab08ab713b427c8674827f038c1bd85a90ab604fa3b2c81d01160a945c88764903b31dc40e47d38c7e2aec64a88588f97145c562465f8f821efc315c5ef108117963c987ca8bc3068453a403b8af615fc3198635016a00ec1c387430fa505d6342856b0d4e07d40f78263098201aa0b7c1a102de2b6456a87e315961394547416f8342344c547816f09622ab40d08ad915aa344c2fc8ad117de24e44768937187613943908a9f15962b542848c13193e1d420b7cad50bf22b442728acb02ea05bc258cc3515a905be2c2816e82eb179c2588d2711b21efc0ba838c82df14ec0d08ad917de24e4476893718761c8450089830b5e343c32b87510cbe05bc37f87010bc104162f281048b6307d435145478026003c00888ee86d735ac5af41a18b6201746e485b106d614bc31587d90fba0ac40d083a5163e01741fd8a8e8897114c2a341a18a5e06940d0844b16993146101822e989f19e4447477995561f7459084110ef10dae2d8836a989307cc1bb8318801b00dc019800d136130f620487dc8c0b116457741b58c0a06d261ac6c1153d308e58386ee85431c241508308983729b46408a42931f16c402e4979961a2a7a3f0c7f1155513be5518aab131e2a4a225c5cf09de112c4bc46e193a61f8236fc6df0dc1305e0d78c908fc306843f0451f8cfa147a607c78b07291b7e3c086de92472cdc4918bc0934f005c00c82f9134d2fde06b855c97c716a419f48d38022004c3a289190fb62ea41fd8be305ba234a5f8c46708e61e1c5ac49bf8b1e1b0c4df4bd986fe100c5ec82bf0fba10cc0be8c8c97c72d2400985070e8a246400d88ef0dde1f6c3d1820306b223ec1f08cbe966710041b484e288cf11cc3d0820306b203dc599856c85131d7414481f700d2119a15aca7314e2328452b82b5141d267e5f18a828c2f29ec6498a66838f33340e344578f621b6c4cf8c4e8397115c566415b86f62ce20acc4e90ce9017602e81cb0c2e056430b815a97d319ec36e4be3950a29645088bdf8a2a0ad25eec2030e462eda5a0c507123e238c4eb8919169203dc2c580cd06ae010416a82030455027604e83b28c371de44848013001e004448f88e3169223bc28a84730d8a31420e5cb410396186a5ecc37f1b052d0602e85e516812dde342825d0ad61be25a0cb770f852cb65698daf14a9281e16a8a0693e711cc101833a924f358c3e7415b8bca2f8c6af807b079e2eb42648b270ce619bc0ad85ab038501761b5805d0c5627cc0ac49058d0e311a3d7c97b137a27e4577405d8fea0172247c3570c250a7e14f807a80bb123c02e40598d120162316c4c70c531db43b282a50595177e343868912390eee066812885230a44549859514250a462c985991429017654889f300ba14641dd4229897a29b204dc3830451017602e89f302b217e404d86cd041a2a24548829115150aee3668379136d0a4668b8d7b107a24dc61d8d63008a0854546829115020d4c360823f18c61ef2148ca8d1a2e35ec5488a83107a24e44768937187624d441a8d631422165448285df1b162a2c54086c10a12344411f87bd04e60a4415d420d8d9a099a04dc64f06d50176106836b13e60564316862900ba15d4493809b1681017610689f3124e0d8c02e87ae924f) (ReplayFast.packedGroup 6 0x16ec54980410b422a9c36285850e9a26b43bb876f11f223ec1c88121110e2c44117822d0dd20ce4149827103220af2233c62f0fb9107e54988d7145e017455287770ee62a8c239841f14ba119c2b68a1511f216ac4b6441f8ee6275c554805d154a161455188d7145e2a4c362877508e60d1c557841f167e16b220fc74d083e186400886270ef1200654989d705b22aac02e8aa515521dbc4658aa30b422a9c3f085ff10012d0663183189657301c64f4b0585d20bb4131844501011c16342870519e905ee0bd82cd885e10d415182cc93af275c262c6850e12087c3df818500d60a1c262826a95cf1a1437c8b1b124a2eb43718ce693af275c573870d8e1a1efc576cb27099600ba573c6cd070d275e38682a900ce00240ba87be9357189c008496d908e130c55349458bfe16d44be808291971dcc3b784d91196140a39dc3e106a61cea17bc2f70101247e48f84e51599247e550891f078a29fc1ea8a5505ae1e5c3fa8cb5158a17ec2c385d30ac6145c5d48c83098623345b3888b007215142da8ad308a61234017491f8fea2b142fd85630a76087c5698aa1175228f433d84c308e61b144688d5315ee2dc42b68a6a89e71bd427986f8923b14cc2988080923306a4008413b8b520dec070813a8fa71f4c488c5d3158914d629a8aa68c57257431582da9213158c6418d530ad2358c5a748e385ee2c12446c2a914851ff639185028dc72ea43718ba706da2962371cb7311ae2ea402e82a90ba21b8c4718abd0746293428b879705aa1e8c3fe88bf0d9a207c1c3888c91c728445218323117a166c464887b066a0ed410f88b491bb166c5b388e71a41235e5d48a8291a7244432b48bd8a2e2a1a030ca19141a018450e48b58f2e2a1c52c8a8b0f46226633d82d50f6e2e4a43fcac114ce2b3c030c2d50f4601823fec7970a9203345b98a1a8dc7161419f8c34891f0b545c943c3948a16f4524427f87862e32108c3ad04fe05e403541a585aa123a08ac363130a07cc09682e7133606ac08a8573188d04b617383631336021c0d282110a4502ae4c282e71a8e266c09680ab1b0e25b40cb84630d491a762d287a70b3a1d24173809913361a742b98dd68dbf098465d45d5880a100c00845b38bfe2a9a29bca990bfe2a8229ac7e10cad0fe61fc8010873314dc29a8080810b29842e98a628107325c3e64081810202140418010839f1e740e7893911da182c31f8d8b0a3a24cc445855511fe21ac39082dd07ce03f407d83990ffa17542d986e30dbe1a04341870118091ff62da865b11ba12540d987011092305436e466f935619ba3e8c7b50f761ce654881a1150d18be31a8633002104263d081088a9b00cc01a8b4313390a6e3e6829b0fa1151e1be8bbe8a73147425c4507802218944a244ff87f60a7a1e5c10504a50e8628b860b07410dae1df8b5f0c420dac2728d4b1ad22d4a1dfcb91071a17c41e787c2868f182c1a343878d0a1c243df86a10996185219aca0714b10be6208801085b71f0c2f8891a85b32cac55542d19a961f6c27c87dc85530ba41e587c10f86087c1c6871b02f235bc0f782a8820b0dd443283d502460414272809e820b0f54432837501bf0e3434d84ea813f023c21787dd02fe3232047c4050806108c21a8285059900f63c482d905b61fbc42788190e721ada01cc7b71a7500be38486851a35006e2b587c48027174c28b86d480232e2c007c0df002600440078039003600bc48f803d011e24243f187230a9a027c5c785470cf6238c36084d911f2211c3fe88bd020a0172047c09f011e0684017803909ca18dc36b87450fb1023e471802f123e11cc35f81a119921474008800f002600e400d80df011e151c3a2871f0cf61f642fc88f6811f023c1c3809f0d9e0b440d0802f0022003c0098b8f11e218dc29c8cdb05f21212168c09f0022003c00983be807f1b343848b9104cd00f604f803d0a9a00fc5e687a913ae00bc48f87a10d9a2d6c58588e316922464695850685131474144403f85a200fc3d3802f123e0044009800f007a15342d3891d0a2a238c2d585070072006c1c3808f074a24642398b5911a22bdc25d8b8f0a8d00fe0088013001e00f42a685a7123a16ac1c3808f05a21b3c01f42d1921200bc48f80110026003c01e854d0b4e247428a88e30072006c06f805d19920a263d9860b107d00fe017891f12321e941298ba9168100f6471802f123e004400780130072006c06f86c1007a242430187230e5613643c08d08807b004400780130072006c3608509005e18fc31b891f01be068466485fb0986234422f8c3b11d2195c2e887d90f7e1c74645402f807e00440078013005e1b3446b402f8c5e16842a680110026003c68f891d00ba33242e98517007a24643d1803f0d7e169428388e30072006c06f88b5113200bc02083590406027c1df89d705aa033428586d5045622fc46281e5167a2bc4576885b066a08bc1e084fe807f1eac04f862f0f4e00f42d085a5001e00440098d1f007200fc1bf83750512017434282d111a618e2367c369074b10041a7403d870e023c31785a10022004c0078d1f0d9e00f41a78793074a027c200805d0c711b3e1b4809e8c5f027c009800f002221fc2978cc91a3e247401f83870b0218bc310854d0072006c4578bcd0f5a2d6c28389d706fe24642858b49117e232459e887b140e))) (q (q (ReplayFast.packedGroup 6 0x284452c8a6d14562a1c31882b50a120f8c47988f907c223fc1c8802912b2227c2a1822685ff014c61a805d0d9a027c17f83e117ce2a243ee85f915022a2c54386310a12174c68688f885ff296415ac09f0eee1dbc5458a2b09de18c2073c005174a001448e805d0d9a1afc154809f00a630d407386850d0e1a3c34985e31aee302c6c38865108202fc25787bf0ba205dc54882d1089a160c2fc863500220a3c5458a89044f1c7c3bb87750ee61dbc5408a1114b2258c4d289e114da28ac54386310a1201041ac820311e6047c115888b11fe11c4079855505b22bba0bbc09f0e9a1f246bd8be702ed039e002891d0f2a0bb4073808082ef027c3a680530ee61dbc3b88d63124e24d449c863d11da2a245408c1302ee1c9466740e785da0ad4113831101ce1f0a113c321044e0f7469342b58d360c3c3e042278642210422d84610d4d05de04f80530ede1dc45198a2d0bfe0472002c005044e1f2408b809f0e9a05dc6bd876f0ee2017464a80ef1b3e073e49a863d1a9d05de173836307aa12ac5ad8ba9063207bc0bb85ac800b00141bd81cf01bf0f5412980df0f81073e11387c9022e027c3a68d7b150a2a2454080530c061dc43e482a917ce0cbc49c88ed013e304c2e98519150d00161138413013e0aa408b80051512180c3b887c90e9a35ec5f3832f126a117c4cf40058826045c50b82270f920aa404f874d0eea1dbc3b887f501de325400281cb1436298c53b83e7169e2ff2002c7c9192a285c04f874d00a61e5c3ba876f0fc620f449a89331272117c435888b11fe23b4006801d056a0a646c58005131a174c2aa86e50a02358c0e78a6505b20bfa0e7c7e30eea1dc45fe8d931762073a209c2270f92045c154809f00a61e5c3ba876f0ee226c44f6896f156629cc3f18a850fea03bc6a08c95156a174c5f78721073b24cc435888b11fe15542da82d912b2124c17f4227822e027c3a6839d1576089c4d9810515090e7608b82a9013e1d34029839d01de104c1a189b307960b4430ac92b0fb216c60d486368827247c548439d939e027c3a68053073a0f2c48f439d822e341c173836300ba0aa404f874d01de24a435f85e305960d0c623814707c22e041da83dd13360e3407587bf0ba20e743bb87750ede259c4f289a914de2a6454b8a9b0bf600ac22f8826873b1dd43b98a8b150e2a2438f847316890b2e64a8d52813f014c3cb82cb14a2027c08b8ac8813f014c165879714a22b541ce805d158217ec04f8c21156d027e04f85f9055217fc2fd8ad7156e1f6407789b307831f7415883c106c60b443a243c185621d243d5891d13a6186c209409f8c7e0dd41ea87f5158217fc56b8123174e027c432439d8596014c3cb8a5115aa0aa453d87750ede0f0450f85950c2a1afc3668a390b6218b408280ef15ae317456787ad0d3a299c10183e706b20e7458386168c5b0b2c546461b8bc6311a30ac05305961e5c5288ad50bbf1eac2d8c37515190f0602987970596294456a837b0c7e0aa453d89fd12fe1dd43b9876f0ee214640778c2115822b3c6838ab7153a174c5d3832914721afc62285bd161a2334468872f11162bdc07c85b50d7605240a58495109d0b2e1e082ca87bf1efc67187c08597014c3cb8a530d921c443df87c105961c3c1eb84cb098e318435089510d1207da165c7110f821efc36482cb12c20f345d686e30c590b2e38887bf030a1b2457083df0c2a0a1c3438b8318c10a063b28281059513be58386e887831c441e086c90012186a22ec91d10e5107e17582ed01010f061988a8e85ff2bfc6438811112a1ddc3b883bd072a05240ba42d98ee61dc4380824d0db905d63bb87711012204466f8815112a093c1de8392828f1f043e1838d0d3635ba08bc0ed07b60f741c6812681bb037408b412790ee1efa08bc3610635040e68c87c481b30bb406c831e81df0aa4384895d043e00240c2817481db1f043e1871b10ed030638d85b080af18944d54053955a017455288d700a62aac4eb82d91506139455387f101de2a4c51786c3155225ac4f489ad0ede1eac3d6858500ae217421e86ed1a5e13bc234847108da07e42dd88af0d221a7450a85df148e01041ad80c1113a03b408180eb0d9e0d34557879305e21f8c0408801194e1bf4688410386b6049c09281af10d903b6419883711fe216c4ac845c81831ddc3ba88150fce06bc07680c1028e049c407883080af2ab402988d700ba2a9455589d705b22a0c2728aa70fe203bc3d68585152628bc3618aa912d627a44d687730ede23cc47c88fb10d623fc41c8391108e0484443895909862a8c4578a150082227c08f8b1108ba10e444e88a3114220a43cc835b022e0f0402b8125024e030417f81af109e08b202bc32312d627a43bb877101d6040c40b8a71072a0ee41db805687830f045f98230822f28bc4f489ad0eee1dbc52e81170dd203cc1e0881481df2a4c51786c313ae2aa44b589ad0eee1dcc3b7835307020dd41b48a150522291c52e85bb0082047c377846d11e623e447d88ff072204844438959045a0ce422e81e501de33021a1c7dd0fb6274c15ec4f90c6d0a4e66a83631252197c34d809884e32d7c2d0862108221eb43ec834303232cbc2c04053864e014c5b88a8280a7107c46b8a2f15261b144eb8aa914ba06441ce8053155d064646b8a2f083e169450a8a5d06b2) (ReplayFast.packedGroup 6 0x190c0bf818315860f440b68ad9031236f46dd4189810232146c787d882db027c390816c82ef014c3cb800514a602ac0b7838d1ade05aa0b7c00500a61e5c529886502e9036600280530f2e294c0ba80ab022a2b2c06c809e82d70014029879714a6048c0ba40d986122b441ea8a9f0a12164c0b786fd0e320e3406c89130d4a114c658816b02ee28ea0b5c3d5017a01140b5417794d21b1c38f86ef11f218f41c8890f113e1d5451082b306e631e20b7c6a30d521a1c5c187c482d70f541b8835f136d058e1c687910d4e23bc3e2412987ba01943848ce7061a35bc1758b04817b0ddc27540ab800a014c08a8acb02d6068456180bd157217ec56f80ab0f2e294c0f98a3b013e1dcc3618978817b00140b581a10252014c3cb8a5303de07cc04f874d123a05bc1738c47090a244c34b8691021e0c4c18a87c5017a05e40b186350dc105be02980050f2e294c0f98a3b013e1b0c055811502d606844d18ac3025229f456589c5130628043ba87730ee229a439288f3111623fc54783d501de1f0456886fd071a0b644ac89310dba059457f824f1762180457240ab800a027c055871f15a105ae002809f15b21c8c04f800500a604545658ad90fc604a43cb8a530eea1dbc3b8816b15a21c2434284a116362b0c4d1848d128905ae369809f000a014c08a8acb15b21f8c0948a7d0f2e294c0fa874d0ee61dbc0ba83d502d605b43c982e7158629a40b7864307ce171c3e2848d0dfa115a0bac005151d05ae0028053022a04a43cb8a5303ea0f540b68ac30c861f1434b816b18be31020b5c005022a014c3cb8a5303ea0f54094816d1586190c3e28719088635fc510838d02ca1bf404f8acb0fc629f44e2898314021ddc3ba87730ede1dc45f78935126624e422f886b11fe23b416c86db0dba123412781770bba05ac3fb8893077a06246438175072a135c0a08ab90a5e17320c4c005022a35fc34b87750ede136c2b38c5f157105de32d8c170cad05b604f800500a6045456587e314fa27144c18a010f2e1dd43b787710b5e174c2ff839d010504a600280530f2e0aa45294115800a014c3cb811714a502ae02980050f2e03bc52940a98f8623643e04055928e25246218010800b027c3a680530f2e001405580550342292c0548a0b031205b45268115175213fc51280e71482237c0948a3f11822d6c1b484010c6a18cc2ba834f11fa1f6a094c041013e1b1c284835900a61e5c527895713aa26643a687770ee61dbc4a586ef023e23cc47c88fb08e223fc41c8391110e256416c889f0dd2150c618812903622bfa0b6c5a104e20daa054c0050156014c3cb816c80ab02ac00280530f2e02a402a8a0b02db22bc52140a980a61e5c0028a55127602a4526809f0fc61d3402987970ede1dc402e86ab162e292a054c8fb0156001404f874d00a61e5c3b9876f16ca168435f86cd0f5a1aac3578da480ab014c3cb800514aa02ac04f87770ede221c02a87e3148629345d483bf0b42289452087ad16b60d4c67c8a3e80ab06240298797000a29540b68055149a17fc0bb40558bf202ac0298797000a255c4ea8999013e1d341df8b650b42290435f86cd00aa1aac46f8a2501ce292c527860f0c1a02a45758a4316b628fa054c09f00a61ddc3b78935126618f447f8d2f10ba1bb416c895908d211b4572858101d602a20c4c00500a6165c46f416d80a61e5c002816d02ef0174525416d9076014c3cb800514aa02ac4ab89d51332027c3a687730ede1dc40b685410ba6176c52683bf16ca168452086bf0d9a1eb435588df144a039c1a987cd0082293c49a8933025204943de863d111623fc0c4820105b212d20b6c85300a61e5c0028a55013e1d343ba876f0ee204545d480e7149e1d4c5f789331272222c47f88ed0b6a16dc249816d14820efc0cb8a4c82db027c4ac80530f2e255c4ea899905b205240a28174822b014c3cb8005148502ae002811501ce014c3cb800502da29340bb80aa832f33f446f41779492327430181a114a905b600284e500a61e5c52140ab80a61e5c0028775149202ac505858b013e1d343b9894c822b001402987971752290a055c00500a61e5c0558b73144902ae0298797000a292404f87750ee202ac51f8cd5149a341c46f811514aa1f8c301883e822b014c3cb8005015628fc66a8d07149a085404f874d0eea1dcc0d08c9d129a039e38684c48157014c3cb8005013e237c36380ab14aa1e5c0d08a4b14921ddc3b984730ada23e442383c3098617e452687d90fba2ce438e873a8157027c00280530f2e292446f86c70e9a1dcc02e86ab0742292a002c0050156308407340ab800a027c3a682b9008a094c0bb8363015607cc1af83db02d902ae0bb81ab05ce0d8c0028227057202ac348899b032e04520b6c1f302d905de00282b904a61eac1bc8353000a039c5b282a9013e1d343ba87730ede146407787a90b0a2d745448177056a17e45458a810e3e284452c8963134a27845368a2b150e18c42848041040623cc47d811f111623fc44384710aaa0b644ac8c9315fe30c2187c97d0b6d05de04f874d00a62d745448a9102ee0bfe2e98a86856b03bc15483c10fb1089e00c868917c1039e073868905d600260f7814707ba0e3400486a681cf017436686bf0552027c3a6805301ce0d4c1ba836301de045c61a82ff1af62a2c38f8a891502)) (q (ReplayFast.packedGroup 6 0x23cc45f87251b4a28242858a32832314cc48e857716be16843108b99166206420f0c17d0a4e00142978513157a293453183a305aa0784317893f100a2f645638ac910fa28d20f0c17d14c60b542978abd0746149c00285130fb21f742ea873d128e2b24563887d175228d20becb5b0ae22302004c78f0f2624742938009000a14bc28986bf03b2026c03a82290e360e3438c817d03c211a410987ad06d20f6468b87c30ba208d45648abd158e293453182d512e1084e114871b071a1c640be8a8900ea026c0ec86bf0f1e1e4c48e8527001208a437e871b071a1c640be82130ba235ec297800504961e6c0118ba31ae2174c53a424b92222aba123c63d0c622a2a0f0c2290e360e3438c817d0dfa1e3c3c9891d0a4e0024002852f0a261afc0ec809b00ea1eb40f085d104260da411a8ac9157a2b1c5268a3514c60e8c4fd42359a2e00141898ccd046a1f8c50f8aab159e29441678a66846b345c18982471ac6333411a87cd126a24e4461863d11da36545e28af8848f33340028ccf0bfe06ac50c8abf059e292a11acccd158217fc22442138a4e14bc6bd8a891502084c54687930f1e27dc2848751122a23b41388cfc83c31eb4114871b071a1c640be869b0dfa1e3c3c9891d0a4e0024002852f0a261afc0ec809b00ea2e8c3e181630e1e35ec0138dd31b9a08d42fc8581068a07841258247159a29dc3cd8866848f27dc54085090ea2243447f8be9151508d60028d7b1b9a374c4fb8235150214243a8890f11860ad454582d710be2a4211acac7159a30a442f417d80ea21dc3e1817d17aa19c2114c78f0f26247429380090a6208a43df87c10bde21dc143826a8453149c002852f0a62144c3c786bf03b2026c03a87bf0f5a17445c183530d4e078c114836918d6068c0b1823504aa0c44123886104cf0d4450e4255800a2aac5178aa910fa2972123c6d506222894527887d147d08d650d8aa71532293451a8b6f032508a603a8d7b1512089603a8a8104262a345418a43150e2a442ff88dc8427285450e8a1f1432288c2e987b70541076604d81d7916603be07780e683171c2434281d9005e0954379409b996e1b345b2809b03161a1c022821303ae1c2418486a108c211145734213996e2ea45418cb71752017445e86cd013632dc5d4805d03161a1c02281d70426091c5218a110a162a1a109c6cd16ca2ea45448cb7175201745438b7d03161a1c366809b008a075c65b805d175200145218213139e0182109cba903161a1c366809b008a075c2e98a43196e01744e788b483af1b3415d8379084d062e0c582250d9a32dc342830903ae238c133418b85d6273c11286cd196e0b6415687c9048e2ea403a8d7904522ed436689cf044a32dc02e8b65123a084c040808b010e0a9c23e8639031630cc1404229939e089465b807500ba2ea43668b6506a608d43ae878f0d12084c15680810116021c153847d0c72160c0c580eb186608a2175c9cf05d6091c1128cb700ba1b3404d83130f5608d43ae868904260ab420b4313800a345c5358aaf158a288c0af8ad314aa174c44c42cf8cf6123a123c6cd16ca2ea4544422597521b345b28247044a2a22123c09b00ea0db40228247059e0a8c67f89c7010108965d4822514b10ba636682d98d123022112c6cd01362ea4175831505b20ba40d18cb700ba001413381630626078c3ae86791422290c543850b0a2e1e8c11243158e16290a189c1a31422290c0098a8686232b0450f801314a10a0603a87c91af20a02175c6cd0136011415d42e9996e235a16cccb70d9a2d943718ba2858317fc2e542b9943a2afc2858a4e856b29d45388a0f0a162902140c07514b20ad45488a6d12661d8c575422f98021d1a106c59d05021f743ec82b51152215c41985a1151216945088a81150600142c28075151a08bc4958b6b041a039a117c6c103422a1c521850b119221ec45f80cd0ba6145c28489e1134a258c2688947151622d433d89cf187a306c5158a6d0082227c1ad8b031792122422c80c9035e20243598815056e08ba15ac075151a168454485a514222a042c28a83000a27844d2896316ce222c47f805d150e145c28585d31486152415480cb14da1f4415a828101de17e431a8633151616d42db8bb100221c7c0a48be9051e1c0411342b59512174c5468a911af60a862ff879b02390a0603a85a513660ad2138ca89152217fc62f8a86844f124c5ce41d580ea07541cb4211941e166453b41d38bde1c3a0d5c5b31549065e54b8517152506265198517145d061650a8517143105de55d851d158905d602b87dc82df1f6c0d487d882db1014218416b94fe0b5c52a4163977629e43dd8abe82bf1f2c557414787ce352203ac6c90e2201d43d587bf0f820614141842500d6132c2638c61047618a203ac7110d921db43d487bf0cd201d420a4115903a0a04351410396a6019c0bf89e681b30b0420184328157133c22d8210813f0af43ed40538cfe223c0e986ba800b036400280530f2e294c0ba83d50156027c38c81030d4e1e440a34103800a027c38c806701b2014c3cb8a5302ea0f54055811502be058c081409f800a014c3cb8a5302ea0f54055811502ee1e4404f8ce7054204a42fb409f80a600143cb8a5302ee0ba417682eb0f261e44568816b01b200140b786990e360e34029879714a605d41ea809f0e9a) (q (ReplayFast.packedGroup 6 0x28445158a5913e62a02108cd4b1795042621a8109085d07761088a6e838f12140ccc2f505ed063e267842f085a05fc142806a8233158c31f85fb023231b209dc791069a07744cd410985462f1a03bc5f50719014e08d813b033216142d285ab156e2b245468381174e088c51c8b5d15562a74002805d1582174c2398109119a2d9c497845908aa117c47488d115ee222c3d085fb0792145c4fe89c112fe03e42da805302d2028c3f387ef109222dc03b81c70932063c0c681490da6128c53d89090e3a2d2a03bc07709fa06cc32c4223829e27fc07341c79116145c07c85b500a6028c3f7884f116e206435e8731093106663d6838100c104f6086836f008e1a440e3813c82771384546411983422b02070c0e106f616a4023813f181a04ec0cc822318420464176846511c21b9c18e422382760dec2d48c0d03322fdc1118118851b043413c428187e210243ee87db0c4e189447e427184d60f342a988790f7d09ae3e185f5123509a63cd8ad6846b03841d3422594c6179452f420f886a10b40cd8422829f263c0a741c9956a2874595886e829f053c0b181871516058c0a781870f6e2a1a0c3c07b18d60fec267827e82cf2e8c43c871b12c902ce1778409187a1f6c27c89d30e8a1cdc155834107660f3c0598160829f333456987b71589032e512887d149d030e52182d5018500f600388af007a018603a8a8c807b001c030864f008e00f452c4061800e169419f83230a4e0014297851300c2039c1df81630346030e515887d15150186191874d000a2af452683a301ce064201ec5a50a4e14cc1b78c90800f2474298852700ea00240038ac9041e0184566879b149a159411280050f26144c17481d9158e064433d836916b615cc40b834d14ee07e465e88f30879001e293891d0a620ba448e85310a4e01d4030800715ae144c2978009044a030c01e820f155e2b14511850b119221ec41d88bf019a092c50289c9130e2a841488005147a0d6c0208b0303b20c14092864d15a627dc11a87c101d619ec1b488170dfa255453f403d80c2149c0038aaf0a262474298852f00ea030c5628a230a162d9c4738aa115ae142412582910cae19842fe8601007a06c4557850b118a216c61d8aa115ae142450289c9130e083c11f8273014a0ba451e40a5856e181444f403d80c2001c03a8ad703b227da003c52f0a4e01d41128009000e2aac3918aa50f662aac3f181ab0522029429a88e516c2307a003c513123a14c4297852700c201d40618291044a001c50c803d014b17445ff403d8a5e2a5c56085270a622474289878f007a0ba4519403d8fc614242cd8b6711ce195c3038609118a216c61d88bf167a27c44da89730d8e0d6c0208489113e10e4229879b0e4600f43a88c590da9001e289891d0a6214bc293806100ea030c148800903921ecc2e985ff0196001c3f181d9153a25fc4e089fd143e28e456780cd0a160d6c02088bf119221a441d887b0b6a16dc5818125092a12440b380a50fe6053c4c588431971001e2ff85d30f660a4400281c904d6061c4c889cd129e287c5048c130a1223a447388eb1186222c61d882d0a8a120c2da845508b2001c3f388b904d220220c3c5ff0ba61ecc066850b117e23245b38b6110d220ec47385b50b6e0a3432b865b1826134c0c389c114720d6c02081250f36008c14d8c99197109ae3d985d30bfe0014509850b117e2d9c5b088e70f362a740118bef197e222454d40cb8a4e14c4174891c81870a4400281c913aa26644ab8a511416292c5238a4514aa14243d985d30bfe1f8c67e88e911ce23ac461888b187615142a485b508aa116406580c3000e1f9c45c880904d20ba451242698d8e1d6c1398729093108961348075001201846bd85270a5e144c0ec822505fe2a0a134c009151106e604481b90c462d4a11ec1030ab613b4337420d8206070e0cd8b5282fb2844521835b1455040e5a981030385044e0028aaf0f3635c2004c5a10f520024030c91d00c205f40898cf10c661f6427b820d1a2a1602089c061123a14cc0be823d1a1618cc3ec840d022613dc1068580847b01840be8d4b00ea01840be81d9004e24ac2b887d8841f1afc16c8b5c82fb05f431987dc83c309ac563417d8fba05f4030891d0f261e3c2b8863500221f6c3d487ad191208f41c2419194c628d456389fb159105f629985310fba18d431980b7041d023e3a08743002101860c8817d0a4e14bc48e87930a261e3c0f0808f0bf215c431a86330f521eb400886bf06a60dfc49f8403100a1f6c38e82ab1912078c1148061155228745278a6505aa004a114ca19154a2a5c5258a6104d228ca030c0050f6e01845288a25147e21f427f81a280c31edc0308a5d05aa0952030c7b7000a174c0308d950cf6084e16a821280c322fc4648b7d10d221ec03080f90c2605041d981a2811f149c0c881e1052205f4002852f0a661e3c3ec87dd19b62e1c202840303460044089873d0b0208a45338a5d14c2283451f8a5b0a121b04066850b118a232442d887b0136289c1ad889f0a9e0c1c22983b503c61a9404786a6845305f43ee8405080600444a387d90e7a336c1f0871d0a4e06440f0852f0a2608a2047c7c30f4e023a114c16303462ea4114426b85722aa2114c7a3000a2d7412a82130cf628dc50e8abf149e0d6c28588cf0dd1084e3d1888f103e) (ReplayFast.packedGroup 6 0x1b3435f832703422a345408a87150a353c5458a1114561c7c239851d0f4223e4020859111ee211c08f85f916b213ec52c8d13010e274c2088160824f1c9c20c408980ae004404481c2822f0f5c09340b78fbe352c106409d88120a0461e87db16be0dbc31380570c4a0aac04e40b580ae083201fc5a105d200fc4e780b5007e103c02b87d90e3a01d40ba814f08020efc02f87c90b42169c17e800505262d745408bed09720b5c521403f8f9216842d382fd0b56161405b88cd056e17e41df80b50b4e01d43ec84e505a200fc49540b78b4230fc1df87c90b4e0bf400280b7022e00fc53241178342298401c8117034502de1df805f016a0f843e485a10b4e0bf400285ab016e00fe01f80ee816f0b7461f814f111e19ec05b8a1d11aa03dc443833704460d645d48a368447175c11189b3148502d605a87dd0cc62e8a04ec2ef013a1cda145c14f14962a5c16b828b0e9a273c5ae428b9b8e2afa0fbcdd514160d6451f40b7953628744e58a64816b0c543d0833b0e9a0a6c0a787c90b42169c17e80050b5616143ed87dd0bf2015c31286630cce0a9415787c3076a02d415b84a9119a045c0d18349111e19ec6da40b58f861efc14583b508fe1f742fc874d0fb6274c38e87a100be053c3e482fd000a16140d08523186e2b8415c89cf095a2d740fb817d016a1e9c1a4834f05ae1cdc07580b70ad21e5462788cc869f00143c882d30d4a114c1a78a1d1432284c1c4c67b0a710d3e3088aa910162a4a1a4ca4f0cf6253205ac7ab06920d3c34c845101690cee02f807505362b3c33d83150f4216ac50f81a11582169c3e485a105fa00142c2833b00720b5c08b8a5086772a7423988cd11e6245c5ac85f914ce1f7c4e7871d16ba1362199ca19019a2a9218ac5a105d3139454242df8b422d6a088c62302210aee2ce836f06c6039215ac7a305aa0ccc50342a78ece31dc3a5426d85be2d32122c4c70a1d067e1fe83ff0021058602b87de802b05840cf801482c3366c0cf81608457017c53e42138382151a0dcc5d508cd064e27885b080bf017c536413d8b4a04f202fc3890372017c1098a77076616b45ad81928427084c585819394ae29bc02f8a7308e606e4538805d14ea145c507804516b2064c46686cd05d20dfc15d8487048a29040f181a4842729bc02f8a7308e606e4538858900ba29d410983150b7a29fc2fc88c08427017c53987a114de1b043a688d115ee2e3c6ae419394de283c514804114e611cc53885890f421b044ee89a104060d646b6876b16b20cec41888d117e60fcc665405f94de1b040dc8a7100ba29d428b800500be29dc15386530b422ea44578a41007a2d6c5148a0f06b6033452b81a30082165c3d18203032608ac43e81e301d629e4612857f0afa1c2413686a680bf1b043a681b914e2017453a8517000a0ecc1cb8a7f001e058c53c867b0e3e017c5d483cb06d229041098a5680bf06e4538805d14ea0e5c53f83b3141e164c2e9874d0a2e00145d38a2900820f2c52082b506b6033445f88c900fa2cf441d81ad0dde049452b80eb08020e9402f8b32872f174c3cd8c970bfe04720dcc3c1145206e4536821906d22dc453b8a7b0766283c5bc83a714dd07760878278837329b40dc8375072e29bc2708a0f00ea29ec1e08a2914ee07742ce83a794e60e9c68785e083bb2f340dcc1b914ee0f045148a5700ea29ec52083c314da138450783550d86080c3d18a6f074e0774284859d01ca114c13c889f01d636c445341b9878228a452b8075148229b42708a0f0b4e29bc1798a7301ca06e413c8b1507350f0e1e184e114d90f0e53783c11452295c520835500ea29ec10187a3141e0bcc539859d01ca009c13c800f01d629e46118b4287832e9c1bf8a6c81031a1c040426b84d62ee44ae43bd88a603921d9c075070229ec2708a7100ba29d41d98a7f0f562e9c45786bf14e629bc3d085fb0b7a234457b8d5d0796039a1d9ca750ba61e6c64b85ff023a29ba1d3ca7f0fc629bc539858d0512263c53a43a399aa0752153c3a302c70a9c0b143a38e121efc2f785ed09890e8620f831e873b10041b2842c81d315440f780e8854f06846924175854e25240ba438980ea29ea03ec07d0a9102962cb80a481fb03f41c440b3834202ca08ec7e302390e163dc8dc08077068401d43798f2e2e4a1bbc0051b650ade2b182b686db01d41a1436b95be18ea1a3c67b068d0d4636084b6869b1e7c5db41478f62051a082c07502090d163d0851e86831e7c57e432f8f361ff2174c01905d10c763d186e8862b1e7462b42f38f4634aa0dac7a50369037617380dc84ff09fc03d42f18f3a140a074c52b05e5036e17880e88103036c040415382a602020abc1570101043e087808081af035c04040d581aa02020aec15d010102be0578080816b02d404042f38a5a0202074c2f30101005e00b80e882c3005c0b04015802a05820c4c0210a2a14ec00280250a9506160c48197113e0612189cc2f17b50c465628ac1157a2a5c3918b08860f1f346d08d5885ff014c50f42f797ba28ca176ca870a2e2a0a175c291186a2a9a16cc6c31461003e49f82cf128e18d400742cf927e1f643ee8741080a003a15ccb8119c10ade61f8d910ad2245c07b8a12854f2524208850685472844515835914b10a8614d840d0816141a14dc7dd0fb61d0c02b4223950a))))) (q (q (q (ReplayFast.packedGroup 6 0x27a44f2807513fa024404b82a9072e27d45c78653038b1ebc0e289ec82e72d6c4ec8173179a27520b9c0e100ba27c43d989e90a2e001403a89fd042a0b5443e80ef13f10386036806f009601c4024804d00ea27f436180e113ea00242d38a050f361c8c4f08b5b171e05644ec87af13aa080c0b98b2919b10386070898f13e103864f2807513fa08540e680e1139a343c4f6859d179a2782070c5a9175603820e6c9d504b627341ad81cc84b7279412d858d051a27b209dc5270b5204ea12dc9e500ea27f4361828d13da31a412d428d915e27820e6c9e500ea27f43618091012627342cc8d0f13da167407281cd04f222c40758d00839b07341de825a850303342cb8b02849722ac41a80910126161412d85a50b3a27344f4835b077505ce04a809106aa31420afc1730029030618480c10e121a8458d84bf1ab621e45fa40f582be1b3403a838701e90716362867b038908f6239811e846b27144c186f084471b2c4d7422185f607dc5138357141108365438b7114c1072e1ab8ca1088d0716239872d023d04c621d822082030b9c08081311149070e28085fd0cad01e65198a4b00f229d20cdc0db0f2900fe01f8ac8816f28ac52c865d016d05de49c88ed126a117c461892f0b0e062414c866b0906137c21f4175915e05ae03a8d7a82bf056c03a8ad682b71d340eb80f482230bb4061410985b225a207ac109155e04442d380f5179a2a4207ac109155e04441d18109155e04442d387a90d9a28f41df816b15422b4c56b8a6b15221bbc47c84e1108e288c5f880f4822304245668aaf15a62b5c07e898f0cf604440af8a3d196e2a8455d8177192a1b040ad415f95a619ec4c78acd15ae03f43618301157605dc64a8aa102b711cc2c688f682770a344a98b751282264a088cad30cf6263c5578ad701fa288c09d8a3d0222257c5488bcd01e9044607e8ad7131e2b4c33d8a23027628f45628111159904ee65b8aa1157605dc64a8af28223343c55040f5944629541ad8aaf1576257c5ad8a6b0dde23ec4438c7f022203ac13c40f181ea03c4378413986ea0f542168435033610a40e241098a7604e4084898f02b635ec185815f000a2da45358ad315ae053c09d8a3c82b714ec0af8acd000a2b5c55087d301362a440a7825306162cb2084c139021104ee5968d670552017a084c6bf159a14ec0028ad7029e1b3402e8a3d1542057c12582cb0a12164c0ad8a55165a2a444578369144601041ad859b019a2314464807d10b620ec43d81ad091604941828109059a114c075871b02761a9a0adc6bf00ba0b2c0af86cd147a00145698ad7029e0aa402f8d6714d62a44366869d179904e629d898f02be2a4409c8b65123e2aea09cc53b000a247c3668abb029e194c16f8b2c81fb04e438e89f70fb21f6c106815b02721c7c4fb871d0fb60f8407e87ab0012265c0d0817504a60c2c1bf81c282eb05d409c415b827203f43d5838102e904e66b180fd0e3a2b5c2ef87db07c200240d08a51027207242008a8c82731f6c3ec862f08062a3207ecd630446058438e815b0fb60f843ec85f90012263c0e582351296072407e89970e3e221455a8847027108d64d981048273263c55f851d046903f60ad81cb030e017c0b0871f14ca0b741118ab5131e2afc28e89f912f626f400489970e3a05bc3ec863709a230fc3ed83e10bf21afc0a785d7143a138409c8d05000a11cc2618bd7068a23443588af701fa0cf211acae91535072617f8ac11592072455b42238e3a056c3ed87d9041b18bc20181cb82ea2a3209cc13915390726533861d193d070e5278a37157e29941aa82d5039106f643c845b050a083a0b0c71d02b61f6c200816100a605d638f8a8a82c3273c38e87db0fb2358431784010012263c5468139132e1c7c51b8abf156a343c50e415b93ee2b5a0acc5a7179904fe1bd85a9027e08d209cc71f153504be5318acd03962baa095cb35093104462ce80e482071b3431840e78bf6180c39c40b785ba080c1a6409d813a01fe43c83db00fd0276074809d071a038c1ee855f0d3e118c1d0409d816e0274040c3170d12020205bc0e90abe02762328bf480ff17d443c838d03ea01fc18f8791083e118c353407f90f207d42fa838d0aae1a9c0f6808080d301a438c807e81132c1c18e403f95820bfc2858a50807b16843f680178b420cfc023863f007a00fc2be857f184a187c1c7847d0032022400b81bd0cca0e34353859f050e1f1a00bc1390cee060c2f680168113144426480690b3d00fe2d087ad0c7e00f4097803f0bf22d4c33a84e913c500fe2d087ad025604bc0758cd5115e0cfc1df80091a2e16843d6835300be2f9c69c839b196a039c5488d630faa24d444084bd14b1002631f803f064e1eb4004815b011200f457a812f01390226044814f0012335401f832700a6056c3d683810f5202dc08183bf03461afc3e4871f0cf6044461f800505fa373a088c4410ac234fa081c009007e02243d68381151502260048cd5007e1eb41c0832705420a6c384868505a233ec04440b7801200fc3d68381150902d655a8d9d12850276310857b02b22d4a004c4e5007e0c9c00482a1053605d438486851a9633ec05a4009807e0c9c0b08621013a002405b89d304790026310803f0f5a0c9c1b180090222278c08184e91a25027601f809d16a105865f6803f0f52) (ReplayFast.packedGroup 6 0xb2c03a8005091a02040ee82bb0b3a149c65b802701ea263c04987730ede1dc40ba818b005e25d42ae894101fa21e41c681ed01ae1a1c13d847b0f2a1a9c2348afb124a0a1c0ef8b3702160054008825707c2315449341df8ff218e20c5c02705960014246808103ba0aec0ba807500a622bc2ce8527196e03d44c7876f0ee2118c13c80eb0216041c3448b2305ea077c02f82ff03162db42fc84f9060e1bec1238934831701d40c580fd13d50bfe31c8bc08577167429380e5173e368c13c8caf1735077600281818b3a07743d6402785fa009c0c041dd83ba118c15d4181859600245444027859601dc03a800511660bf4004802703020b2c07e8a8105fe2a12081c00906da01d430a402785960bf400288b300ee1efc5458879050e01d40408301196e16740138279184a1a9a013c0050596248c5bc83530b3a2e7c24680eb0af209ec0ee802700a62964181888315ee040a181c7770ede369c19c41dd8a4e0aec67081dc86030c0417e8a8486030b2c00482fd000a22cc03a80fd15020bfe2b180930eea1dcc239858d01c223da03bc0050f8201dc3e142fd800a0aac1c685f516250b2e00282fd071a1c642fa82cb151d0bf61558a8e85f30c4c16042e98eea1dcc677428597f20aaa09cc13902460a1443c411982322ada163c50911a62f6a162c7e310a9024e04982c70e2212c2049c2c70d7e001425888630f7e11042f982c510f10206002807f01260202163c2cd058d0b6631b80111ad61f72166cba900ea2a343608a8085971c3c3e142c780ea2d7215cc2b91455083e02787c710f20b1c10742b995021b1c54642b7881e0be2156c68516361a9a049c00500fe0e341ee809285570014071c7bf0f8217cc3874093871a001407480e3012502060028bf508ca0014074807f0102157a049c0930d3e157a058c67b0f621c8c3cd80b10f9a24d4499863d11fe1ad426d8c7a81272ebc071809285432b2c55c8d810bf60684561429b8aaa089a14cca3b1b8a29a2149c723112233f20cfc22d033d0a3636b86cd01dd09862f988790e1e2c7211ac7e3001904d60e6813482ef1b14239820301ee16441ac8b59115a23543c4808c8093012411a400d801a05da078c00d009203c2093c00d0092049a113c049001a089a052c049001a029212dc00d00921d3a125c00d00920c0a124c00d19850906006804912a908ee024800d0a4102860068049014108de00687ea846301240068826845b00343f741cd801a1f9a0e2c00d00922b920cfc00d009220620b9c049001a20520b0c00d009208c20adc0490fed055e024881082a70124406415180922bfa09ac04910110486006843e822b012442740e7801a01245d840e19512039c54240d595ba207c04ccd8914f900d620f80348063314c0184037899a01aa01ac0d5063500ce21a8285059900c639f8010801b00d401b800d13622714018877b0f361e8c4e4899d00120a5c4dc8991139e26a44ca85990d8a00cc3d586c91382334c45389a5167a003c0b086b88067271401887a301c22672018c00d1362271404c86bf173e26b401a803100661eac3d489a906a616142d286c5132226544e789b3133a266416a8bd0813300344d889c5006a00dc09086790cf626f438480990d7a1c740a889c90e462704364870516ca1d9c3d5823b022a2dfc09a41518fb61f6467d862e826b2e7c35086a31ab6249437b412197a6026647d8887024200344d889c5006a00c40198135133226cc4ca8151045a078c04c899d06720b7402f832d13490266610836316f202620a8c00d136227146108991136626541a983590f561eb434e899c826b23ec44388f91072271409a89ad02a226742a6835306aa2e9c4ca4151938a00344d889a9006200cc14b89cf132226540668597075504d644389c5001a26c45bc83530a9a03861b489a4808b07cc1b882c90d962614124824101c21ccc1af82ad008a04d411b40e186e21b2c0f982c9049226141e985a30d0e302c06a8044801b03844da851d0f4200cc01b89c502a615bc46a888702a200340ab89950d8a26a20abc7ab06a6273c5ca854d1331054e30585fb01ea00244dc4151938a03844da851d001a00d4019803702a626f433d815082a700341c3415196c622b2070c98f138900364e286bf0f4200d401b86c9138226a400689b90b1a03844538b3d0caa1aec3c38d3c801b27144d486c913821b3435f87a1006a00cc01b800902b61c8c35e88f9108e00344d68559136a1474305856e81c326a42c68cd2801b158c2c4800c8197032c52840d983222932055c26104ba055c0a8849f00d5025e38388650f7e087c1c3870f0d962bb204acac100ea2b0a024c04913a228045d489e0812701fc2af846508c621041d0409181561f02038c15300d501be27a819e80db07cc02540578a1a03642028057002219cc267853e80930124500404d85de2e5a025c2e707aa32b2024c9e100ea27f40248a050e460242024c0e113d201744f88517000a2794036806f009601c4024804d00ea27f436182150126025c0048187079627d44ee89d50b26174c3dd80ef0f5e359c4ec8b5b1182092c2fc88e90cb102464f2806d00de012c0388049009a01d44fe86c3012a024404b879b02e616140e689d50496243c3ac87e313ea2e3c2d081c4839b05cc2c2806d00de012c0388049009a1e6c070805d13e2)) (q (ReplayFast.packedGroup 6 0x296c120814317b5056e5d48a5881a303442708a588267296c5358a5d00ea299c00b8a6300ba345c5308085199e1ecc08e40d18ff6296c52e8075002e1eb43d58b7301de169435f8a6501fa089452f80a18cf6350a04fc09f1181000e547800302ca2a3c050809715a102865478dbd01421d34629867b105e06845618ab90a3a2a3c2008c3905420fec53e87bb013229a46de84d107c22b2c4c18005155a268c56f888f0f1a21144108bd71aea23344288231087215a40da81050aaa039c07d80d1104620940b981cd02b6081413a881281a32a3c2008a69034230e41fd809914fa0f843e480d1127a1f92068cadf13462ab40028ac31572147415087bb1596260c4478845104204cc4668b7d10a208c42b4836b020a155407d815b076e0342050c00302ca2a3a001c0a1030a2a3c1fd80031b79028654783fb1b7a028456880038e821c3c1eb80030936280a050c3b503422b0c54783fb14fa1eec200809907c22b2c4c18add0e1e0f641c682ab17422ab44d1851701aa1e3441088bf10a602820c2c67b15a1028628b87b7072a0e4c11881450292052c126824f04a217f432380a0830700145568517007105ee3b980150db5041624885d90b6900ee23284630a4e068438486850f2a041401d40ed86420c64076841e82ef296c5168d671535018e16787090d0a018c15e87d7036e0e04219842f05062c920b4c5871a46062445d86e4801b24e44768c13152a0034522414d8f360472051c0a302d2053205dcb6110d202ea0abca991a0e0a2455940ed931201940bd4017877e005a072c98f078a039200bc4e5131e05dc5088a8100be002403a804d002e18ac54589b3013a0ae41768a830b2e03b4151815e81db002407a8bab0b42055c5424017809a05dc0c18a8b01da05dc50883b5030a005c5414185830a017c52182d70f2e145c0c588710cf6306a0c5c3350a9e273c515418580121e6c07a418385b62b840ea84c482ef16ac3d6838106a633540048075067e0efc0eb805f02bf2f9c5458a8d14b228ac16e808082871934140411982322b22063c0c7019e04d209eca35025a28c209dcac7156a04b630185fb01ea06840264105828611f427b86f281cb0da440b83f502be1da206bc7290389029e4ba80d7189502561f686d880f316946a28047027604f2026c04d150d018e3ed81930de501365d4804d00c6292c082825280c701340048abd1752022c0538182809b018c56086c90f560e0450c8253149608345d48a33152e01341798b9f1561018e07a8ba9146625cc3618a97009a138450c806306ea2f340ac8b790b0a2af45588c9508e626fc11d88a680c7018c5258ba9009a138407a8a3300f2298416a8355012a017c1f3818a812b292c5d48a3314320d6c03c8a61040603d43cd8a97009a0bcc2d38ab101ca001c13c846301d6071c5a18c23157d01e610c804c80c703d43cd8ba9157a1f8c03c404d952e2b0c07a879b175228cc04a8a19009a094c5e68b7f158204b4329869d157a29843f1835900c6017c64b82dd07ce0bda096c3750e9228645198859156205dc53082e7025a266c4f78d87112d02565d48a330d8a03d41c088af0f5a1eac42c8ab10b0a16ac3648abd192a2b0439587e3107e1c8c3c084d8809b292c54b8ac3175228cc3628aa5000a03d43cd8a1906660d6c0208597012a2164558847305e62984106836916b62b042d68723030a013440b81f901d6190435e41859582017c5c7828a812b292c5618ba9146628641ad800501ea1e6c0c2805f033e2af401187e30129067e525805f05ae03d451982df16ca298436483e71582062e040846e830b0efc0314079958601d4272806305fa01e20c1c09514662a5c36382fb158601d400484ff05fa2af4045805f0a12053c55f82d7019229841aa8d670dde020447c83e1072223b43ee83430bf222bc15d8a1905220614552853d19f9032600480750191029e31f8ac300ea02543f18a8701ea029c064c40111822d6c3ed83430c5e15d415786ce814f2b0c17d8095150e1f8c07a863f00c6017c16b82fd157e053c5198a970d8e01d44b98a6106aa359c10186ef0f46020447988f911f60f841f283e316ce121c1c8888706862f2419c88af0576029c50c8291154a08a402080c903ca2c441254063958601d404a8abd030e31ac03d80f50dfa133c3f1827f07c20fd4530879f01162afc031893718760c42045c8b30519021e04580870c6d059610f8ad10f861f0456a818307f6100453e8add01321394565871f0cf6068456187b70ba21bf44c182fd071a05942fa8aad0a2e206c410890311b631ec5f480e7049e09343008226830713940c78ad115aa1c7c33d81a115862b2c0c18a5306e60d741b88a2114d228ec361872511f2211c64f8ab90fb61f744e9862f054a31320c1cacb031e06845618ad10f6e174456a82fd071a1c6c2fa817f155a10c428b818306ca36e20c1c67b14d22b7416a887d06f228ec1be8a2082eb060c1ee831a82af11cc1a34139849e0934113410f83f607fc0cf410b8ee61dbc57b86b681af1ab413c409381b6043c4cd408982ae241c381408181121bba03bca970bf62a62013c4e10271005603b8015004e0b2c4c78005002e3254002801701ea01d40b388b3050a1dbc3b88d7b039e0c1a00bc5ed0b4e2d5407685610f7d005604082cb00ea00140ee82bb002e) (ReplayFast.packedGroup 6 0x4c034405381162aa200fc0750142014c1b7801f00ba2164026800d00be021416b8005002e2a1432587ab0d7e2a04239808b12e22a2a050c01f010a273c050800d00be017442c8017009a01a42e98a850f760b5c04587a114222a2c052c67b06f10286034805d009a01d45468aa3142a28bc6878a92810b0144521407d88e614745eb401f939e2a1400f864b00ea2a34034812d00a2005c006805f01ea05ac0118723033e2a02028c07500a20ca454080850d7e01f407e8051002e2a0c5458c21150a0384050408580a2005c09f8be3008d01464d9805080b30684026405180fa053c006805f00ea263c028807f05ba021402c8563007600141768a8b145621f45464085801a017c02882a300fa01d40af405180a20b9c1b189290bc603a43ca4051802e2eac02885ac80fb09ac4eb407b8f5a01542d640798dba04e436d4061802e0182034c01715110186045805880b7022c563401f8342013400b8a8914562a0454284c311a201d442d8a8d19ae26fc5084013803e0684026807516ba005c006805f12c62a345158a811486142416b829700aa0604662817d01fa00141758a8305da01e4020850b019a004c46e807d118a079c2fe8601036230ec42d80a5047d007e0d0804d00ea003402f8a8114860b5c14b805502fa284407e859903020014541801f0a2e142c06685d3117e2324282883b076a2a2c3e08a2b0cf61bf4140864d048101461b18b790f5a24a40c585730c3500f6303832a80770144478803d0646014401d8a310342003434287090d9a0c243508b1b08ee13c41084051807a01440ad8cb71455014601e832300a20166006808480a32ea4518403d864600f40288a8500770034293859d0d0a1c2401d805b1282157435381db0b82269c057405191e200f610a80090646003403a80fd007a0db408183e11a96250c27083cb03ed00f603a815b01fa2a2c03a82150b3a01442938b5d04061e8c006805f05ba0c8c66c88fb110e027419c80eb023a3094580401585ba06bc07983e502920ce44408194801b01a40598017001a01fc02c82d5007a30fc030814f00ea263c03d8187053e03f402685d101ea32541f081c90faa24d449989391186220422f863d111623b4084851d0bae16d400a826713b606442708cc70fc605a2034c0690167003403f805905aa00f461f80610166001402e8859009a030c545803911e601d46a740c3802e02cc371807a816702cc2d48017007a018403a898f009a030c1bf807b037a31aa061ca8501c22a2c5468a111502147440540b3802e00f40308075131e01346d58a8501c22a2c546851d0f5a0e0c508880b1501016600b8075111a018401e80590552337202cc03d00c20fec1a1403d813601d400b80c3007a059c02e804d000a01840a7800d01fa02cc28b82a9078a13fc14f8c6b01b205e407a8d1707c20fdc00385ff00b21f54637893512660ec446182d300720782059c0170186059c27f80b28187026c034c16700ea0174026800500c2053c006807f01fa2d741548a4305aa1e8c0338aab159e28e428b8b3a80cf00145418517018500f601e8067194a041a01ec5a5064e00f2033c06900ce041e1e385a5067e059c02e800500c2053c006807f00ea22bc088805280d3169419f8167000a01d4154838d18d601a4029851300c2053c00680c300fd02ce05980f480d3169419f816700b201a43438107184901a61c682a900ba167c03483cd0bee1f1208ec59d0a4e32a2072c6570a122a02059ca930fc22a9c63a8a2f15561b1c03080fd00ba053c006807f0f3e06ac3f187cd126e31ac61d8c8a80c3005c03040799506174c544406184e20472006c16700ba013400b807913ae018400680b301ea069c0ab400d801a0394541400d80f2275c0308075002e03f40a782a900ba013400285d3016603d40d38c9519060032030c0e500c100fe01f8aaa823b0174045407983b2053c05980e5002e01e4154807500ba03d40d38ba30ba22a0c0268a8d1512145c3cd85ff023a291446e8a12801b00343e641a7802e03940b5419f8b1a1b0417440b380ea02ca0c9c0f515b104d624a84910269062e1738c1c83131a345ab40dd86c20b9c42080dd168105e65d18179015106161e283fb0fba1f6c15e89770ec231aa0b9c947127e06e20adc26117fd00c601888050c5d00c61218030818b10041d281a7013d01360268ac28087010c11b880680231d7c3b08715009e1c3c2f881bf086219cc15881a909f20042055cc73196501c612f825d0156004424d80c500e1050e1fb83f882670b245fd40d18fba2c8415b40a780fe29a2042c2d1020501fe04280d102b6289c5068075002e299c5318a5b026606845308d0f14be029c03f82ba826701d45338a6b0e46345c0ad8a270d86005c531808501a2283452d80410b3214240b981330286029c3c3823d14bd05ce00b8a6300ea299c52d850901a228342cc815b144e010453587231a2e1b0c3c0814f023e07642398a5e8287005c53180d1141a296c2cc807514ce29ac3f180850266029c52f8225107d04ce00b8a6300ea299c53587e31a2e02140688a0d0ba2179c6678292810b04cc0ad8a5d14b203bc532867b00ea03f45138a670d860344506801714c6165402e808514c2145c002895b0796061c51f81f71b2a295c0d180cd117e23144648505187620ec1da87c10dfa))) (q (q (ReplayFast.packedGroup 6 0xfac14d85b4803b03ac086801c81eb0b5c432801e803b007401540ad81d202b402640f3911621ac2aa8145181d03c62c9802c81a3034430c862e81230b4c0d183c5012102663cb82348033006404c40b38fc602ca006c1890019026e3db809a81df1a14094408b8062022a032c06516ed03b62d785f6809b173402640e98b8e0132072c5c9009903860ae804c81bf17ac02640db8b8a013206cc5bf009903560aa804c8197170c02640c98bce0132063c49d009903162f4804c8187129402640c1894e013205bc399009902d6294804c80f31edc03c40b38e3e0be2057c7970569027e200809e8153016c09740a18f3620f204dc5170209008601080c681330d840804001800203c2046c7a3028d00960128248811725840c240878d0a0302041c45b031d0206157822e80ff173c026407b821a07aa003c00718e1000e003800280ef001c0c14075800e0a62038c007054101a6003816480cf001c06a4063800e0262024c0070091017e0038adc80bb001c674405b800e35ca029c00719e501460038cd0808f001c4964041800e28ea01fc007130500ee0038a8e8073001c5684033800e2b52016c007153d00ae0038ab8804f001c556401f800e294a00bc0071441005600386d08027001c672400f800e2b2a006c6f500e21bca004c007130629f4568814b028a04d2003c0070012004c0ac802710c900260048013000e0dd406f40098026001c1ba807504a60f545d480ed0d362192003c98f009a001c004863f0056291c00b801f002a17e42ff81930026003c006805f05ae2ea44578a2f142a0d6c03a8aa900262aac06487dd00fe0f84040401f801200ac009858519560a4200ac007001218fc0158a47002e013402e8013005a01d44578ba901161f8407e8b5d142a28bc020801f019201fc3d18015023d007e003802b1556002400680f50fc6044a00aca2f06b62aa402e8b5d01fa2aac006805f05ae25ac00f807f04aa16ec39280810a4a005447d83e304b609440f28812805b18fc0458cc6802f003402f82d7000a013402e88591546341c64d89170f42233401c80528013005c003801302b62a9a003c04d00ba003402f8517002e01d40038ac9149a1b040048ab30f4211cc1c2805a8013017400b8075000e2b24360800d18522934009853b000a013428b801f00be22bc1758a1b1632002407a879b175203bc51a8191158e01041ad83690cf632044b88039106211a44798125007600b46c64009802e14ec0098075000a007c00780c917520642003c01300ea005c29d8005009a145c02e8063000e00fc52888bf16fa19542618ab7001e032443f400780ba1424031801300ea005c29d8005009a145c00f800d175203bc5ae80fd019201fc0d180cb00ce001c081800906da13441f08033008e0d545188389146d011e00983810a76001428b8075001a068c00f807f0196017402385930ba6017c05a8051168e15242a28483017e115403488e50cb206b409b80eb1806270a034caf10caa0ddc64981b5021d0146002805d001a017c45f88c915e219541bb887b066e324c23581b519da03ec087403380fe01d400b853b000a007c006822104ce014405a400780ce14ec0098063175203bc002804d0a2e01d400680c90346007c03f80cb01fa01745ae8bff0a12164c2e98017115e001c11082670daa03342cd837903c614144628679076a30ec3ca80a90f822bec0bf86fd00661d743aa87a7056610c40b68403173618bc2be40678a76004c0318ba901de03243d1807e80c701342e980130a76017400f80f50bfe2ea4077814d00ea005c29d8005009a145c006805f007e09a45288acf1afa22fa030c7e318250176009800d00be00ac002801700ea2a6454e805d01ea1f8c030879b1752008a030c01300562a4c5e6858504a61afc1ea8375002e2a6403a8a9d00ba03d43f1898f009a14dc2e98197000a007c006879b0e46020c49a8933126e24e4461888b187623b42a284810b6a070c09884b3089e217c095405d80260184007802b001a017c02e8323131e065c03a8a9d000a007c5d4817680c30184509805d00562a4c00b8a990026263c54a85ad00ee1ffc5e68a4480c300ac00b8013115e263c006805f00ba0c8c0cb8075153a001400f8ba900c605da02ec013002e01fc26a8401061623043ed84f900ba22bc04f8b1f010e03140db823909c50176009802b00fe135400b807b01910026006805f05ba004c2fc82cf001101461918bdf01ee1ffc46a8b6f0119002603a8009003e046409e887d027500ee00b801306d21e443c980db194e1c3c1ef80a90f8605fc019402b82b6004e5408017002601740b5401380ea2a34034803b150a019c508858f002601fc07b80510f4a005c0708a4300c2003402f81cb03260684026802b11a2117c1688c3b11d20b64072816f0ba21c743df86fd059a2f6a033cb7300c1007e006805f0f761ed400f4061801a017c02e80f50f6a004c5f3801702d601fc03a8051148628ac1aa80b680bb068401d801300c100ee04d803b00ba0134028800d002601fc03a801700be022c54687bb00cd00ee5408075151a01442b1801300fe005c006805f0f461b0401d80f502d619743228cb7126e008c5158203021502163ec8d610c5d007e02681a10325004e4e7801f00a2005c006805f002603d40b5879b03ba008a009c01f00a2) (ReplayFast.packedGroup 6 0x2dec0f98c650f26107c05e830d1ab611845718dad01da26ec27c80b900fd01e601d83c507ea248417780d500f20e343df80ad01b2032c0f88259018d019601d870901ed006e384803b003602b40628064815300ec1ea87090d0a339c1318175098203b204ac03b078a0fd4633845c80ef032405a80e519ee157c2318077012901ce0668a07034a0ed405440658d0a01cc06180648153339c0f185d108960c32050c05b0141028e059841f00760f5439981f3116603bc4c44095807603a43e284bf0e1d01e601d83f5171101ae3d985d307de025411980a2808f145c2e980ba8043008400dc03b078a011c00d8079016d008601d83c501be03142b5806b04ba0b0c0f48020808f00ec1e287c50036011c06080c30dd606640a18b88814302842ff80a914ed02ce01d83d516f5004e33d80128147145c5b3888b0a92028c07c40b197663064056408d974603d406f838c80f3035436f40778d2a066a03ac2f10f9a17fc559406f804e145c00287b70da6007401f881b1042276c48188db07d61b7403c85db01cd018e05387c91a2e08ac03189de80af1b04059404d801e016c1608192806b254c2dc806f1855000e05880eb00ea00ec00182c9006a0d4c03b81c10266084c3878057009901de03b803b0006025c01c867b0f6e30fc053801f05aa0bf400940778076000c018803b0006025c03b8003016200d403a803b011a070406e804d04250236001803b045601d416480b1006a0d4c0468435085a06dc067408d801e00ec01c8193000e0074053803f01620ed407b83e70cf61ec42ff808d126621ac47f80f3083a052403c40cf8842359420d87c7048a2f3a03bc003007601d416483530e25008601084f300e500863c8868b01c20ec2004c4950f6e007436e88bf0a2e00fc1158251049a039c00480210c02152403c8649077205c2039c25d1a3a050c06d83ae80c3164c3f187b30bfe145c2e9806111d2239c47288c311162d842a285b517de1f3404a845908aa137444d40438e461b0428480e304e603fc2c988c3115618f403b8483040e033c0448d2d00e6010c24540e38b26142439186c1121e2454461863d00ee23b424180cf1826198430480e281ff164c28487230d822f6c163890f122a1824461863d00ee23b424180cf0cc2038e082884d0365035e39186c1007e1b4c3d8867b003a05345ed8609121e243431e82e101fd01de31e88c30b261c8c36084830a921e0c3c3814d0c1203fa001c0031a2e064c01680a7016200ec03b83b50e1e0f141158117095e00cc39186c1007e003c02d85090c8a24d449989370c7a21ac61d841d04e6035c07b407781621f02001c0b1007631ac02c822b0f7602c401d80e3004e00cc033800f0ba600b4284851705fa029c00f82d5007e1e8c3608bff00d20ed43878b2709960ab401c801d00ee1c7c33d88f3121a1d4435b882100060c940148230820b081c07f867d045903fe10386b70d6a082412d40d78d8205240a2814b02a2054c0938207045a19f423686b4812b02541f780d70f99037660887c7058621da01ac0a7006a007a057c735015d02c601d87110162034e1c683d900d102c6016870901561c44053801f06ae064c01d83530072358c3d880330a12005c31f805b1a2e1bf41c683d9037602c43e789371876034c3ab40b1871a0f641f0842e815f2e8c11540ab80ce003a026c70f07b20f1402781d30a1a35945e789190155011e06a804c800300cc361871f032600ac00b804700b6003c03880b104fa1ef4328893503fa080410e88350c7a049423a800080fb16f4016406789ca00ea01ac357002d007601d801d0dfa045c3e0401d80fa00e407f80330dfe1c0433d801d032601643db8035001e1bf401385d301fa00b42c980af007600cc3608059004e145c00280390e3e19ec3db806910ca0f1400f8081014e017c0338077130222fc479846d0a92081c010408191821004042808117d502be02c80270a2e19ec3db800f007e005c01d806910ca0ed41e2801f015e08ac28580a7117e230443480dc82031b0c02040fd800a03f207fc0390cf600740c980590f6e00d401d807d000a00c407ec051002501f60ad803a802701c4016802b002601f206ec0590ba6145c3db85f90c5e03e42da8555051e052411340c7818e1e4408083ac818f1e5435383a91ab601fa00ec03b0dfa00d406380dd003a1bf407b404582c2012445c8496803b00e433d80070f92017401380050f62003c28b85ff0ba601dc42f89db119a016c01d804505921b2c07d801f054e08ac1bc83e7002e029c00e839e81eb2e8c3e080c51759037606e822b0dfa03ea06ec039001e00d40638005004e1f2402e80070082037437e80eb81ee00ea06ec67b0f6200fc28b85ff0ba620843c689db01d6236c1f583e904ee09bc07c85b502961254249811510260122063cca3007621e41eb8c26815b037c07e403581ea00ea00cc06304560b5c00f836705c60b74172802702360b4c007803f07aa12ac02580dd189202fc0f78035086e08dc00c882b005601c468380ff016e031c06280ac81ff1dfc3c587770f0a174c5f288bf0caa21a44e185b7031a03fa049c905012503d637e8c6b01ea08aa081c77f0f161e142ff830f0f99040607080cb0d0e1e5207ec0c500d503ee635803a81ef1f043df80c50e1d03ae3d885170ba620844ed88db07d2)) (q (ReplayFast.packedGroup 6 0x404f80a6800b000c0088193001e00240208001014e007401c801304560014005803300b6003439a401180760f541c58020800b009c28b800f0ba6004c0b1822b007200240208001014e00fc00281930bfe005c019805b014200441a089331276052c0a486810d06222c2da80e709260a74024401780760cc400140138552000a008c7b10ba617fc07c897d17dd000e01d815b001e009c07880090076000c01c80970105000e013800300b2145c002801f0002029c16a800900821edc008887d0065004602c87b7003e000405382d50032004a003c03b078a022c0344003804e001400080a7001e00ec0c98003012e00cc02d80910061000e0c98005003e000405382d5001e0024001822b0046016c00585ff000d000e00080a7001e007c0028027032600e4001803300b602343d882d50ba6145c2ff806117de24d449988c315b6222c13684830a8a026c01240038e2203ea000c03b0002000c173835d002200ec058812310ca05d426780ec802300ec1ea8c7d191e083a001c001007620bc000800b000a004400f871101f608ac16b80030072058c009401180760004417800f0002002c06881930bfe007c38880fb04560b5c00180078072001c33d806e800700ec004821f11ea2bb43874001801200ec001804b06ba07bc000891d0125000600780030042064c00880390066007402d80010bfe2fbc6b187b1126623fc0bd8935118600ec25580bf013a00ac28e800f004e341c6814001802200e400e80030042064c02d803b009607d40f784ab017e0d7417383d50012010401980b7015a024c3e280710e3204043de80370ca2086c0004011800600840c9805b0076012c0fa81ef095602fc1ae82e707aa003c3428ce7013a17440568005004e02a428b8047012a22fc68385488007003c004803b003e000c02c815b17fe01a401385d10e1e0f1428b8b27099608ac01787bb05ae00e40088081014a005a008c009011d000e0078009008200cc02d81930006007401c80110bfe2fbc006c93718760032008c19300721ec400e8d6300120104019808d00a605ec47f890d001b085c016400380b6007c0048003006200440c987b300e200ac342870900b6003c01f803b078a0fd449082ef177a1f1400681410ba221e438e8103004e048403a40318012006c008c8b3000a014a004c00900a200ec272803b00221c443658951059200c2005c00b00750046004803b0022064c02c84e502b62ffc069802100d2015403d870f078a1304265822b055a1eec01c867b01f90046004802b006a00140138515002200e46b1803d001200ec272867b014e1ec43e4807100b6018c42f8c6505aa007a01ec03b00da007c0088d630072007401a8027001200ac33d803d0c1601141df822b05ae01ba022c60b0cf61ec43e48033001e016c02683510ba6026201ec03b00da007c0088d63001200ac01a80270a2a00143e484e500e2016c03c8ceb045500463e4803b171e016c0048071006a009c015803d014e004403e403d8f9200ec5c7805b001200d46838071001e009c015803300da007c03287b30ba60cbc1448098806b002401588b3007200b401984bb0e5602aa010c03b07aa01a2008c0091a0e009c0028071001e00ac01988cd08be24d4401822b00d60082004c009006a017402f801100a900d6004801900b9004601d805d052a017a004c03b00120b2400c87110d96254400880318e2210542638c5a802300ec36583870e2200441114019806200ea008c03b05920044153895105621434387866d1965002e07b8717009e02b45894009807600cc00483d500d2064c033800f00da319401680a7045614243608723058a007403f80a2801300ec272801f006600ec007800b00b20bf402a8173014e007401c82d50cf61edc38f815b17fe009c03485d10a2e1c3c1e28821103e12bc46d8901001231ea005c05d0326000c6b18039003a016c007801f006600ec0578035000a009c022800b005a08ac00c80570079011601c867b03261ec46b1801d00b6003c0198017011208ac16b8073005a00f633d87b10d8200f45ed890f121a242c56d882111fe2d8428d884b161e011201ac00300760d940c98d630072007402d800f006600b4360805717b60324485803516c201dc2fc85ca815f064c001805b001e029c0598005004e00b46b18039003a00cc06b86c10ba202bc5ed40b3814e064c0018d630072007402d800f006600b4360805717b60324057c90b16c202ba044c03b06ca0f141fa892105de101c1058b89185a10ac13240738a2e174c1bc400380b6000c3428073012a22cc002805d00a501ce001805b0326003c0198d17014e22cc002802700a6024400d4043802e22fc28540038326003c01988b3004e000c3428dcb012a174411587b5005a01942ff814c800722cc0138005042a1b4c02d8193001e007c0198d170006029c048801b0456191449a8937118621d461d847900e6046c01686c100661c8c01f850900862f6c13985dd011101ce013801705d601ca04fc00501230184016408f80761394200809f0fb6274c041c015070d01ee01d81a307f6024202ac03b118210043ed84f900aa274c3a282bd00f60afc2738bc30739015601d8365080223043ed84f900aa252404788c7163e0674041834b0fd210bc0e886f909821c3a03fc09d00760f5467386850e12) (q (ReplayFast.packedGroup 2 0xc002802100b9001601d815b0002007c001803f0efa1dec01d802700ba017c028805917fe1394003840102e602142e8800f045600a400e803901021c7412080428007000402e801900a1000601d84e50006027401d80030012001404b80010036005404340018076000c0028011012e00cc0c98027001e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176899 : (runProg 6 (evenMask 217) (s2176899,get4 s2176899 0) p2176899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h51 h60 h62 h100 h114 h115 h122 h123 h125 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z905 51),(R Z4009 u60 60),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1567,Z2386⟩,⟨⟨(R u71 Z308 71),Z3575,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),(R (R Z4090 u32 32) u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R u57 Z2505 57)⟩,⟨⟨Z496,Z3805,Z496,Z496⟩,Z1290,Z2019,Z2757⟩,⟨⟨(R u70 Z676 70),Z3932,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R Z2221 u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3410,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,(R Z4029 u60 60),Z962,Z962⟩,Z1616,Z2414⟩,⟨⟨(R u1 Z370 1),Z3637,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),(R Z4112 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z534,Z3841,Z534,Z534⟩,(R Z1321 u122 122),(R u57 Z2080 57),Z2808⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2255,(R u57 (R u51 Z3013 51) 57)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z999,Z4049,Z999,Z999⟩,(R u1 Z1659 1),Z2436⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,⟨Z1198,Z4136,Z1198,Z1198⟩,(R u70 Z1940 70),(R u51 Z2653 51)⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,Z1351,Z2136,Z2846⟩,⟨⟨Z784,Z3971,Z784,Z784⟩,Z1509,Z2307,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z4068,Z1048,Z1048⟩,(R u114 Z1725 114),Z2461⟩,⟨⟨Z463,Z3754,Z463,Z463⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2724⟩,⟨⟨(R Z628 u69 69),Z3912,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,(R Z2169 u122 122),Z2889⟩,⟨⟨Z840,(R Z3989 u32 32),Z840,Z840⟩,Z1534,(R Z2354 u62 62),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z916 51),Z4015,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1573,Z2392⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),(R Z4094 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1824,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,Z1294,Z2028,(R u126 (R u114 Z2784 114) 126)⟩,⟨⟨(R u7 Z691 7),Z3938,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,Z2225,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z4034,Z972,Z972⟩,Z1627,Z2419⟩,⟨⟨Z391,Z3653,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z553,Z3866,Z553,Z553⟩,Z1330,(R u121 Z2096 121),Z2814⟩,⟨⟨(R u71 Z732 71),(R Z3955 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2265,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3469,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4053,Z1003,Z1003⟩,(R u65 Z1676 65),Z2442⟩,⟨⟨Z433,Z3715,Z433,Z433⟩,⟨Z1207,Z4143,Z1207,Z1207⟩,(R u70 Z1947 70),(R u114 Z2684 114)⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,(R Z1370 u123 123),Z2140,(R Z2857 u115 115)⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,Z1513,(R Z2325 u125 125),Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3534,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),(R Z4074 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2472⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,(R u121 Z1249 121),(R u71 Z1991 71),Z2733⟩,⟨⟨(R u6 Z638 6),(R Z3916 u100 100),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1408,Z2193,(R Z2909 u128 128)⟩,⟨⟨Z872,Z3993,Z872,Z872⟩,Z1549,(R u126 Z2363 126),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z947 u115 115),(R Z4019 u32 32),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1579,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4101 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,(R u114 Z2570 114)⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,Z1301,(R Z2060 u100 100),(R u126 (R u114 Z2790 114) 126)⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1445,Z2232,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3432,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z4038,Z977,Z977⟩,(R Z1637 u128 128),Z2424⟩,⟨⟨(R u65 Z403 65),Z3660,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),(R u51 Z2607 51)⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,Z1339,(R u121 Z2104 121),(R u51 Z2819 51)⟩,⟨⟨Z752,Z3959,Z752,Z752⟩,(R Z1479 u125 125),Z2280,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3483,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,Z1687,Z2450⟩,⟨⟨Z442,Z3721,Z442,Z442⟩,⟨Z1214,(R Z4159 u60 60),Z1214,Z1214⟩,Z1958,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,(R Z1374 u123 123),Z2150,Z2880⟩,⟨⟨(R u1 Z804 1),Z3981,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,Z2329,Z3234⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u51 Z1752 51),(R Z2484 u128 128)⟩,⟨⟨Z478,Z3784,Z478,Z478⟩,(R u121 Z1257 121),(R u71 Z1999 71),Z2742⟩,⟨⟨Z656,Z3920,Z656,Z656⟩,Z1412,Z2197,(R u57 Z2915 57)⟩,⟨⟨(R u114 Z884 114),Z3997,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1555 u32 32),(R u126 Z2371 126),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z4023,Z954,Z954⟩,Z1584,Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),(R Z4105 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),(R u114 Z2579 114)⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R u126 (R u114 Z2796 114) 126)⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1454,Z2241,(R (R (R Z2972 u50 50) u60 60) u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z4044,Z984,Z984⟩,(R u1 Z1644 1),Z2432⟩,⟨⟨(R u65 Z411 65),Z3670,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,(R Z4129 u60 60),Z1176,Z1176⟩,(R u6 Z1918 6),(R u51 Z2617 51)⟩,⟨⟨Z575,Z3885,Z575,Z575⟩,Z1346,Z2112,(R u51 Z2824 51)⟩,⟨⟨Z775,Z3963,Z775,Z775⟩,Z1487,Z2302,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3510,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,(R Z4064 u32 32),Z1035,Z1035⟩,Z1704,Z2457⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,⟨(R u57 Z1225 57),(R Z4166 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),Z2719⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,Z1383,(R Z2164 u122 122),Z2884⟩,⟨⟨(R u65 Z824 65),Z3985,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u126 Z1523 126),Z2334,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3569,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4085,Z1079,Z1079⟩,Z1768,Z2488⟩,⟨⟨Z487,Z3791,Z487,Z487⟩,Z1263,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3924,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2214,(R u57 Z2919 57)⟩,⟨⟨Z898,Z4005,Z898,Z898⟩,Z1563,Z2382,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u51 Z907 51),(R Z4010 u60 60),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1569,Z2388⟩,⟨⟨(R u71 Z309 71),Z3577,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),(R Z4091 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1820,(R u57 Z2506 57)⟩,⟨⟨Z500,Z3806,Z500,Z500⟩,Z1291,Z2022,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u70 Z677 70),(R Z3933 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R Z2222 u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z964,Z4031,Z964,Z964⟩,Z1621,Z2415⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4113,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z537,Z3847,Z537,Z537⟩,Z1322,(R u57 Z2081 57),(R u51 Z2811 51)⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2256,(R u57 (R u51 Z3014 51) 57)⟩⟩,⟨⟨⟨Z162,Z3446,Z162,Z162⟩,⟨Z1000,(R Z4050 u32 32),Z1000,Z1000⟩,(R u65 Z1670 65),Z2438⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,⟨Z1200,(R Z4137 u60 60),Z1200,Z1200⟩,(R u70 Z1941 70),(R u51 Z2654 51)⟩,⟨⟨Z586,Z3897,Z586,Z586⟩,Z1354,Z2137,Z2847⟩,⟨⟨Z786,Z3972,Z786,Z786⟩,Z1510,Z2309,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z4069,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u114 Z1727 114),Z2462⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2726⟩,⟨⟨(R Z630 u69 69),(R Z3913 u32 32),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1405,Z2170,Z2898⟩,⟨⟨Z845,(R Z3990 u32 32),Z845,Z845⟩,Z1545,Z2356,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4016,Z926,Z926⟩,Z1575,Z2394⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),(R Z4097 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1825,(R u121 Z2531 121)⟩,⟨⟨Z507,Z3826,Z507,Z507⟩,Z1295,Z2045,(R u114 Z2786 114)⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2227,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,(R Z4035 u32 32),Z973,Z973⟩,Z1634,Z2420⟩,⟨⟨(R u65 Z396 65),Z3654,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),(R u51 Z2595 51)⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,Z1332,(R u121 Z2098 121),Z2815⟩,⟨⟨Z735,(R Z3956 u100 100),Z735,Z735⟩,(R Z1476 u125 125),Z2268,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4054,Z1004,Z1004⟩,(R u65 Z1679 65),Z2444⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,⟨Z1210,(R Z4144 u60 60),Z1210,Z1210⟩,(R u70 Z1949 70),(R u114 Z2686 114)⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,(R Z1371 u123 123),Z2141,(R Z2858 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1514 126),(R Z2326 u125 125),Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3543,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4076,Z1057,Z1057⟩,Z1748,Z2474⟩,⟨⟨Z474,Z3761,Z474,Z474⟩,(R u121 Z1251 121),(R u71 Z1993 71),Z2736⟩,⟨⟨(R u6 Z644 6),Z3917,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2194,(R Z2910 u128 128)⟩,⟨⟨(R u114 Z875 114),Z3994,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1550,(R u126 Z2365 126),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u115 115),(R Z4020 u100 100),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1581,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4102 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R u114 Z2571 114)⟩,⟨⟨Z521,Z3830,Z521,Z521⟩,Z1306,Z2064,(R u114 Z2792 114)⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1450,Z2234,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3433,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4039,Z978,Z978⟩,(R Z1638 u128 128),Z2425⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,(R u6 Z1912 6),(R u51 Z2614 51)⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,Z1341,(R u121 Z2106 121),Z2820⟩,⟨⟨(R Z760 u32 32),Z3960,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1480 u125 125),Z2285,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3486,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),(R Z4060 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2451⟩,⟨⟨Z443,Z3722,Z443,Z443⟩,⟨Z1216,Z4161,Z1216,Z1216⟩,(R u7 Z1962 7),Z2700⟩,⟨⟨Z612,Z3905,Z612,Z612⟩,Z1375,Z2154,Z2881⟩,⟨⟨(R u1 Z806 1),Z3982,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,Z2330,Z3236⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3564,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u51 Z1754 51),(R Z2485 u128 128)⟩,⟨⟨Z480,Z3786,Z480,Z480⟩,(R u121 Z1258 121),(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,Z2200,(R u57 Z2916 57)⟩,⟨⟨(R u114 Z886 114),Z3998,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1558 u32 32),(R u126 Z2372 126),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z956,Z4024,Z956,Z956⟩,Z1586,Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4108 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R u114 Z2580 114)⟩,⟨⟨Z527,Z3837,Z527,Z527⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R u126 (R u114 Z2797 114) 126)⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2250,(R u57 (R u51 Z3010 51) 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,(R Z4045 u60 60),Z988,Z988⟩,(R u1 Z1649 1),Z2433⟩,⟨⟨(R u65 Z412 65),Z3675,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1184 u32 32),Z4131,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1924 6),(R u51 Z2618 51)⟩,⟨⟨Z577,Z3886,Z577,Z577⟩,Z1347,Z2117,Z2834⟩,⟨⟨Z777,Z3964,Z777,Z777⟩,(R (R Z1505 u32 32) u62 62),Z2303,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3512,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,(R Z4065 u100 100),Z1037,Z1037⟩,(R Z1716 u50 50),Z2458⟩,⟨⟨Z457,Z3737,Z457,Z457⟩,(R u57 Z1226 57),(R u7 Z1971 7),Z2721⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,Z1389,(R Z2166 u122 122),Z2885⟩,⟨⟨(R u65 Z826 65),Z3986,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u126 Z1525 126),Z2336,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3570,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,Z1269,Z2011,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3929,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R Z2217 u123 123),(R u57 Z2920 57)⟩,⟨⟨Z900,Z4006,Z900,Z900⟩,Z1564,Z2383,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z4013,Z909,Z909⟩,Z1570,Z2389⟩,⟨⟨(R u71 Z310 71),Z3578,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),(R Z4092 u32 32),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1821,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,Z1292,Z2023,(R u114 Z2780 114)⟩,⟨⟨(R u70 Z679 70),(R Z3934 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1422,Z2223,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z966,Z4032,Z966,Z966⟩,Z1624,Z2416⟩,⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4114,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z551,Z3854,Z551,Z551⟩,Z1327,(R u57 Z2083 57),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z729 71),(R Z3953 u32 32),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,Z2259,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3451,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1001,(R Z4051 u100 100),Z1001,Z1001⟩,(R u65 Z1673 65),Z2439⟩,⟨⟨Z428,Z3712,Z428,Z428⟩,⟨Z1202,Z4139,Z1202,Z1202⟩,(R u70 Z1944 70),(R u51 Z2657 51)⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,Z1356,Z2138,(R Z2855 u115 115)⟩,⟨⟨Z787,(R Z3973 u60 60),Z787,Z787⟩,(R u126 Z1511 126),Z2311,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 Z1736 114),Z2465⟩,⟨⟨Z468,Z3758,Z468,Z468⟩,(R u57 Z1235 57),Z1979,Z2729⟩,⟨⟨Z633,(R Z3914 u32 32),Z633,Z633⟩,Z1406,Z2183,(R Z2906 u128 128)⟩,⟨⟨Z847,(R Z3991 u100 100),Z847,Z847⟩,Z1546,(R u126 Z2358 126),(R (R (R Z3286 u32 32) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4017,Z929,Z929⟩,Z1576,Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,(R Z4098 u32 32),Z1105,Z1105⟩,Z1852,(R u121 Z2532 121)⟩,⟨⟨Z510,Z3827,Z510,Z510⟩,Z1296,Z2051,(R u126 Z2787 126)⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,Z2228,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z975,(R Z4036 u100 100),Z975,Z975⟩,(R Z1635 u128 128),Z2421⟩,⟨⟨(R u65 Z399 65),Z3656,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),(R Z4120 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),(R u51 Z2601 51)⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,Z1334,(R u121 Z2100 121),(R u51 Z2817 51)⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R Z1477 u125 125),(R Z2271 u100 100),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3471,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4055,Z1013,Z1013⟩,(R u65 Z1682 65),Z2445⟩,⟨⟨Z437,Z3718,Z437,Z437⟩,⟨Z1212,Z4146,Z1212,Z1212⟩,(R u70 Z1950 70),(R u114 Z2688 114)⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),Z2143,Z2859⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1516 126),(R Z2327 u125 125),Z3232⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3545,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),(R Z4077 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u51 Z1749 51),Z2476⟩,⟨⟨Z475,Z3762,Z475,Z475⟩,(R u121 Z1252 121),(R u71 Z1994 71),Z2738⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2195,(R Z2911 u128 128)⟩,⟨⟨(R u114 Z878 114),Z3995,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1552,(R u126 Z2367 126),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1582,Z2404⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4103 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1869,(R u114 Z2573 114)⟩,⟨⟨Z522,Z3831,Z522,Z522⟩,Z1309,(R u57 Z2067 57),(R u126 Z2793 126)⟩,⟨⟨Z709,Z3945,Z709,Z709⟩,Z1451,Z2236,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3434,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z979,Z4040,Z979,Z979⟩,(R Z1639 u128 128),Z2427⟩,⟨⟨(R u65 Z408 65),Z3663,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1164,Z4127,Z1164,Z1164⟩,(R u6 Z1914 6),(R u51 Z2615 51)⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,Z1344,(R u121 Z2107 121),Z2821⟩,⟨⟨(R Z763 u32 32),Z3961,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1481,Z2297,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3508,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2455⟩,⟨⟨Z450,Z3724,Z450,Z450⟩,⟨(R u57 Z1220 57),(R Z4162 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1965 7),Z2706⟩,⟨⟨Z616,Z3906,Z616,Z616⟩,Z1377,Z2158,Z2882⟩,⟨⟨Z814,Z3983,Z814,Z814⟩,(R u126 Z1520 126),Z2331,Z3237⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u51 Z1760 51),(R Z2486 u128 128)⟩,⟨⟨Z481,Z3787,Z481,Z481⟩,(R u121 Z1260 121),(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2203,(R u57 Z2917 57)⟩,⟨⟨(R u114 Z889 114),Z3999,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1561,(R u126 Z2374 126),Z3325⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z957,Z4027,Z957,Z957⟩,Z1614,Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1132,(R Z4109 u100 100),Z1132,Z1132⟩,Z1883,(R u114 Z2583 114)⟩,⟨⟨Z528,Z3839,Z528,Z528⟩,(R Z1319 u122 122),(R u57 Z2076 57),Z2806⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2252,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,Z4047,Z992,Z992⟩,(R u1 Z1650 1),Z2434⟩,⟨⟨Z417,Z3684,Z417,Z417⟩,⟨(R Z1187 u32 32),Z4132,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1926,(R u51 Z2619 51)⟩,⟨⟨Z578,Z3890,Z578,Z578⟩,Z1348,Z2122,Z2840⟩,⟨⟨Z778,Z3969,Z778,Z778⟩,(R (R Z1507 u32 32) u62 62),Z2304,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3514,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4066,Z1039,Z1039⟩,(R Z1718 u50 50),Z2459⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2722⟩,⟨⟨Z625,Z3910,Z625,Z625⟩,Z1402,(R Z2167 u122 122),Z2886⟩,⟨⟨(R u65 Z834 65),Z3987,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u126 Z1526 126),Z2340,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3572,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),(R Z4087 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1795 u100 100) u115 115),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z493,Z3801,Z493,Z493⟩,Z1283,Z2016,Z2753⟩,⟨⟨(R u70 Z673 70),Z3930,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R Z2219 u123 123),(R u57 Z2921 57)⟩,⟨⟨(R u51 Z902 51),Z4007,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1565,Z2384,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z913 51),Z4014,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1571,Z2390⟩,⟨⟨(R u71 Z311 71),Z3579,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),(R Z4093 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1823,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,Z1293,Z2025,(R u126 Z2781 126)⟩,⟨⟨(R u7 Z688 7),Z3937,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2224,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3420,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z968,Z4033,Z968,Z968⟩,Z1625,Z2418⟩,⟨⟨(R u1 Z383 1),Z3652,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4115,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z552,Z3861,Z552,Z552⟩,Z1328,(R u121 Z2093 121),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z730 71),(R Z3954 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,Z2261,Z3098⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3463,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,Z4052,Z1002,Z1002⟩,(R u65 Z1675 65),Z2441⟩,⟨⟨Z431,Z3713,Z431,Z431⟩,⟨Z1204,Z4142,Z1204,Z1204⟩,(R u70 Z1946 70),Z2666⟩,⟨⟨Z593,Z3899,Z593,Z593⟩,Z1360,Z2139,Z2856⟩,⟨⟨Z789,(R Z3974 u60 60),Z789,Z789⟩,Z1512,(R Z2323 u125 125),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z4073,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1741 u100 100),Z2468⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,(R u121 Z1246 121),(R u71 Z1988 71),Z2730⟩,⟨⟨(R u6 Z635 6),(R Z3915 u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1407,Z2191,(R Z2907 u128 128)⟩,⟨⟨Z856,(R Z3992 u100 100),Z856,Z856⟩,Z1547,(R u126 Z2361 126),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z4018,Z935,Z935⟩,Z1578,Z2398⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨Z1110,(R (R Z4099 u32 32) u60 60),Z1110,Z1110⟩,Z1855,(R u114 Z2568 114)⟩,⟨⟨Z516,Z3828,Z516,Z516⟩,Z1300,(R Z2059 u100 100),(R u126 Z2788 126)⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1444,Z2230,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨Z976,Z4037,Z976,Z976⟩,(R Z1636 u128 128),Z2422⟩,⟨⟨(R u65 Z402 65),Z3658,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R u51 Z2606 51)⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,Z1336,(R u121 Z2102 121),(R u51 Z2818 51)⟩,⟨⟨Z746,Z3958,Z746,Z746⟩,(R Z1478 u125 125),Z2276,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3472,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,(R u65 Z1684 65),Z2449⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,⟨Z1213,Z4158,Z1213,Z1213⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),Z2145,Z2869⟩,⟨⟨(R u1 Z802 1),Z3980,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u126 Z1517 126),(R Z2328 u125 125),Z3233⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3546,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),(R Z4078 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1751,(R Z2482 u128 128)⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,(R u121 Z1255 121),(R u71 Z1997 71),Z2739⟩,⟨⟨(R u6 Z648 6),Z3919,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,Z2196,(R u57 Z2914 57)⟩,⟨⟨(R u114 Z880 114),Z3996,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1553,(R u126 Z2369 126),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1583,Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3610,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4104 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1874 u5 5),(R u114 Z2574 114)⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,Z1312,(R u57 Z2070 57),(R u126 Z2794 126)⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1453,Z2238,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4043,Z981,Z981⟩,Z1640,Z2430⟩,⟨⟨(R u65 Z409 65),Z3665,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1170,Z4128,Z1170,Z1170⟩,(R u6 Z1915 6),(R u51 Z2616 51)⟩,⟨⟨Z574,Z3884,Z574,Z574⟩,Z1345,(R u121 Z2109 121),(R u51 Z2823 51)⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,Z1486,Z2299,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3509,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4063,Z1032,Z1032⟩,Z1698,Z2456⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4164,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2712⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,Z1378,Z2161,Z2883⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u126 Z1522 126),Z2333,Z3257⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1763 51),(R Z2487 u128 128)⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,(R u121 Z1261 121),(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3923,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2209,(R u57 Z2918 57)⟩,⟨⟨Z892,Z4000,Z892,Z892⟩,Z1562,Z2377,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3401,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4028,Z958,Z958⟩,Z1615,Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),(R (R Z4110 u60 60) u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R u114 Z2586 114)⟩,⟨⟨Z533,Z3840,Z533,Z533⟩,(R Z1320 u122 122),(R u57 Z2078 57),(R u51 Z2807 51)⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2253,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4048,Z998,Z998⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,⟨Z1194,Z4135,Z1194,Z1194⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨Z579,Z3895,Z579,Z579⟩,Z1349,Z2124,Z2841⟩,⟨⟨Z781,Z3970,Z781,Z781⟩,Z1508,Z2306,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z4067,Z1045,Z1045⟩,Z1724,Z2460⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2723⟩,⟨⟨(R Z627 u69 69),Z3911,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R Z2168 u122 122),Z2888⟩,⟨⟨(R u65 Z835 65),Z3988,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1528,Z2342,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3574,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4089,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1797 u100 100) u115 115),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z495,Z3803,Z495,Z495⟩,Z1289,Z2017,Z2756⟩,⟨⟨(R u70 Z674 70),Z3931,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R Z2220 u123 123),(R u57 Z2922 57)⟩,⟨⟨Z903,Z4008,Z903,Z903⟩,Z1566,Z2385,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176899 ok2176899)
