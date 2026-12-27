import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2448801 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (lf 3154468903) (lf 14295916739) (lf 69826438291535)) (node (node (lf 12282175639) (lf 1917034) (lf 12282175639) (lf 12282175639)) (lf 7010591510958326464662) (lf 68725718605853) (lf 1153058410315186360)) (node (lf 12819095703) (lf 139100906021045) (lf 6913040483) (lf 3219847)) (node (lf 127005875298467) (lf 581701) (lf 66527500738601) (lf 3178813))) (node (node (node (lf 385055) (lf 100066832859176) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 140203773452495)) (node (node (lf 828750302635262088) (lf 136354072559706) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279021593) (lf 123709890928845) (lf 68726792364093)) (node (lf 12013838499) (lf 69823216672815) (lf 15504007331) (lf 3162383)) (node (lf 101716705222821) (lf 981897982156300482) (lf 61030211084331) (lf 3277151))) (node (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 991329) (lf 1153052362330144944)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 12913153249393756454942) (lf 14093889002893577404478)) (node (lf 10773348923201055662114) (lf 1597507) (lf 130307766132901) (lf 3440927)) (node (lf 102816082649251) (lf 15906480325) (lf 1062978719843958954) (lf 3539303))) (node (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 121510733439131) (lf 17114800375)) (node (lf 1302559) (lf 855787295844221098) (lf 17114587295) (lf 2105473)) (node (lf 1026919682631073957) (lf 125907840311491) (lf 131407143526567) (lf 3178801)) (node (lf 90673421238059478307651620) (lf 16040714443) (lf 139104127639757) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1728659) (lf 17114718443)) (node (node (lf 819742003801809042) (lf 119860995244116) (lf 819742003801809042) (lf 819742003801809042)) (lf 9076653869361651826838) (lf 68725718556749) (lf 8523849851)) (node (lf 1297054836638056472) (lf 139100905971869) (lf 7181492323) (lf 3326211)) (node (lf 1035927981128999074) (lf 58829979639883) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 1695919) (lf 119858042454056) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 135254830104774) (lf 17248936173)) (node (node (lf 50031738707987) (lf 126458870415456) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 139103322218653) (lf 14020088513050138345532)) (node (lf 15235080355) (lf 105015911309471) (lf 1876069) (lf 3293455)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 109412288176133265261609034) (lf 3514795))) (node (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 1794139) (lf 1153051262549885104)) (node (node (lf 6241361941) (lf 139653681234026) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 123710025195679) (lf 141304358953151)) (node (lf 125905424130211) (lf 13356277955) (lf 1062977070778040484) (lf 3227941)) (node (lf 837765199746654370) (lf 5302214727) (lf 59930565189709) (lf 3342701))) (node (node (node (lf 117110136316053) (lf 123157785346106) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 120410684874907) (lf 17114783975)) (node (lf 6375596059) (lf 855786745484361882) (lf 106390194929471084095471648) (lf 70926889590881)) (node (lf 56628003282983) (lf 125358017388738) (lf 8781695141208057757862) (lf 3391797)) (node (lf 15906218155) (lf 8781650092566125297862) (lf 15906676909) (lf 3187075)))) (node (node (node (node (lf 2751668233) (lf 123155503644696) (lf 2751668233) (lf 2751668233)) (lf 12819243183) (lf 51132995624981) (lf 16040911055)) (node (node (lf 88520954929301) (lf 128657088397396) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 123709890977997) (lf 8523833451)) (node (lf 123156108132508) (lf 1135011022429847708) (lf 7181459491) (lf 3547567)) (node (lf 89464347826477860678582308) (lf 120410416455883) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 1812111379) (lf 128654135607336) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 135254830006422) (lf 17248936145)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 9298167940976811278492) (lf 140754468831420)) (node (lf 24741763391523) (lf 140200551833775) (lf 13134550210374361710628) (lf 3227925)) (node (lf 10994520702001000833058) (lf 14027432139) (lf 130307900137643) (lf 3424613))) (node (node (node (lf 29139004497941) (lf 1490998) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834789) (lf 104576584825608357357961290) (lf 1666398938913718322)) (node (lf 12684861595) (lf 105016045559979) (lf 140202833862863) (lf 140204310388927)) (node (lf 99517413531813) (lf 14161600707) (lf 1892455) (lf 3375401)) (node (lf 3288703019) (lf 7449731143) (lf 68726792429645) (lf 3359091))) (node (node (node (lf 954862087519248530) (lf 136351925076026) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835947542) (lf 999920078253801626) (lf 16577781943)) (node (lf 86441664369572614550798358) (lf 68723570860085) (lf 141302345474209) (lf 17249067233)) (node (lf 96218610196643) (lf 1630279) (lf 1908841) (lf 3359031)) (node (lf 12684992677) (lf 123159329751244) (lf 139104127590573) (lf 3416479)))) (node (node (node (node (lf 1417373) (lf 136349643374616) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 120960574963908) (lf 140203773485287)) (node (node (lf 720660063086346376) (lf 123159932829786) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136281) (lf 139103053766869) (lf 8255266875)) (node (lf 6644129827) (lf 34638576148511) (lf 15369789635) (lf 3244301)) (node (lf 97318121824421) (lf 120410416439491) (lf 16712016041) (lf 3440987))) (node (node (node (lf 5570256915) (lf 100067638165556) (lf 5570256915) (lf 5570256915)) (lf 3959873587) (lf 6510256153) (lf 17248886993)) (node (node (lf 120409073901723) (lf 138553766936676) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740264) (lf 69825498701903) (lf 2089087)) (node (lf 29140078370853) (lf 1144019321196298398) (lf 128108474425509) (lf 3162395)) (node (lf 129204361732267) (lf 14027432133) (lf 129207851638955) (lf 3359079))) (node (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 11363446580124630417428) (lf 104576584825607806998102042) (lf 1859795)) (node (lf 14832378013) (lf 105015911276715) (lf 14967070879) (lf 1153061708850118846)) (node (lf 810742502202319010) (lf 1613893) (lf 13208364209916567142438) (lf 3162411)) (node (lf 3288703013) (lf 14966989007) (lf 16980484331) (lf 3539315))) (node (node (node (lf 100615582834835) (lf 1785946) (lf 100615582834835) (lf 100615582834835)) (lf 135802505339063) (lf 53332555817045) (lf 141303956300009)) (node (lf 14966595743) (lf 68723570810909) (lf 9445746397716005126304) (lf 1157564759124410592)) (node (lf 127005338443943) (lf 127007486173379) (lf 8121032807) (lf 3522871)) (node (lf 1433647) (lf 6107586627) (lf 61030076833871) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (lf 4228243499) (lf 14295916691) (lf 69826438291503)) (node (node (lf 10671546515) (lf 2031736) (lf 10671546515) (lf 10671546515)) (lf 9076653869361651925158) (lf 68725987057749) (lf 140754200477880)) (node (lf 14966579351) (lf 139100906021037) (lf 7181475939) (lf 3227907)) (node (lf 127005875364007) (lf 4765294601) (lf 7047258153) (lf 3162431))) (node (node (node (lf 148439304618014) (lf 102265856147496) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 14967005335) (lf 140203773452463)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 139103322218709) (lf 14020102025499227553884)) (node (lf 15235063971) (lf 69823216672799) (lf 15772442819) (lf 3211535)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 59930565173323) (lf 3318163))) (node (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 794649) (lf 1071986469257216176)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 15101321435) (lf 14093889002893577273406)) (node (lf 10773348927599370608674) (lf 5033730115) (lf 128108474179749) (lf 3211553)) (node (lf 129204361715875) (lf 15906611405) (lf 1071985919098699946) (lf 3359083))) (node (node (node (lf 117110136283283) (lf 1523770) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 121510733373595) (lf 16712130791)) (node (lf 4228128799) (lf 855787295844221082) (lf 9371954918371161129118) (lf 70927023841401)) (node (lf 1368103) (lf 125908377182403) (lf 131407143297191) (lf 3211569)) (node (lf 11879686315) (lf 14966972615) (lf 139104127639725) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 14698569923) (lf 16040943823)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 9076653868811560468630) (lf 68725718556701) (lf 8389615723)) (node (lf 123705863954589) (lf 851282596235411612) (lf 6913024067) (lf 3350935)) (node (lf 1035927981531660455) (lf 58829979607107) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 13825851550) (lf 123156577386536) (lf 13825851550) (lf 13825851550)) (lf 11879702697) (lf 122059885166742) (lf 17248936169)) (node (node (lf 10404368998033204142098) (lf 128657893703776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 139103053717709) (lf 141304224522429)) (node (lf 12013887651) (lf 140200551866551) (lf 59930162520101) (lf 3326223)) (node (lf 1400875) (lf 7315497035) (lf 109412288176133265261609002) (lf 3260771))) (node (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 52233044189211) (lf 811091)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (lf 94905178115550791936065562) (lf 15101321423) (lf 141304358887647)) (node (lf 99517413499043) (lf 13624713411) (lf 1044961022799544484) (lf 3309861)) (node (lf 1053937981860438178) (lf 6375989323) (lf 59930565189677) (lf 3285391))) (node (node (node (lf 117110136348821) (lf 125356808634426) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 999920078253867210) (lf 2089207)) (node (lf 4228112407) (lf 1548349) (lf 123710025212113) (lf 17249067261)) (node (lf 56628540153895) (lf 125358554259650) (lf 9076843046387410583718) (lf 3424565)) (node (lf 11879686309) (lf 14027448525) (lf 16980484301) (lf 3219847)))) (node (node (node (node (lf 1245321) (lf 125354526933016) (lf 1245321) (lf 1245321)) (lf 16040468655) (lf 6241820693) (lf 16040911023)) (node (node (lf 101715094462613) (lf 136353669906516) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 139103322218715) (lf 8523833435)) (node (lf 2885984291) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 89464347826474012186542088) (lf 120410282221763) (lf 16712016101) (lf 3424597))) (node (node (node (lf 5570207763) (lf 136350717116456) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 1108007568218308758) (lf 17248919785)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 9298167940976408625308) (lf 140754468700348)) (node (lf 29139809902627) (lf 140200551833759) (lf 13134568226422339960868) (lf 3277077)) (node (lf 10994736874783114616866) (lf 13758980293) (lf 131407411962059) (lf 3457381))) (node (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 104576584825608357357961242) (lf 2023651)) (node (lf 14832345243) (lf 105016045559963) (lf 140202833862815) (lf 140204310257855)) (node (lf 125905692598437) (lf 15235342531) (lf 13208364209916567371846) (lf 3408169)) (node (lf 3020251173) (lf 7449862223) (lf 68726792429613) (lf 3391859))) (node (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 990912328639266970) (lf 2023607)) (node (lf 10805829787) (lf 68723570860077) (lf 1153045214564942032) (lf 17249050873)) (node (lf 100616656707747) (lf 6912794691) (lf 66527500755045) (lf 3408183)) (node (lf 15906218149) (lf 1728595) (lf 9298226494919463764140) (lf 3441021)))) (node (node (node (node (lf 1679517) (lf 138548666662936) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 990909030104334484) (lf 131407411994799)) (node (node (lf 828750302635278484) (lf 125358956118106) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339638497305) (lf 121510733455517) (lf 8255135803)) (node (lf 87650737709102135901454371) (lf 69823216705591) (lf 15369789603) (lf 3260685)) (node (lf 128104447402149) (lf 129206509461699) (lf 1117020816129425576) (lf 3178845))) (node (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 991317) (lf 17248886961)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740248) (lf 69825498701855) (lf 70927023726655)) (node (lf 55528357437477) (lf 1144019321196232862) (lf 130307497681093) (lf 3195163)) (node (lf 102815948431523) (lf 14832771277) (lf 1071986469458690250) (lf 3408231))) (node (node (node (lf 99516071190675) (lf 128655075131446) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 122610379350227) (lf 1859763)) (node (lf 12684861589) (lf 105015911276699) (lf 140202699612367) (lf 1153061708849987774)) (node (lf 1026915284316102818) (lf 6778626117) (lf 128108608643271) (lf 3195179)) (node (lf 4094042157) (lf 16040730831) (lf 15906726093) (lf 3252619))) (node (node (node (lf 10268893331) (lf 1835104) (lf 10268893331) (lf 10268893331)) (lf 105015642841239) (lf 68725987057755) (lf 136905775456441)) (node (lf 10671579287) (lf 11658900734477227884572) (lf 1153045214564843680) (lf 3162371)) (node (lf 127005875314855) (lf 15503777987) (lf 66527500754985) (lf 3359035)) (node (lf 3288719403) (lf 6107586579) (lf 61030076833839) (lf 3408255))))) (node (node (node (node (node (lf 548899) (lf 92369177608216) (lf 548899) (lf 548899)) (lf 7449468971) (lf 1794259) (lf 13503516619794991923246)) (node (node (lf 12282159251) (lf 2064508) (lf 12282159251) (lf 12282159251)) (lf 9076653869361651925142) (lf 68725987057741) (lf 136905708339384)) (node (lf 14966841503) (lf 139100906021021) (lf 6778806339) (lf 3260675)) (node (lf 819750800968704162) (lf 1663051) (lf 8121032745) (lf 3277119))) (node (node (node (lf 1433759) (lf 1376296) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 14966907031) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 139652607492186) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 123709890928797) (lf 14020102025499227553852)) (node (lf 11476983971) (lf 11732412989545260630046) (lf 15772442787) (lf 3244303)) (node (lf 8560081976655523119240) (lf 5436448843) (lf 59930565173291) (lf 3342687))) (node (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 8120967193) (lf 1153052362329948336)) (node (node (lf 6241361947) (lf 136355146301546) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 123710025195727) (lf 14093884496544365527102)) (node (lf 95119098552483) (lf 5570601027) (lf 130307497435301) (lf 3359011)) (node (lf 129205167055019) (lf 8707854109071898132676) (lf 1941613) (lf 3391851))) (node (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 122610245066955) (lf 2040055)) (node (lf 2080595991) (lf 855787295844155546) (lf 1843297) (lf 70927023841377)) (node (lf 30239321546787) (lf 125908377247941) (lf 9076870068535266394310) (lf 3309873)) (node (lf 11611234469) (lf 16040714439) (lf 16980484325) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 14698569875) (lf 16040943791)) (node (node (lf 3825410069) (lf 125358553464916) (lf 3825410069) (lf 3825410069)) (lf 1515577) (lf 105180088500219139439820828) (lf 8389615707)) (node (lf 123705863954585) (lf 1135011022429913260) (lf 6913024035) (lf 3449251)) (node (lf 1035927981531652258) (lf 12175256455500821782594) (lf 16712016103) (lf 3195211))) (node (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 135254830104726) (lf 16040927441)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 139103053717661) (lf 139104127525053)) (node (lf 8338730055520019054755) (lf 140200551866543) (lf 13134568226422340206660) (lf 3178773)) (node (lf 58827831877675) (lf 6241755205) (lf 109412288176132714901618730) (lf 3375461))) (node (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 51133398278171) (lf 811059)) (node (node (lf 10805813403) (lf 139654620758136) (lf 10805813403) (lf 10805813403)) (lf 94905178124557991190806554) (lf 17114603743) (lf 141304358887615)) (node (lf 125905692565667) (lf 15235326147) (lf 1062975421309026468) (lf 3227943)) (node (lf 1053944578930204834) (lf 7449731147) (lf 68726792478797) (lf 3309935))) (node (node (node (lf 810733705035423890) (lf 126456320278586) (lf 810733705035423890) (lf 810733705035423890)) (lf 1499191) (lf 8191345281055680184474) (lf 17114783927)) (node (lf 6375596055) (lf 33539064504365) (lf 141302345490653) (lf 17249067257)) (node (lf 10846928735012546469922) (lf 1026937276964839618) (lf 9076870068535266164902) (lf 3473717)) (node (lf 12685025453) (lf 15101206735) (lf 16980484269) (lf 3375485)))) (node (node (node (node (lf 1376393) (lf 126454038577176) (lf 1376393) (lf 1376393)) (lf 11745452199) (lf 12544200348022960848916) (lf 17114718415)) (node (node (lf 101715631349911) (lf 138552693194836) (lf 101715631349911) (lf 101715631349911)) (lf 31339772715033) (lf 123709890977949) (lf 8523833403)) (node (lf 6644080675) (lf 1564735) (lf 15504023779) (lf 3178765)) (node (lf 89464347826477860678582280) (lf 129206375243971) (lf 15638241449) (lf 3359067))) (node (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 794709) (lf 15906709713)) (node (node (lf 102815008776339) (lf 128658162139236) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 1826911) (lf 139104060407996)) (node (lf 55528088969251) (lf 860289795624386718) (lf 130307766132963) (lf 3227927)) (node (lf 10994736881380318609451) (lf 14832738507) (lf 131407411962027) (lf 3506533))) (node (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 104576584825608357357895706) (lf 2023635)) (node (lf 10805813397) (lf 103916399648923) (lf 14967070927) (lf 140203773386943)) (node (lf 125906229469349) (lf 15235375299) (lf 13208364209916567371814) (lf 3457321)) (node (lf 4094009387) (lf 14027448523) (lf 13429720636300764741676) (lf 3424627))) (node (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 999919527894007962) (lf 2039929)) (node (lf 10805829783) (lf 68723570860061) (lf 1013431976714698912) (lf 17249050849)) (node (lf 127004935774371) (lf 6912860231) (lf 7047274597) (lf 3424567)) (node (lf 15906349229) (lf 6107603027) (lf 1957999) (lf 3473789)))) (node (node (node (node (lf 1679533) (lf 139648178307096) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 120960574963860) (lf 140203773485263)) (node (node (lf 828746454143238280) (lf 126458467762266) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279119913) (lf 139103053766861) (lf 2072701)) (node (lf 11208532131) (lf 69823216705583) (lf 15772475619) (lf 3293453)) (node (lf 101716705222823) (lf 129207314800843) (lf 1925227) (lf 3277149))) (node (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 696345) (lf 15638077617)) (node (node (lf 837756402579759250) (lf 128658296356966) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628641944) (lf 69825364451407) (lf 69826438225983)) (node (lf 55528894308389) (lf 1144019320927797406) (lf 125909316706469) (lf 3244315)) (node (lf 129204227498147) (lf 15906513101) (lf 1071986469458690218) (lf 3424615))) (node (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608667668) (lf 122610379350219) (lf 1728691)) (node (lf 14832345237) (lf 105015911211163) (lf 140202699612319) (lf 1153061708313116862)) (node (lf 1026919682362613922) (lf 6778691653) (lf 128108608643239) (lf 3309867)) (node (lf 4094009381) (lf 13893198023) (lf 15906726061) (lf 3375481))) (node (node (node (lf 100615985504407) (lf 1867876) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 68725718605909) (lf 141303956185273)) (node (lf 12819095707) (lf 103916399665325) (lf 1153045214430625952) (lf 3187075)) (node (lf 100617059360931) (lf 15503843527) (lf 7047274537) (lf 3391803)) (node (lf 4228259887) (lf 1745107) (lf 69826438324303) (lf 3441023))))) (node (node (node (node (node (lf 141841429446674) (lf 98966247473176) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 1728707) (lf 16040943847)) (node (node (lf 12282224791) (lf 2080894) (lf 12282224791) (lf 12282224791)) (lf 9076626847213796245654) (lf 68725987057693) (lf 140754200363192)) (node (lf 53328528793625) (lf 139100905971885) (lf 6778806307) (lf 3293443)) (node (lf 1035923583082487970) (lf 58829979623499) (lf 15638257893) (lf 3350935))) (node (node (node (lf 1695903) (lf 116559507521576) (lf 1695903) (lf 1695903)) (lf 167129056133164) (lf 16577716375) (lf 16040960233)) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 139103322218701) (lf 14020102025499227422780)) (node (lf 12013854883) (lf 105015911309487) (lf 8634112179769926238370) (lf 3260687)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 61030076801067) (lf 3490145))) (node (node (node (lf 14161240211) (lf 128654940913716) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 991257) (lf 1153052362061512880)) (node (node (lf 4093878293) (lf 138554169589866) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 140202833862875) (lf 141304358953183)) (node (lf 99517145063587) (lf 6644392003) (lf 1062977070778040516) (lf 3178789)) (node (lf 129205167022243) (lf 5436465227) (lf 68726792478821) (lf 3309933))) (node (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 828761849185206420) (lf 122610245001371) (lf 16712130743)) (node (lf 4228112411) (lf 846779546229620890) (lf 6510338141) (lf 70927023808609)) (node (lf 56627600613411) (lf 116561924366530) (lf 9076870068535266394278) (lf 3375413)) (node (lf 12684992683) (lf 16040845519) (lf 15906676941) (lf 3539321)))) (node (node (node (node (lf 13020446866) (lf 116558433779736) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 1744981) (lf 17114718439)) (node (node (lf 84626873552489231146975240) (lf 126458065109076) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772813353) (lf 123709890978005) (lf 8389615675)) (node (lf 88521290514584) (lf 1135011022429913244) (lf 7181459523) (lf 3482023)) (node (lf 1384489) (lf 12175328513094859710530) (lf 15638257833) (lf 3293515))) (node (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 97318457409704) (lf 135254024700054) (lf 16040927409)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 8265136760400524181660) (lf 140754468831452)) (node (lf 1351717) (lf 140200551866527) (lf 13134568226422340206628) (lf 3195157)) (node (lf 58827831861283) (lf 7315628109) (lf 131407546245291) (lf 3391845))) (node (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 52232909905947) (lf 679987)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 15101321375) (lf 141304358756543)) (node (lf 125906229436579) (lf 13624729795) (lf 1062977070777794724) (lf 3309863)) (node (lf 1417261) (lf 6375989319) (lf 68726792478765) (lf 3482023))) (node (node (node (lf 954848893111279762) (lf 128655343566906) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437260579666835947558) (lf 999920078253867162) (lf 2023655)) (node (lf 6375858207) (lf 33539064504349) (lf 141302345490641) (lf 141304358969569)) (node (lf 10847144912193109418018) (lf 125358554316997) (lf 9076870067985174806694) (lf 3522869)) (node (lf 15906250925) (lf 15101206733) (lf 139104127590605) (lf 3391869)))) (node (node (node (node (lf 147339658756124) (lf 128653061865496) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 121510330671253) (lf 17114718383)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 121510733455565) (lf 8255266907)) (node (lf 2886000675) (lf 34638576148527) (lf 15772459235) (lf 3195149)) (node (lf 89464347826477860678565896) (lf 129207314784459) (lf 136904835899561) (lf 3391835))) (node (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 8120967253) (lf 17248919761)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (lf 833265998702641304) (lf 69825498701915) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 1144019321196298414) (lf 128108474425541) (lf 3490073)) (node (lf 102816082665643) (lf 15906480331) (lf 131407411765419) (lf 3539301))) (node (node (node (lf 10182981046451145187346) (lf 125356540198966) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608782356) (lf 104576584816600607743361050) (lf 2023603)) (node (lf 12684894365) (lf 103916399583387) (lf 17114587355) (lf 1153061708850118878)) (node (lf 125906229502117) (lf 8338874188302428700867) (lf 13208337187768711561254) (lf 3522857)) (node (lf 7315234859) (lf 14027448519) (lf 15906726117) (lf 3473779))) (node (node (node (lf 1252017190694215698) (lf 1736788) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 105015777091751) (lf 1810525) (lf 1693423836756508728)) (node (lf 12819112095) (lf 68723570810925) (lf 1153045214564941984) (lf 17249018081)) (node (lf 100617059377319) (lf 13893165251) (lf 57731273498665) (lf 3473719)) (node (lf 8707709976289488486564) (lf 5704933443) (lf 69826438324327) (lf 3359103)))) (node (node (node (node (lf 13691617436) (lf 98967321215016) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 117112082825364) (lf 140203773485231)) (node (node (lf 828750302635278472) (lf 128657491050586) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279119897) (lf 139103053766813) (lf 70926889492541)) (node (lf 11476967587) (lf 69823216705567) (lf 15504007363) (lf 3326221)) (node (lf 128105521160359) (lf 129207314768067) (lf 61030211084387) (lf 3342685))) (node (node (node (lf 12013707411) (lf 116560312827956) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 8120868889) (lf 1153052362330144976)) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 69825364451359) (lf 14093889002893577404510)) (node (lf 55528894341157) (lf 9371806279240076607646) (lf 130307766132933) (lf 3277083)) (node (lf 129205167038635) (lf 14832738501) (lf 1071986469458493610) (lf 3457383))) (node (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 99517816152213) (lf 122610379350171) (lf 135255098540210)) (node (lf 14832607389) (lf 102816351084699) (lf 17114587343) (lf 1148553160883421374)) (node (lf 1026919682631049378) (lf 117111747289283) (lf 131407277777095) (lf 3522861)) (node (lf 7315234853) (lf 14966972619) (lf 139104127639781) (lf 3408249))) (node (node (node (lf 10671562903) (lf 1884262) (lf 10671562903) (lf 10671562903)) (lf 135802505322663) (lf 68725718605901) (lf 140754200477928)) (node (lf 14966579355) (lf 103916399665309) (lf 1859683) (lf 3195139)) (node (lf 127005338427555) (lf 126457663250626) (lf 8121032805) (lf 3440955)) (node (lf 7449485359) (lf 14698586323) (lf 69826438324271) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p2448801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a643e8a6f0fae20a41478850905329b4501888e8faf29bc41488310fae209a4a5c3fd08391f5e1ae894b0a5a1ecc3eb4a798c6a0fc41dd86ae94ef189c33f4a73805624ac5394a7580560ccc539c4e10db529b609e8a6d142529c6080843294df140428188bc8e431fa43904a6d92de0952535c34b074529a606d88e894c723ec3598a6311d2299e1fe8a6581b61072531c8e7107d2986119825494bf24741374a5d8d16171c3514a5b8d121a8a52cc6070ac91e4e3f1879294a3090c32f47b18fc61ec23ffca510ffd295e15b868494ab164c3424a538a1217dc50547798f121de2528c91b0aa5293e34886c0949b16e41744a4b808a02f2524c23b0cbd1fbe3f887ee948f183c33486d6948b25ac35f4a2b945610b2521ca070d7d29060ba8566947f263c33b4a3d862a0a0a51dc23d139928e62c485668fdf1fbc3514a3792d619da51ac66b085128ce1fe8428946319ac36b4a2f8a0614ba392c72500451ea62c385468f4f1ea43d349f9801602ec4fc4a2d8cd6197a515c07304e1157e2a3855f06ad28a6335842c944f19ac36f4a258d1e0bc435349338ca2064c49987d0944719943414a21847a0b8a50fc069014128764e886a69437274435f4a1981020ab404f4a158a12154a3dcc04b14291dc63b887b904de155418a85f50db1285e0408958942b0d6420f4a13827a25323c2c7850ee1284614686828b6b16d41744a0f8cca19fa506c5c50a59282e0b5855494131ff43bac7e30ee9281e3fe8a058fc61ef2501c13d04aa25bc4a74a018a3a16ea4ffc2b301411e0633387809243248429749fd830215ba4fdc4930d6527e61d1847492cb19ac4b245278a4e197a4fbc5f70aa5237646e87b093eb17dc2aa435b86b614b24f9c68b0b8e1a9237fc7eb0dfd1c5e38b80228b5b16b42d583ab071927c633984328e2b1c5400b47cd8afe1bf61ae852c8df71bf437d460580a6095a1c5c0230c0a1ca43d187cc835b06b40d7845308a20294054838b070e23c23c5c7e90f150c3e1a583b306d90c361878019061927be1ff846e8fef1acc35884ad11d11c4e34486a70fda1c4c3fb88e293db010c04441a982f606a24f5c3bd0772151a4f4c61302fe159a4eec37d13b9279e1df836693cb00341bd85650ad6184c0c249e3877e0db2485c5150a9515d62ba8583105d1dbe24f890a8e231dbc388867693c305cc14349df8cba0a124eec6110ac9276e2c7856693b3060414349d783e2007a4eac2b30d05274e146868693a325a43f649cf8c1224da3c2c7f90f591c9e01183250e4e1f2c3c248e786120c1c47349cd8a2e197a395c1550b2a145c2eb85488e231c443f3470b80461c2c39549cb85e20b224e4c65b0b79271e05d8474938b0d241bf49c38c021afa4e0c23104b126fe1538684937b0c0435a49bb81760ba24dcc5e7003d1d5e3888756930f19944c349b792d21eb24dac2ab1367166434248e98bd623a24d8c8dd0ed526be2808552935b14042ab49ab82f6159a4d4c4df134f188436b49778db225dc36d49a5843600aa3c0c2a70d050bee3c082fa8ed31fc43b447af8fe21eba3a8c8eb0ea11cde3d487368fc319944a4470d8e1a1f8239cc7e90e71268e36183d30d811c8e01180ab0e461cee3f5873a9343246c2ab499f8c2a0fb4322499d8b2619fa4cdc365003d1d56333823b054e0a12387c70f0ea926661af8418932f17c400f49818cd626024cac60f0db1264e1bd843293231a9c4c7c7df131b1fc43f7498b8dee1a0a4c4c6650dde133427d842d0862101c1eb837e930f163433f498591d61d9a4b8c59912e1260e25a842c93030ff4266842c92ff1364219497b87fe25ea4bec39f08e925ee247846e92f31c443b7497789c225d630b802a92e71f7c3f8876904b125c6158868492df1ecc3b6496d8cca255a4b5c7dd12d31fe43fb496792a21f724b2c4d70865258e23d86a692c30dd42a9474d8fb61d324afc2c70ef71c4c3bd495d8bbe1ac24adc5090ca125661fe842e923f247c3b449578dee19fa4aac23305e209524a9c6e30ced25463fc87b8929f0d74298494d8a0214ba4a5c69707ea1942498c3b5126125261fe842c928f07ec0d849458a9615241e085e9003d250e2a5854907820d9a49cc3e5127125060e385c2927f181c2e1493d8cc6197a49dc6e30d8116a628185c70b511f0e3fc87c29273087c01549378cc21bb436b493592561b7a499c7f90ea124c61db86ae925f197416a846e925b06dc172492b865e0cb401549298bda1ac2493c51b0cbd249637589238c2a1b5a490c7af123f1fc43ef491d8eee246e3e787be91c323840034919825e153248bc66b065e138436f491581be0b8a489c0bb08dd1ece38787b2922305ac137490f8a9a151c2cb8158921b1034205800e9217127400f4909860a1782483c305120b0c0c00f490384922406125800e91ff16f42e181f5076e007a47ec6eb0d6123ee37586ae91f30e5c00f48f78c3e187401547178e461c0600b87010e2d1bee37d800691eb148c1cf85c091e7148c292800e91e3001c00b86fb0fd21c52477c26f11db1f74475c7f90ee123a62f6801e91cf17ac00f45e18bc6178400f48e5873a136c23548e386361b02470c0230dfe1fac39148df8e46008a46ec70d0fe5236e1a6834b0b7523660ba856a91af020421748d582f615aa469c069083d234642882931079) (q (ReplayFast.packedGroup 6 0x14242fb875f0ff61afa592c40106c60d5a591c5870ac92c8628a85468b9314bc46f85c90e012c7e18f831d0e2d2c763338683055a203258dc667055a1a0a478c0a911e12c663988718962f16343404b158bb21aba589c77904dd2c46119875e961f1a5434d88a4961b1cd43924b0b95aa1d7c3fd4b09904a0a7441e4b07960e0a5c14e8838960f207c1498820960b2b8434a869310cd2c0e11c826e960306e42df4aff883e0d242174afd89be2bee270802a94f7071c53d480995f62084150880895f70a6414b880495f3216c2e3885695ef11044154af5854200440cb4af39372007c1b2854c95e3086410e812c95df05fc2b74aed838e2acc2de4aeb956616ea574c02907be170c3ca81c895cf1a3c345886e95cb1a34345889e93eb14244fa4ae195c2218a571c31b10a12b8656a885095bb2b7446485c711752b7e07f80bc95bb232456b88ba95b729bc56cc5c70a592b5e281852c95ab0c6c3614ad38a4a2b4611f865e959f18ac31985ba959b1a3c344887494db1004291865e935726ac4f2c441088e20424d5c8ad088620624a6c51f0ac91fe611f865f0246098a3f8c8a7088a204a3f5c7e9096210623f4c41f01ba10623f1c2410806197a3edc08505091f66346868f10cd1f5600d80bc8fa316f42a6878f823e1e3a3e5c13d12a91eae42b82ad10251e8e133826503e2056a3cbc3ff073e0e5c22e836908311e562dd81e90b851e3e0f28158827704ec4a6478d8aee29b23c4c51f13c91e1e33889aa802f1e1c00b40078f0e001a011c7a300451c1e3d187068f071e8c3c745138f96144a384c7cb0e111c163e587048e071f6c38147498fb61d2239ac7db0e691cc63ed87308efb1fac3c6475b8fd61d6a397c7eb0e5d1dc63f487828eb31fa43ac471f8fc61c7a3afc7f10ee11d163f887968e831fc43be471b8ff21c6a08dc7f902351ca63fc879483c31e240f046518fb2194238fc7d50ca11c6e3e886508a271eac28941e18ebe078208dc745023503c63a080f080471ca401140178e3e005a38cc719002d1c2638d8016800f1c2400347078e0e001a382c705000d1c0e3818006928314944a041ad8d3206b22afc51f0abd27e620689f8932b19a44ca49ab848a26aa53cc67114f1284e2bb8a1293d314844f4493f8a3a24fa471c69511c524ee344893a8b531a2c2d443378cca0cda4a3c1d1128d29ae1d98a6a9597165c3424ac981be12cc563c01d06252b161ce846a95870e742e04ac18b321a1a4adc37d0add1f4e3f887d312b52afe223880e87b719041ed8648957b11044454abb880a10a24eec66f13b91dae3f1876a957319bc32f47c58fe21f1255bc1b704412ad607f82e29567176c2ee801e956306fc17047218e42008a557c1e903952ab633584cd0db52aae2438aa985f21a9a553c20b041209ba552c4bb0d852a8e02882f904ad2a8606482568e3b005c3d1871c953f11ec4444a9d8d121a9254dc4c308511bfe37f8006939327241704a99838a0b8254bc04b04ad2a56093812505c12a4e346847b0d452a460f282e0951f17dc35f442b8caa10aa546c6650d092a2e26b86de950b101432f4a8187360d5a53dc2e905c2034447f49b98bd226e253cc17b05051ef63f187bd0aa9299e11c831b0591298e471885093570604145494987fe126435989ef067311ac0fa80d11262007a19bc101020a2522144c339004a0cda140c2890cae0a024bbc67113551f5e10c81ca8f9f247c12a47bf895a12ac00f44a7894e12a400f46fd8036007418546ad820a0cea313c26704c6036c03743bd877a0fc22f5c6ed141d0e0633286ad0dda25dc33286ad0dda2a1430b8211146213342f58599150a084430b86ed1462133433286ad0bd629e4322862715020e0442288a911d20c243fb8435111d0e0637686650d5a189c542861704220cc451884cd0bd629e432283811072215447483090fee10d442943818dda1994356862712562a1430b8211146213342f58a790c8a0e04434883b11d20c243fb843510c90e0637686650d5a2a0453d8a850c2e084451884cd0bd62a2453c864504720e0437e47718fa6194237ec5d90b8a1f5c47487f701be299a1c0c6ed0cca28440b58a81150a084430b86ed1462133433286ad0bd629e432285d914de17142b88331004a0c54313826f0ee21ddc3fc87cf0f5a1efc2ab86fd14c6171447480df06e215c433286b30fee037441f83810a6604bc1358269056619744f6842e9513164c43e4a858cca1ab4540802b09c20404542840706fe10c2543c1490a912a1633284e11507040421647d78aea1f5a53dc6650d5a1bb426b84050db61b5c4e78617005603f4080846f08ea10cc24e8a7a95031bb44c346278cca1ab4376862714ff29cc53ec617065a1b62356c4df1249189e37686ad11fa199433f8627146213343fb8a7790ee262621a887a8d5b1ab430b86150c121bb43328a771312135c202849d0db600ac07e810108ea10cc53dc34f0745262653b80df0dda1ab430a86170c1e29ec00e86650056138436d80f7020226244a484ae94f729dc06f824f0615153e2c9854e94ef199437686ad14ee23ea356c6ed0cca1ab433f45eb8c82191c2f583f08d5b1bb433286d91462137c27084cd09ae15c42c685930b3229e43568829866200aa356c2eb066a084432285c50d5a1764534894b1052280e1198231109d) (ReplayFast.packedGroup 6 0x168a102c4b9097608cc1788a250d4a12144af87010e3a237c3e382050d821ff43fd876b0e822cac164420584660bc42ff8205058e17543bf876b0f95257e119895e96332c6402b4b558ce602041428959048a091c20c8349001d143e59b84430a1d2d3e2d281b2969319cc5a44b4d91262d1e1ff841c96670d8c20c4b2b8466089412b870900621cfc055495f844a075c4af8766964f16144a945a78b4e06ca02ac05504b526763338405168d143e58e8ae2878f0a7411982f10fbe1f744c687690e822894352834714c2267412b83af0266013c20887150e321c0c38d87390eb2143c05581b305950396202873a800f0afc00380e510962c9c1e3883e964f10d44204b0d8d661ac42f8876e81cb039443d49838e161e9426040e581ca2212391c7730ff609c4361807313050396391800701ca1a5444340e581ca221a35ec71b0f5a14ba104c37d005507fe0ff82090321039607286bc941309c45538b0d00ed1cee3398b468d7b10dc44140e5904a0394185c28f05362cc2072c8250e76039450484b50d7a2d54185449f880a11ba185c2bf0bea08cc35886af05d61bf424f8a6106161d9c0f681e70ef60b240518b2710fa1904322858d07e20f5423a85bf07e629bc38d4a09904a039450488e9093e2cac597c5e510f92cae35982eb104a1714119878d169d282615f86b105d629843b3896916562b82072c0e5027a282425a8b55027a17d415f86b10d5e127c18581ed10fa2c9e2c9864094130afc570866715121a0415683f788722032072c3f7063e03921fbca09096a12e41fb4a09827a21f42f2813d10fa04bc1198b2f10a22d3450485490a2a21fa39dc73b16661ff43b58b268e771cec599ca63165710e458e473b904a2cac25c84bb096a0fde3fe876b133a1fec3a08139026608cc2248b33063a1c9446f840506722c1435882eb04ae013c39d83f70e052cce5998b55960a2d4e202833896671ff43b5899d0ff61d043ba823308921ac417582570592013c02980ab0e7a1cd403b827116632c744284b2794c20bac59340e5827a21f42f287fb0e821ff43ba82330d622cbc1758851059203941384b2f8ffa1dac35882eb04ae014c58e4b2b904a1afc3fe876b04662c9c1758a6104ae04f4029866516a52c9e3598b050d610fde1fb850f0e3d2c3e29281bd0b792c1624f88e8933b08cc177805504ad030e12b80c30591252600881948e771cec3ad81b3059600c405548038bea17dc40188c100c214542c386710ace152c0c0893186c6003a401c5f7118226e4400c5150b0e15222e4c5030bfe17223d5c29d11051c4609e85810e222982299c13d0a651e9e3fe876b04ae1d0e025841c8e47001c442838910ed168e102872286731acc357833908dd14460188b2a89d317843584389857e126435983890d5d12be1ef8a6a878f126435986af03ea0ffc4a483a501b6007c4988473007a2b7a1d2c3ff093210721c4c1f51296036c18540078f56001c4208435107d0786456843b1115001e43d88870f5620940f08006868f0a74112c2331665078621b8876835b091c32f4007910a2c3c0038b5711060afc43b843902132c74582400790021e9c3fd87450ffa08cc15f899d112622841fa8479096e1c7c21c845308a213fc05280a9014e0e1400388b70212231459785df0d621abc2e080df03ce086425781c9077e047c2a64109868e1fec3a28803035a14441c383890b461bfc37d871511be0bb409c822503c1001e1a385030a0e1bfc00387430f22042427483a5078e0e3a4cecb5710f219944ce8b27166210e45a9c67f163a2d365a68a0910a12cc644688910b262cc2593c665046619fc43b83f5164e2d3643e858910fd26763328a11027a19943fe876b14c20bac5a6899d0ae219fa5a6c501086a261c447499d8ffa1ec45a9852e8f5721ec3d5883c8f730fec38147ab910e26745878b4d104a1eac43e8b57027a0a7411985810cee1f7c3b482550fba25a41fe86c305862d54451876904b2012c3a2841d0f7211dc325845296ab04f414e876904aa0bac2c083fd16a912b644086b10d6612b42f04b558ed2096402587af083e0d642998b538b8a1ac23d5cb0f16a6226c45b84b70f552d4e5ab8b5516a52d5e25b887896a72c3c5a988851106140409e823307fa1994341828d0f721d4c3fd86c313860c7c18e8ae3163a220400885d90e42065c35787610f7e073c1134b4d969a209246bc67311ad2d36443899d04660ff42208b4d096a12dc44d88a10a0604f43328a0f08521a0c2b88371051a1ee43dd89f7130e22725a6c441169a2d562b88a0f11052d362208b4d0ff62c3c35f85f716a7220c5a7c98710fd2d365878441169a2d3c1468b519446220a5a7c13d0a0608cc1fe87b8969b22dc3d5c6650d061eac4c388b28f57282422187aa969704f43dcc7af0ed214c43dc825896930ff45a3c08108592d161fc875e968723345a0c441116126764ce887a948b291433b4b3f8e1a2cf24cec99d166d2cf62c28676942f19cc50b4b3b810226aa59cc54b0a8e07cc0ac4b378882220a59ac08105092cce176813904a92676332899c91c30fec1fc80a711c11e2e3c58714965f145c2ef85bb0d5e1ac44988b2e9663145c2ef86af0d62151c1df8b2f81be12ba504cad506360a3c0b58a0916052cb62c98548965702ac02b87310e792ca618d8270964f))) (q (ReplayFast.packedGroup 6 0xeb4351438d87fe1082074c0e90a1d0d0e1a1838c970f1de41394b8589ba11aa552c695063e2a92553c321154e1b025c1c1c50b792e0630885669243160409e89210ced2dfe08280ff05c9141e28285070df52df6013837e96f3028404e80f502212dce07e847496d70f7c2394a2f8cae1a0a07cc0f9022104fe09f8a2e96a701a41324309860e0c2400f49d78d621abc2a480df13ad2d3e1818305169d19463bc8650969f1efc00f83c10d5d2cfe1e0801e967b02cc2394b2f85c6079c17442018402045c0d84aa394420b9c10b8aae94b305542a4496f8f621dac297864d8c9a09523cbc3ff16da123c5ac846f0f2e11ca44dc0f9021d200e19582e08f8f147452c47ab85ee174c352477f8a0e08d43af472f8e0212b2388c0fb0111167e28f8521001d12b61e780ef11bd069e0bd82ab034d0f1e20e841f01be266a177c5810ced089625e89c2800712b400140538c0e159a001c05305e20c7c34a87a709ca1eac441871110fa2c9c2c287df0fba26343b4874112d228943528955044a2a840018b730b8a167c09783c716d60bba2cfc3af0d2a1c743bf87c70d7e167c2ea45c98ce2197a176c42f07c62712029c7a70586221402982ed0b920bac37b8233130e2b8c43f8667163a19fc14d859310fa1e342e286ae85db0bb4029c6f70466261c571887f0cce2c7433f829b00a6164c43e813d06ba09644b7851285db0bb443b46b786ca1ea22e4c4a310ed0b0e16184ad8876220a1c4c6f50d5d0bbe400887e8587220c3d382c310ee0a74177871107120c6c42f84b516920fee223881a85df0bac17743a98fbe19da161c7a7058621dc14e87110f4e22141c4c6f509462cbc35742ef85da2212161c29d167e0b0a176c6f5169d0b0e14e8b3d05d6111c43b86950ffa1afc3cc82c305da0bbc14e82330fbe1da41c484ad15462c7c39783a907f60fe402b8b510dfd12b62fe84ac87131f7c3b487af06360bac43b86950ffa1afc17682ef053a0c7c1198b790d6e17245be83891006217a35bc2eb16a612b6256888487131bd435b83890bca226a5a9c89511121bd42618b52895b1bd42564b7d96f22db44518b7b8dea1aca5bcc4a3091e228a48fc91f04ad2dde08981d303652dd626180e4822b04540a0477f8a1e12f458f45a18d2a1dfc3fe82c70b421b021e3c7df131a289434a82f10d4a0ebc3b4829d15421d04388831f063a2c7c25e83c700052dce23f8481163d2dc6386895296df0d241b44b6d87fe123c20e4b6989420da25b3c4cf099600aa4cbc43b112117be2f7899696a7124c5a94b4f89461aca02ac23305de01523d3c7a710792cde331858d0d09121e24382f50d4d07660ca819303b2089a595c16b16052a2628681670aa9277e20c89b18696257e1d983688f4f001c443479b81460b2a302c3fd0831001e003887a823304645a74007904a001c595451193622892102c29b0c09030e4d88256800f001c1788b370d2a08cc207879b096a12dc25d8a8907fa08144af80c30f4e1fcc3f6876b0ef6095c28882c892bf0a3c4ef42058d2a08cc14d895f096e0812544cae310f2199c1ff8b4914661f844068b67010a0a6c23b849b144a01b43f9841f0ed60d243e58955001e21f4097851b0b2625123cdc2f10d2a08cc2218b690f361b0c3fe87fb0ed6263443c8a2507fe11dc3d3841d051a0a3c025885104b6199c09e8a890d092da6178869504660c7c18e8ae3101a199c15686850ae2164c2c6887d10fe04f42808b6b0e422da43f987b10ed61c7c298825b06b2012c1f9841e96d718041ba87ff13852da61788a2515561a9424285d30e292d9656f8472800f001c5b28b3696cf252c5ac89ee96cb1bcc4424b5b96b611aa5b1c893086a22b25b0c98f144906b620681ac966f2cdc43d4b5f848a2d76292865e8753114c1d484588b9317f42e4480380960964097813d100622e25adc0ff08e52d66067803d00d923b62bd816b0cee23b45814b578bc21ad2550c233154117b62f686b48b9304f42c085c893bf21445a4880c83c32cac0f045a38ce602044ef873a81d308cc12b82c9058e013c07485a28bbf177c35a4aa185de2a825a8c13304b12cae21a887696530bcc35281d7058d2a8e18f831d11bd001e003883c953f08e459444e787620fc2003c007110d04262418a9e800f21ec2738007166e21e423d84b7088628943f68969057e04223f3c3fd083d1e7e040867305091e6e23d84b7144a274436144e789ce221a289c5010aee14c2273c4e710f5143e24687090f39000e1d7823305e212343cd879f0f3a1ce400b822503ae173c3b3897905961f9c05589530002000c01c857b0a261c6a273c9890892001c15f8acd0a1e2a8c273828d1612288c41944e784660bc406184e70d861ff43fd876b131a1d045308257144a0b2416381d3022600c424287190e3a1c243a4875d0e7e050405589f3004206ca273c0c304660bc425d84b909ce1fcc3f6876b0ef625a412b82c9058e1b0401885a295470afc5668aa3051a0a745a84aa390ee0ffc224823305e2030c55187a784660bc4512847709ce1e9c36140c384660bc40614aa38fe61fb43b5877b12d2095c16486c3006212ec055873d0e62081402b44e789ce2892061caab0fe61fb43b5877b0185257e55589b11545081625c84bb04660bc410287f30fda1dac3bd896904ae0b2416386c1009a) (q (ReplayFast.packedGroup 6 0x10ca65dc617194d32e600f8365083132de4c68a92996b31cc20e4cb3829e099a658c6210c4600aa657cafd080e10ca656c32b0dbd319e2648c66864717fc1914cab8dce001a654ca7d0db2329e30a802a886305ec3388286885710ac2184ca58c7618cc0fb4b3f9296181406d8b3e91f323e42374ca387fe27bc47cc46b016623e2558c6651465226e1818ab08533203414c885089fb13f444d84f290cf1a6434b886699431fdc47386b10d5e12ac1844a438bee290c4fa4c9f8dee1e0264ec6b311ce1aba0e1c1c30055326e27a863909ed32661f684f4992f1bac5e644a98dea12a264ac1bb05c1324e30589638c1a00aa479c8f30b76170410c860b00551f6622487d912c5324602e841c8b031604416857b116516062b98581105d2eee17382e101fa2eea477c57b02d623bc33b4c8f8a0215cc2964c8d8936125c00f4c8b80d2035c06c8b530cba10725f5c50317d532260f8815e990f0aa459a4c858de22ab2641c3090d6232060f9826898ff19641e083c3084129660aa8a590a962f5e1e08bd698fb21540b588a898f707c406f831098f307d40f9826a98ef196c32c8653124e14640074c758bc216f261ec671050e15ac61e8566976f034c3ce4ab587a210b41fe840900dd0f4601d808885f7041455a41db851e05ac2bb8501027a14c43d687b712a223ac3ab8979181a155c1378273176e064412a825907a203ac0ed80c70e420bea639c4a1094a007a638c49708e5229663888cf0d1a2292638c6890d26228a0e4c5c10b7608640e44c6f8b7616fc2928c6d842e07225e3cbc7119531ae0b5857d0aad31a61ee834f0741319e1cb801f092a02b42374c65810a0a2a624c6230dbd1e7607d8c488c6f13dc31b84f4891b0354087435b8a0627cc2e38a5d0bfe14bc1ad80cb03ba1c24380879d11be12ec25f848c98c717dc42347598eb21c52630c4d11245317e114864498bb020c0074c5b8202012262cc3d509cd315e3d3883a9437078c11744518306159a1e6c68b143629721c5c9690e521b0c35f845104160f341c54ad98a062b6262ac83b047220e2629c3b507453146435813d1045313e0808334989b11d423580d30179312e00c84b29893010405e4c478db630f436b41098212222c23e8898988b036c1894c4385560ba40928186987f0cc461f4c4189be187436b4c3f8c3e1b6261ec1011271087610e802a9847021c21642c3849e0b0a001c24f0005001e127800695b7167456d413f8b9604fa3edc2470fb515b6067801e8ad315b42b442c38d720b0a192c2f90649000e0c7800296531a3c59440078d72001a490c29d12412bfe2008afe94c71a5453144878d1e121a35bc5e70d6d2d561fe8b54827715dc09d4ae987ce2ba257ac58515e927de28489f68f1319bc3c44c018d1e308a4d4c66b13512f2e3098bca844b1a4c1124aef8a422bba56ac69515a91f6e33987da94cf1a545334bdd8a4a2f72401c243100504660eb8118964b14645924be587ba300229dc53b17c92ef608f8bbc8e2301043884c3b8ce62a12313c009029e189a61cc2490cbd30de3358c3587fa197a619c23b0ce602041528286986300240364bf38476189c5f9800917bd30be2c985ea985b135c2354c2b8972270a614c069184f0abc1334c2588ee1062611c2f10d49308615a8a8c983f161c2b34127824e06125c3cb870f8130760e385bc983701a44a54965880a259260cc1730505305e0048070982b12d44e74c13846209ca608c6031276081c606475184e61d440c94c0f801601b250eca1d0d8130362808554981710145ff4c09880a19cc2144c07854e2cda602c5c70a0627cc29782eb025e098a601c6650cbd30061a7837e97ff19cc528448b89161a9a5fec2ad0d092fee205865e922710344894bf9829e09a25fbc60312752fd61cf846a91ab162c46a496b92d6293a5f9c2670076189a5f8c35306fd2fbe145819f05092fb605d82e697d7171c297436d869a0db25f4c0bb08e52f9e1a6836897cb0d345e14b51846a2d422b6c6530ad92f8e034841c975b19a45d6495f91b6257a5f0c84f10ea294c4374bdf850e2e7c1424bdd838e17025ebc26704c6036c5eb4bdb847a098c5ecc2fd05fe007a5ebc1f5003d2f5619681c50c3e2f4e36f86530b792f4632b82e305d2037c0f3801e979f0f0c06f801e8f730fe43dc44a9979a12a425388e906061ac25e6c6b30d5e0c14474464d8f621dac32685309797163c3b8c1790acd0d6e2e8835a864b0bc417b83250ee21c525e4c23f0482003a5e3c8850f931b8c44345d5802e1f242ea4b6b87fe2dac4f74bc581be034c1724bc387820da25e0c3b307412efe06880bc977b07940e44bbb81a602fa3e7c29304621f3c33b42b184ca09a4158815a977319bc2b74bb782d207fc2aa4bb5826e08d412c4bb3810e0a125d8c2ab158114462888954975f147430d8b82975b186436c4bab8b1e25da5d4c4bf0d850976043828a80a30be4028825c974f17dc52741a78b22069a5d2c46b07ce16ea5d1c6df0c561b6a5d0c10f09f52e7e10d8186973b1a3c3524b9b8d161f4a5ccc47d0d1a1a9a5cbc6f7130d2e560e282e897270f3c2a94b1382d62c4a5c8c21f06792e3e0e582e6971b1a0c33f8599056d2e2e329867e9713184c10a856688b306142b743238bfa1c82138c3cd08b103b6191827101da1b0a299c5d10a66) (ReplayFast.packedGroup 6 0x212411982c89acf07dc00f46d399e6164c23686d31ae60cec108821f005235062618d4919fd1b4e6b9846d067600a4535827f1a8111b6679853704fe11b41b183ff19b2359c369865f008a003a6b3cd6b0cda359a236c4d708d935ce0138a6b1a5d35c64408d6f974e21fa6b6c897103a10fc466446d84fe11b44868d6b88de11ac07e8a6b1ad300a419a446d99e614dc13f83330cda359c205840d1aca11b26b3c65f08de11ac0228d6499e71f541ff8cf304fe336405d8d6508d60b4c35a82db1a96359c6b4833d172200a4108800f069a300e1ff84c31a92300c67f4d6987fe30b26b3c3271a6135961a5800e9ac708ec1334c5198a220ea631cc631089358643082931099357e22088a69abb19cc2168a33005602141bb800e9ab722046acc5f710fd355e4a58d559a5a33626a9cd2d0839354646385f71181353e15782649a930ee41f84cf38faa336407e8d2d168d29463338a508fab1f541878d2f19e634c626a802a99e70c3c69e47d58faa0c3c13f821f065a0844486847308d602ec16982db001e1ad46794d1991a2220a679c34d19e6191433c8d329a0b33dc6988add0d861ff438686771a3119e633c865e8fab09fc3ea830f1a5e00ac4868d049a8f136c6a0c90d08d534d65df86b48d331a6434a869110dd1a6643a869911911f56187827f121a1f542394d2d807a34b2573cae710e61a6446347d5804a1f5268bc895086e22ba56ecadd119d1f561b5836f00161f52679c3b906dd1fe61dc86448cfb006c00e831084ff09fc6798d4b005635243fc8d410cf91fe628d85431a8d19f66a4827f19e6352c015832d19b20b4c35a83ff14d611ac25a8249057e0c9c108821f001a0c541ac8d3519f619f468b86e10ff1345e2b885991a2d347e3d8852c9a2f33dc67e88870d86345c3fe87b11a3d19f6006867d0ff135360a581f68ff319141dc83688cfb19f433c87f89a6b35246798cd905a61ad41ff827f14d611ac6a5802b065a084410f800d06d20ee469a4d4984fe33cc6a58d490055352e08280fd13dd35266a0802519e60ffc004841d1a5a33626a0c5251a7133ce13f800d19e6350428d85431a8e00ac05c810508e229ac1cb83669a8f092410d8d45838204b26a1c32f00553506006836a9a7f0a6433b4d3d880a11aa68bc82d116622d442b8ba7140e294a67bccf71a2d33ce13f8cf29a772b3434a88729a73087c10b85bc9a6f20dc466884d053a20dc46188cd11de218268bcd17119d337e66f88969a27344c4664d358c8a34ce26186f89a631eb43d989690fca1b0c33b88cc99e700341b583670a36150c00d83b319e634be08280fd08e133ce004802b134a02f410b84730cba04b2414c333105109fe13f8cf3004e0ffc0048b6b083a34b606780bc9a4319cc32f4d039a06233469088ce9a5725a45d349cb8466272a67ac65f025a19b40c54cf3801a33cc67a4d29813a027c06a80709a4f14242aa4c7d98fa20aa692c4051469348e006800908db101423680bd00360d9a67ac02704fe00340048367003602f467a4d218dd222c2677ccef1119345626d847099eb1354238427f8052092467a8b6b07fe0b7468a851b0a8616542c3812d0cbe09fc0c54d1f94de34762988adb108e04f44184d1589aa345268dcb070ced346646288b715b2232a68bc6890d22231a681cd171a06232a68bc6e30dce22ba68accf507fe0034235839106d12f1e3e48bc69a27231445b88bf11962e9c4db8ada9a2322d42fb88b29a1f1bc42794cf589aa33d2686c8cd19c3338444b4d0b918a33e445f4d098fba25a436186911101341e67b87c90d81341626a846a9a071b944564d01845e33fe37c864499fb22e4460883510be212c0edc23103b533ee290893c99f31a445214a6f94de22d428488b299ef1a2434588c899eb0034202846b19e70e441b34cf182e604b2677c483114d33b611888ee934f19a44d34ceb87720d9a674c66f085d339e08080fb05d13396460847d1139338e2b98c0d12ce19da670c4371161337e21b84c311612fd62058bf499bb0c5c18c88de99b7196428a842f085a0f8c5f8492982d217ec2aa4307860e24a266cc3ff16d629ac2394cd78c8a18fc10681e30b2a08ba665c2eb0d4e1f263e4888294b3165452c4cb18c321b7a657cbc90cbd2bee32d82668b1714542c5814912852bbe3668069083a0efc3df8309148f0544135495b946a10b41be807f005523c642986cd80d21f9a365c5150b16159a052c0a511e10bee1238cd684fb03fc12182e905f6079c0e5425d89be09f436786cb15f6138426f85630306097432d8245199509760c1828b04ba10945774563848e00ac0c18c6484fb09f426f84e10c1e20a436c427d8ac609f45234563998e158c19883330411158e66382470dbe158c632427d84fa1b7c6248cb10f0e3334657800e84fb0cc419986cd12b60824007851f199e09f42b74cd7848a003a66ac08108562ab451883331271334e0bb828a80db107c3f4806c99a305dc1404ccf80560ddc65749db8c1e276a666c37b001d32c60438cb084bb09746328cb10b3e332e664800e84bb0ccc12e48d58a2a2352664c37b0add2dee108864491cf1abc4738b7a998f02142048432998b1024203800e83df191c31f81ef045d330e3a48718998308ec1518a7892b70604290802b0c42256a65fc23b054610c265ec1830412)))) (q (q (ReplayFast.packedGroup 6 0x36863d388711a2711044344ad990e60c6c42f485790ae0c6c56c4add917623244678add11ba2972637c8731182231c42f8af98bee238a56ccad910d5215e57c885695b32b644374af990b62be456b4c5188d61f54187453190d621bc62885030a6130b64d88369077e11aa562c87110ba0c6c689462f880a18ba4f1c49913c51f562358c6f004e29aa317c9b106d20efc61642cf90fa09fe52e888084f318bc2c9827f0faa323413c862f1b66102c1a68dcb158a0d242478d810b3208446d08679171e0b3a6dcc4c507d136ce317827f077e1aaa6c0cd3115612e3e11e8db28d57164c1b4462f9b0209e42058dcb158a370c2a1827f0d561dbc1818b8f00560d241a584d50c5d2e3e10b821103ed1aae6e1854304f236042058dcb158a0d241a5827f077e2e3c24a801f0d5618be205847505ba0b4c0fb863d0c5d2e3e6e1827f077e09e46c0834b0692102c6e58ac506c636e400684b3003202cc06f8dc1064e090c5c74db988160cb46dc802b07b20fb423a80d30965372e1a6834b0816170469c88db05ba11d46c4c1051b11372633784289b8736041a6834b04f209fc3ea8c8d1b7a370a6e3c44110a9371642b82931085370e13f87d51b0209e41a4848f0932102c5628d25069a302c6e0c6f91b420cf26dfc2430b9136f60df85c08c5f32940fb8b7b0c5e36ee1f4802a9b730cb4197802b09b618541f44db78b2a0da2562c105158936b63378dab9206197a6ccc249001d33b645e883119da216a69bc861109a08c469b4d8184fe366424c82791b02161c29b848f1b561be46d08b7d981636b45be833c9b4300a46d04db58e2210aa6d9c24902b936c632d85251acd36b66d6833d020204142154dad865234c46044dab9b5616546d64daf89ae349449c8a309b0b36144424dad84f20cac13f8d99065e36ac00a848f0936044420b83bf0a8635cc15c80a1135536ae13f83bf1b532dbc6924d8591061ba443d4d2589ae34926b9c23d1ae51b56080802a86db1dbc1818b0c859f0b6416781f684f71b2432f427984fe09ec29b836d1a721b542c982788dab00346c280bc867f0414015427984fe09e41ff89e684f309fc6cc848f0daa0db413d85371a72150c13f89e7082e126413c833f020203dc2ca8015013226aa13cc2790b2a2b0e68187a710c509e652482791ac51b561b6827b0a6e09fc561845d0daa16ea6d3c48f13cd36964388a25109102f620580bc9b3b0a5c4774ac386da09ec29b8d3904fe1014335865f017a279c646842d0202010c561800e817b002c1cf80bc86db09ec2c9836c9a831e9c43a46ab898a13b42758b7b00550db613d836d020a09fc2a184d5098600ac6a48217042235043b781f70d562dea6a0c36d020a13540158211043e36746a04da3892a007a6d0cd4916f5367e22088ae9b3b135c1b64d8d84d2098c152806e86db3634205834b06da09fa6cdc0dd01be09a26c9c2a31ac536366cd827f1b3209ec2c38593091e126424d83ff1b1a0dfc01383d71b25366e13f827b0a6e36641ff8ac50936161c69283ff17ca30dc52584749b33279c13f4d97847609a26cac2a51ac52b0e0de802b0a4a2b0a6c7c10101fa003c12380489b0f0bc441e4d678092003a601cb09110523b6439885f1182232c476883496571dd4386867710e220cc45f8b2b10b909ee13f83bf16de101413d866b09ae10a213dc27b04fe300c082845d09aa359c0154c03880a09ec13f83bf16de10a4604842b0ca6040469c833e84f7363c26a810504fe0efc5b787d507fe3654332842f0056084410f8d8709322f9c601827b051136566c3827f0faa12646c7848f020a13546a48d9386761be45bdc21f16f5364644286e510f5363e13f83bf16de1f541ff849b1b0e36366c58c09085629ac0808029067d362e215879d08e9361e26b87d507fe09fc6c0800b069602f26c0c27f1a970efc1b44ac5804e03f453584748fab09fc236c3bf06dd0db600580bd88ea034c07e80bc84ff09fc236836d0faa14dc2a18d39158a0d8c6a58d871b02003a6c3cca313de06fc16985bd15d318bc0fb4ac5958a04141b6846d0faa14dc69c86d315d12b161b6846d0da62b126b9cbd904d11f563ea836d1ae6361c2368d4b13622ba65748d8987ce00aa6c3c36d08da087c4d88ae89ae70db4236827f18db2fd4489800e95d316ec2df865905ba11ca562c46b08e2196416e85c086db0db46b9827f1a9611b429b8d3915d234e44f78ac5017a006463685bd0c120cea6b9c46d06da14dc69c827f1ae636160828ae995d200aa6b9c46d06da14dc13f8bf512bd2b162068ac5005534be07e800f081a11ba4afc6d31ae60d9a1b6c27f08da0db46a58c6f12be09fc236836d1a9634c2637c3ff1aa611ba4afc46d043e257c6b3436d861e34bc6b3802b121a11ac57483e706da00746374d73803a07226b3c21f160231ba679c0bb001d11b613f8cf30a8611b46b38d73080a34c46c1c9131aca11aa6b3c029042e08444868a6b17d211cc00782d301660d846b34d8180560f7c5f4c40d17d135fe4898d651a79324664889e49ac323346b086769afb2e9c436823305e216846004d7b918e217c4608a53106935e62618d4897c321b45f088229aef11ac369c3b306960d9a236cd7319e614dc13f846d05120cec014890d14d61b4c35a847301a202f41238c3a9aeb2c2433b4d6b90e2) (q (ReplayFast.packedGroup 6 0x37b453589590052302c0c54b85808a1014124865f170a33d426d84c70d8e37be6a48d4499eb09242358ded14d606ec0148cf49bdb11ac23783b30166007a6f5cb09148937a620280451b0612bc4f3cbe9001d05862028587008a30b44d88b5b061e163c5f4800f06d200740b0824909aa279a669c8c5116a211c418885b027a1f3a548c3e307ce15ba4f3c52119a605fc0154959837604b233dc1c705d10c3e0228279047a0c3c33d83bf082e32345ec8a911ae519ee4f3858d061e0ffc20e806317c601144f3867b047a09e44d88369185a31c433284d506fe2564388842e8cf708f429b854306ca197c33d8bda9bb721f46ecc5c7110135961b28d7293cf0c3c1ff8be313560c3c022827907fe10744f389b11a45279e031806b047a0d945ec801f05c206ec007430f93ce0c3c1b548dd95b623744f94d458056334c578820f0c893406015817d19a52b166088716861f164c18749598eaa0a9c4ac8ac4861f150c400830e99a73514015430f8a8614dc0228279061e2fa44de823d0b2a0d9c00e83b919a637646ed840508d61354680862515e2003a680c6f919ae34043228d65001d376e5f48bdd001d37660228279061e348a6eac91b14a53596107812c9a1f131c687430f847a0ecc1878bd90a860b845108d73017615b40dd8d649b4f1bcc3574045808a369c6ab86ab077e26c462ac3ff18a937066e18bde9ac70dfc217412384760a9c6b1865f02461e8a6d3c36b1aaf164c02245b784d2098c159806e808b16dc022849913cd011602285870b6e334c6ab8da71a05355e66985b7008a150c13c85710b2a279c20b8883091e126c23b8d570f4e168c43987df131a34826abc477179209a413382eb051a19dc3ef898d110a34f656686a68b4719dc4d5828d1a3202042d180f9013534865668bf299a709e45254bf393e21a9a525c66b1a4a2a2c1f2837e93e3361c43145b7808a161c4418d570b6e011452586af0d6a1b842b88bf319a60ffc1b28cd9061203443ce85951612350434c89670f4e19dc437886d0fca17dc48d8a4513ee12d41b889f099a71a6437085370ae21b4c2ca8ce1080a11cc2358b5b096a375461d8da097e70e24525cd57008a15c42db8cd30b0e16545258d211a7a340c5a18bf31ba131be6bd8a0718dd2fce69e8d0317e6259e3d389671a35348652580450b2a161c2db8d570ae21b4c6918d031a4237046e8c871118a20cc45f885d0bee294c50388e29b8334843698d231a0610145738da1096a11aa6d0cda110da21644178ddb06360a5c6e84da19b1a290c2208c7c9b1b21bc4188dc110b534864668cdf1a41348e20284c308d5292e6ab80450b0e165466985b70a8609e45258d3d1a0636846ab85b7008a161c2ca82790a86334c5258d3d17e7306c4d54a4b880a15c41b38a4b096a130c26a8d0306fe2fcc3d38d4110e221bc411886d10760a742fb8dd897e7006c339823b0cfa10bc0428d8c966b08ec3398b3517e5292e1b3801b0da619cc2028d2308e21e74525843305160dfc01481869bcf17dc4fb89f50d7e081c1e780ef13050a0e1418093051535561f1837e9a7b35545b64d218da634f2020c041001d334e2db8045004e29ac4ac858706fe334c4bf496792ce2f824bfc40512fd334e32a8b5a92bf21cc434848310c9256608180fb08e116de2db80450a6e334c4af45b79a42011429b895f06ca161c2ca85430b6e28046f345b7804a062c1ff8b5b174a0dfc2db8de7016e03ec007812d0cae25626f3c4d913dd334e1ff8ba512c61074669802a9a43011429b895f07fe0bec6904de5899227bc50080f30c5618b427c495f808a14dc369895f0b76170430581c3080a2d6a6f1c2f111c620e26f0c06719692e961ce8ba49b8308e414b8dc09baf08ec15182629bab03445254dcd873a131423542bb80260aec0d14d57970a355a101c2cb0592080c0d94d778d1e37325c2c4dd004e09e45d18655170a11bc1d98a6b0c1228026abc2791aee0ffc6ab84c708d6131c3788dd50c121b726abcd7707fe355c4728d49008a150c29b86090b7a37846eb89ef0d8e335a6ebc6091b66377c6eb8af29bc3355c30482791515355e6ab8d76812f0ae404b4d77880a35da6ebcdd70055377e058800e9bab29ac6ea84db0db935de26b8d76923f247c33b4cd39bba0e5c6d985bd0372334a6eec5bb043217026edc86d15aa21626eccd3b1489375e30f81b90b7932c63348cb08fab130c51943a58faa33641d2841c9bab0f845354045880a01126e9ca6315c6374659587fc9b9f340c3d34dcd85e20b2a6e5c42f1b8700ec0074dc1863623ba6d9c525038616f2022cd4b008a36dc1d9836b18ab324420e4a01815a02dc62a801e808b28040224d058f3a10aa669c01f00c301840074c9188d60e942394a019362166c3038a0098ab2c3c0074a0394063152022c40500892b16141800f02fa00aa4f1c31b10a526de66f88cc874b03fc6964045808a278c62889b106d20dac239801b15be00f41d24045985a130c022485790e222dc46288cb10ba171c56a89b715ad18be682867715b21f7c3d78856808b30b4317827900892b0e339842e808b340c1ac857113620da41b58b4300360efc6388adf0f3a03fc01e80451586163c26a802b19a632445624cd38ce6334a561c009003a056c561867d04d110e645688190872224a643cc871355) (ReplayFast.packedGroup 6 0x9366818b43049a215c32f862f0cde37146898d9f17a6318c1e6884697a70bc414988dd10b52cd613c815d08be32345978243047a0efc5e8848f09322e3c1b18bbf069212d41ac85711a4a2d9468181b705ca0bac5e986f916692efe5c7834d02ba11746ee8b64971f057413c8045077e0d9c22f8c8d171e24045974b8f849206ec17441619b322bc20aec16102ba0d2c205846a96cb13545a7c4d9005519e611e865e84ff19845a7415d82c20d2c13f815d0816002c33c4531920a1e9c3fe87b10a612d3e26d84dd12ea1b62532c7a710e519e62c98c5506de006c5b2427f82ba369c0b0815d08160d2c5ad8b4f098609fc1d2cd91110d09fe0ae8593074a0584205834b16b62d3c239834d125e130c2c68599096a0d241ac8665085e302c15f871110ee09fc11e867913a909fe2b8887d19ee29bc67e887f1a3a29943d984830fea09fa1d2c1610696102c23980b306be007c1a6815d16b616642c9834907492d3e26d8ae900550e963328d810cbe08a40db817185aa2e3c0fb415d82c20d2c205846b02c20d2c205800b02ba05c42398b5b1a6905c60b883a4966b0d341a484d509b235245a7802a957b10ec55e4adf920a1ff43868d751b4219dc1468b34874b135c0b0815d08160d2c1a6892f08e6002c56f8bbf00360e941b74bbf86c6150c005834b081611cc5ad8bbf192212d42b885870b2a348c6868c8995ce220c48287fd0e1a35d46cb8da0920b356c35f415d82ba241464b8c8789861b9e44188870dce21ea482c15d192e05841a5840b08e605741a689050d6a0b543378a8498fb20fc09e8826969f184c322820f0add24160b0834b081611cc059815d169e26f41a6892f04f215c4482835f0b3631f416a84c316c632243398c86991312d46708d1917ba265a63ec6b502b92f763488d59148924160b0834b081611cc059890502b92d3e1b08905920a1ad20aec17109ae05723fccbd905c10576699815c877305dc110419b9086212c46e884682bb05841a5834d125e102c23980b316b60d2413c819b0b1e057411e87f917b20bf41dc8b4f0c2619141078bb8974b21445c2c29710492d3e015822f17b91fe61a682e1169e08343fc4b4f801a2e140e5415d8336163c0b0834b081611cc5ad834d125e2d3c059827902ba2b1c0cd816108160d2c5ad847301660d344978b4f0b1e09e40ae84d50056184c00f81ed1af219120aec00d02ba0d341a48ba5003e0ee46df8c7d0c261914106820f05c2195c2b74c7d801a00ac0e5818505c2195c5484ba5869a2e1411487f903ed2e160158bdd03c60b8432b8243024e2a420cdc1610696102c2398b5b069a24bc5a780b3033608f413c83590ae2166c26a802b04561fe417082eb17b22e141af89970876223446e88948337130c0b0834b081611cc5ad834d125e2d3c67b84b5001a09e41ac85710b362d0c0cd82eb19122e1426a802b1a9208ac32285f5043a1afc52287fb051a26340d18013174a0d7c68b89970d4e23746774ba585d60d641b78b5517a5066e2b88b4f1686166c67b80b3096a0d3413c819b003e0ee426a8c0b005608ac5d28644833712d41168bdd005606dc17081f70486066a5eec3d907ce19125e9cd0b170a33dc68c8d5b14891fe60db82190ff2007a0cdc571033608845d2c5f5110634645224b4f99ee02cc25a840b001615c42a183630b2a0d8400a801f09aa00ac0db822903ee2f6416a807115e2130c6a480f90c8a109c04c85f51ada37ac441492f88162d6c5d28ddd0055119e33086da82c30584202892f02c2369c2334af18a6e197a574c6610dda29f2233c467008a0c3c202816115d212bc23980b3158e1aaa574c467080a011413c8ae91b0637b41248c9495d312bc5ad89e7049237c2532c8ab116231f4521446782c21014233892f88d60ecc355446784f20114233892e949b0b7c2e0492f82c2164c02289b113cd05c65e384c71b09058613c804502e224bc0b0846797ba119c33d48f38cb6119c526416182c236dc1d989e682c305842cd85430a6e24bc0b88405008a09e453288f30492071c54a812c91e723cc233890105c523ce5f48b5b11e5299629b892f02e21014022827915d20ecc23386d30cf62404574846705d206fc532801e95d311cc16b85c092b336cc007467b849219ea497c40508d60ecc6db895902e2011420288f9037e11bc05c846b073a09e449782e113922e3c574492f922624bc0f8800f0a4a29ec578802a95e718245e94959808a05c420288f9037e14dc2de854315d205c4022840508d60e7423780b911f206fc29b85bd043a150c489892f12b2003a1b5c22f0c8905c66f48af3080a011413c8d01095e11cc5ad8d4519ea0dac35a8b4f05ae18ac31d8d3102e208826a2c405008a34042578b5b1bd2092413c8d451be30b840e08d309a8b33d46db801d061e01142028d01095e37c42394d0b9176232446e88ce9a032bcc2028c2c99a721f467e88dd19a533d657981610b352e1646288cb11ba22da579c161080a011418785710a6e150c6f480090492165400a8b8519ea1abc25486b50dc20c0c1828af31bda03e4369807108e62d6c16b812d02c6135425a82491a020ae40508d6d1a16346c3f2891b10fe27d4448843f102d33d60b085370a8637a42ca8b85008a101467a84af16b6092469184d51a921be46a24df181660c4a67ac24908d6))) (q (ReplayFast.packedGroup 6 0x10821c2c477070a11aa55dc0bb12262cbc1718475191a182c06f83b509650fa63c783e902b1078655d81e10a2e13641148af1956e00aa55dc1e10a2e2adc1148595024600ac05c8af1047a15340ab814f080a11bc23a89cd18ce32341cb839f17a212cc007810115752bc628b8229156e00ac05c840508de11d41cb839f0a9a1e3c5788159003e092406f82e695e307c40a6890105cd2b76646860b15792aee06e8048956f18345c14a999a722a62305c4911b4508a61ce860b0b7507860f08229119a130c5a04a43891e22b61ff841890b71afc2fb899683c308a425a8cf70b2a048c2b884c309aa136468188ad10b608a426181e0915b22b445f8833118a290c0b1816b10ba090c3398c0b18ee31944ffc327005522b6525827f0bee37aa114c9ff04522d0a236c1571ae508a64ff8229024611b442dc6cd135511b611483ff08da27fc6818cf70b2a15c442d88bf1066231442488ad10ba1424147823102d6294c52187bb0f8212e425d875f0ef2304c137803706421c9439a844300ed216e11489ff1a0616542b8885b14971104454485b87fe11b468d87e51236110442d446d9816146428d846d0ce6331c63b4a21965e323250ac7210ec2089a4ffc22907fe048c4e3c48f083126de099823502ce046a114c22916c608a455e496b8732003a496c3990055237600e8c4a90b720ac4558a5310a91f5e3eb8cd68ff311d41da8bd90d5728841738217039508a65e382288c9b1b8c6bd45a39bce2e9a114c2291226048c2028d2308de02cc2d1823d0c9a31dc32f464d8ca615340ab814f003e0e4c00745a38452101423780b31a462f942ca81230ae210a432986570ce615343c7853105c20c5429bc8831a6e346433b87dd12d235c2298c1f1062508a65e3822908c7225421d88ca845315c409185950922125400f8229080a118c5ec823d02ae197c13485190a36370c219846d97ca271c00744638ae2048c2ca8491092a007c114847715760dc45f284630ffa220423683151ade221a236c1b719ee0dc423187f30d4e0bac440840508ea02ec170865b0492090c2a6800f031214c40f5837702ba08842fa846d142a230a236c9f710fd06de2028475017606ec0db800f06ee0572231ca050e1a35d422d88cc87d307c417242298ca6195c2a6814d02ae1e3c0f882e705c202ec231831507d2230446388cb119e08a46ba43e9862a19543298c0b1a6e14c4007835706e2300c1f48c6308b63564676445b917e27dc46243e98a6234dc68387fd11021c344fb8677117d0576205802b017211d2091c45b07fe048c022815d077e0fa45b78dc888b70fa4236815c87d3161c022406f8c2e1b72022c15d077e0114037836e861f2b8c4434097802a025a13cc43b112908a62fb896a80df01bc6ab834b0816048c0ae834908ea034c682418b8cca10a2037c045024605741df82790b26165403786d306ce2e8c00683490cda2f44187818901a602e4015801f0c2e08a455b406f8a860114091815d077e1b4c1b3800b08160d2423a80d30172007c03783e906062c3431c862b03163292037c5431ae62f6c037809308550fa65e3804502ba0efc369812306ce102c23a80d3096614dc00f8dbd069200342ca82790ae2302c0c483e90bea21fc22d853192361f946ba888288b7116c4668833118a294c42e445b9102349c21d8417904e05ac42943e9881611d405c83e9082e2adc015441787da36e21f4c63d045236ea022c04502ba048c1df859316de2ac20b0cd73047a07943fc4045808a05741df81611b510c3e30a86dd0c720fa20b0c36304f2292c022c15d091e1264646841709360ffc09183bf08ee09e41ac857102c22dbc2148653008a0d2c6c58dbd0b360c3c0a88d72861f340c56e88830b461f7c4c6888514b609fc2e38d5e84ff1104455418b836e36ea022c3ff024605741df816116de10a432b8653181212642478d03191a09e41ac8571008a0c3c6db82bf17a202ec231800f1b7a06ec17082eb19a505860ae848f093232341ff8123077e09e429b85430b2a0d8c0228c0b049a11d405d80b902c2195c00781bb025a062c37c80291bdd09362318be517a210a20b0c16104962bc2091c15d077e0934091859306dd048e091815d0932123c26b83a48337079c2e04123849a057422f845d08b612d41df847704f20d642b885930b3216343558b6f17ce0dbc00a800b0936105c6468499091e09fc33284d91b022bfc32f8ddd033614c4091808901f227fa298ccf70a622b720cdccf7057e29440db823d19fa0b94175887d0d4e23740cd87f31062216c147813d0c9909fe376827e849b05744db8493166a1b9c0ae824d077e24b41b74adf847630ea496c15d136e124c1268b63166a161c4db85950a862efc13c815d08be1dbc5b2892d0d32124c12684b50ae22b7c59a824d19bd24b6181892c966b05744db84930ede136c26e86eb1a9200ac30b8c5e936f05741df824d06de130c26a8d49177e135c6818b6502ba0efc12684b301be037422f84b504f215c42a185950b0e2cd464489b6966b135c172820d043233fa317c43b111d093659a815d091e12645c78363177e0d341a4800d0016116c25a847706b23494126862f10af19cc524462f9a0615c45a188570c5e2f4c2c78af7052e371a5e9cae7120a1fec4c68ac3859e367a126c4b506b215c41268b3b1585) (q (ReplayFast.packedGroup 6 0x218411c829702d623bc33b8319062e1f7c3f287dd17361c3c48d88eb1a4e31ac13985f906e600dc66e80230e4a1bfc3b28735035e046c0988077044e25220a1c0e9049a16542b88143119631bc1eb82a507f5050e074824d0b2a0fac2948571068e050a1ebc23b080a19cc52485190a3614e46e08afa868f10143398a490a32146c007808519b5050e6e8814312a6202415e829715ee10ec4138323891e306a15ec43b11e109be4118297109d050e1278ae708921f7c3f287dd0e1a26343a0891b12d223ac5f083d708ca22f442c8239052e0c6c07688e304de2ca419181650e8e050c15e85a115390af645e87dd12d22164471823907ae0a5c47580ed06461d842ff87df0e82263418d8b290fca1c3c17a8227068e1c5457a82bd0912205423b888f07fe2f8a232cd8d0bee14244fb8ba70d7e24a41ba831f08c71c2c3d2844109810fae29f804487af20bc4188af910410d1e45e88590b9a08e407688e306461c52074c24d0b2a15c45e380e8864b111c40e4205888e2dd440d40e9889203a446188cd10ea350446788c9106e213411982f109ca0a7448f86770fbe26343b48b9b144a30041a3841115420ebc28740e995ce112407488c11196231c41a884b14ca0a7427283d70ced03a61028ae701d222fc4628833109221c40018dcf05e22e9c20284c30ff611bc3a080a31ad503a65738449064a03a441d8847108a207c6e784e507ae254c1508b75100d0f5e3f287dd123625a42d140e9864a03a44a9829d053e2bdc5ba880481d30c9457384490fbe1f943ee870d131a1da43a0891b12d20fac6e78a25180213941d783d701d2168c41840e985e2000c1a3829d12761b0c4d18aa101d10fae3f2891b10da208c437829d0bee27dc5228371096a3022192cd1b0fbe1f943ee870d131a246c4b48be1064a211c422883914a6207a192c32507af20bc1f588bc864b36342fb8d7d11c6000c410420587ae0c94681848f08ca118c3718833109221c444982f1046608143dd845b06e210143398a9a840b1da41028b7510310c9623b8325119a21d44678837109a289414e8a3e864b0c9446088cb10e6231c41a884b05860a7451b8ba6864b11dc19288bf118a3694419884910e21fb40018d2a864b0f5c136847715ce112423487df064a1fba234c95308d20a7457b843b091e209a234c83b1b9e10ec247883e864b1f7c3f287dd0e1a263448d89691a7a0c9441788bd108a21b41f5c0031af90c9657383251076211c6e784e50b450c96178882310de0a742fb85a30a1217344948ba7148a12ec19243d788ee0f5c681848f07d6119646684618876225a1f5ca0307d22c1c32686e30f82230441a885f15b22c4a1f4ca03117e2314419884910ba21c41478a5302d60c6c52f43d787ae21d4467884d16c235821ebcc6f07ae346c45f88c51092217443885f705e21c4a1ebc7df0fca1f744c6891b12d234f45f08de305e2318a182c8f908e219742d882e6849b07842a085350bae16542f3824d13710af63ef87e5131a246c3518d7a849b15c412683051ae62f6c0328c0b05790c1625a8bc711061194443424d8166093411e8d9b093d09362b8824d062a302c1824399991a27ba182cbc70a6d0936059849f0166037c171865d049a11d213dc51b0a32196413d892b09b6003c05d847517ca349213dc65304f50b4e1d18be884f7135c5d14159824615340ac814f03c208f44868a2c82b3048c2a6827b0b2a07843c7830502b209241cc82d30a6202cc23082e885a705643c783d7065a0b4c495822f1a2a18541ea864487af092417480b30a610e66124812307d60b8417386390d9202cc32f801f08d20f12182c5950f1e07840f8814d17060e644958304873325ac6a343058f1e135c182436b89b6248a13dc1e1024615341b5862b04f608f40ab814f07320f5c1f484618d922a121f4c23d05d2117c51343d7847a0b5c486865f0d8e1fe21ccc23d0d561184516427b8de216543c7839902b232341248ac905ce0b84230827a873316543c786f103e2053446e83e917060ffc36486cf065a0cbc007865f00560b6c1cc847486d7048c2a6859503c20f5c0ab814f06d62f641dd87d7133e0cb4197822f00561854322499f83c208f4174845f0da319ac5d1436b847a1aac059845f08c2007c32f83bb133e0cb4368836a933f0b8436e861703950f5e2ca81e10f1e267c1eb8159191a2b241f5c24905ce0b84059832d1256007c117861507d619121ebc5950f1e07840f581f1029a23745c183e9065a0cbc007802b0c2a0e6432283d716490fa63c783e908be0c124cfc5950f1e131c30581eb03e20c14196832f133e00aa182c2e10cae2e8a0f0c12303c20c1428b854d166a0db435ac5170b2a18ac3c785bc86db0db4357442786061dba182c1e109522d0c44181e109520c145c789bc860b0c140f084a90dce16542b88427096a119231dc32913fd11965848bdd1101109e28d8519001e2e3c4894305860a07842548b42860b220c2ca812303c2153459a878f09521b9c00a8571177e0024124814d023a1dbc35786b50c7218ac31d8305003e0f141c88bed062a0b4c60184b508ca249c61d8427057210646948d091a7d300e4f78abc97db0924174822117a702e40154bbf8b2a0784091854d166a12a40ac81f10d6a2e3e24c8abc9707092c5f64b35937a055c3b74aff991a) (ReplayFast.packedGroup 6 0x14941148db30216326a05bc35d10ed020e09684b5005e020c6af80b70575020e09684b5010602dc6cf8083024622b425a812d010602dc0e78d3b0ae211dc0a280770fbe1f943ee898d123625a469e8a5b0ba206f425c84bb0262289417a8ac5108906f64348a25108104c641d85df10d901de33b8131088201da0a2c0b70246046e10289aa816f0ffc00e848f12f62fd46f28d5281072af4041812d093e046c00c84b5028a1034237846b1b9a1e7405b802b17ca324c0dc85bd0ca610ca0a2c4b517ea08b4186800f028a06f40fb411b896a2fd408d800f161e067e315862d09e5046e0a8822d081a11bc6e6803d016e00ac64981b90b7a2bec6c9819f05120882041c123025a15c423b808304f2046c3f9870d080a06bc058411b88ee3482041c123025a127c0a880830fda25a408d81e1035e0af447185f5161e07fc120c523073e1e520ffc00f1792016c6134083893e04b469d827902a208b400c84b51996020c0fb840b0a460e7c0dc8229159e11d4575802b0c5a03cc27d408382a208b469d84b5199607dc0de81b9001e10340ff8475073a2f940158083085507fe12081fe825b12d409686330c6a1774559848b157a02cc305830509f3035c27c412d896a00bc09685371abe122c00e83ff0a82123c6f289131b9a14fa29bc02f025a0aee21d888c825b127c0e485b1149612d42458537037e04b425a848b0a6e08b40df801d07fe150400780bb04962aec5c1847503e20e7437c83f10c8a2dec64985a1065201740c682ba8bbf2aac56245b187fe12d42a0848f12f6373448980b90a7f14fc00745a3862a0ba22d0c24b1576316c01545418a460e7c1148ab702b904b6292814504922c3c09685f502c605cc68c8ce28a7f149457843c587de0f1229bc2fd045a14da29cc1c7001d14de0df815103ed14d624c841888b722fc46285f70d12032c35f8a0708b514c6292824914f513061258aba893f00bc2cd448b991a328a244c1bd1a9911c6035841c88d3124c37a8b1483ff00f413441fd83fe24ec0fe8207032111960b4860318190fa61d7852c878b176c1cb849107890f5e4c687af0ba2323c1d68a5a879b0e5c1e243c985f2122a1c4c57106b22834022438589261bd4473434387960d0a065c6910d7e1fec3e2898d0ffa1ec41e68beb15b627cc2d483ad03ba032c1e4878b06850dd63d7898d1809043e07980cd021d0d1e319812308310c9630584f2861304f45f542c38f8a263452e83850b51078621d8abe839310ec43b402f8392233401782971681072601781c9052e1b9a0e4c02f07d617940f082c3064a145c2a68157029e1dbc0e485df072e0c22192c883005e17940f082c3052e16541f58571068e218c5258d8d0bee374c4048b8505790b0e01782970bca07842ca83eb0ae20c9416186990f4e21c4436883b104621bc4348b091aea17dc28487df0fca1f745228769123612d425d84b913ee2a2449488df06e20dcc3398cc718ee1bfc2a68237025e1c6c0198258864b179428b854d0d6a1abc58681f10edd0b0e4b383e8852f1794249838884df146428d824d810a003a03cc079001d08161ff88d2835f130c098413381a611d2098c673080a3024072842d17ca26ac2358475092a1e72058c677088210ec02f8419091e01de420829310a9017e41f829310a500be12683eb0ae2165403b85170bae00bc43a8837026215340978157029e07241cb839f003e2f24007840d0162017c0248adf00e623344618861047205ac14b807b0ea2004440e4131919e21d42ca85d70a2e0fac426823305e215344668837109a0a742b8812f04aa1da43ef8bc70ced00be03b85d70a2e165412683eb0ae200bc2a6812f02ae053c0e48397073e007c098883310e2003c20682410162017c0248adf00e622fc42e823902d601ec40c8011052a1d42098c3eb005e01dc2eb85170a9a055c126814f0b2a2b7c2b881c9072e007c2028205026210ec413413182620a5c428413183920e5c00f839f035e04bc0988ae3026508160358afe835f1014681860b0986003c0a1c0b108dd04ce20281c9072e007c1cf8d3b16561ff436184b51bbe2b74237413190e621b4411800f109e09bc20682410162017c0b5895300921f94387807b03260044405402f849a01dc2eb85170b2a0fac2b8802f10e2373c098840516ea206421e89c7112504c64388dcf09ca212411988cb05e220cc45f8d3b0452112442e816b06360a3c58187730eee1dd43b4874112361ff44aa82571ad60b1c0998031035616f42fa89630ab21b14070837506e6130438287a0805f093403b85d70a2e08a42ca83eb0ae22f1c01740e985e208cc163402f805e21cc41a884b14ca0b0c14e820511d900be0178673080a34ec28b80e91b9e130c5ba8143026217d42dd839f17ca331c219808712b1050e40f880505e208cc14f891f087e012c5b688268263050c4a987dd12d204c43604143853a0a8440341318006111c403411b88762192074cd1316ea111c405402f9a76346c3ee896901d200bc43640e98a2e03a436088e31042000c41c402f94062c1c68d87df0ed21f7447587e51236145c411883b109e05ac4778273064200bc074c5f50fa100be522855515121564256850b0dfe00bc48c825880ef2f1c074824d0b2a15c40a188cd10ea01dc2ca83d7054a0c9203bc8c31192142441b88cf119a))))) (q (q (q (ReplayFast.packedGroup 6 0x11d21d6c3e107450c960aa8d9284f7009c6b441e7875a0fa20acc48f0719046e33683250db501de07b8101013d00be441811b005e01dc0f384d702b1079e2f2827a82b300bc08d807703ce00bc15e863302b1079e30485d717aa079c14b436d881a130214bc917005509ee375836c82b309ec0ac42298bd226e4059839883cf145c1144077805e135c08d83eb005e01dc2f282970dd6079c47d88fd078a1dbc24e81ed03e20fc42a686450ca6196428c8617174600ac1d18b7280ef00bc03b86d081e703cc0154131876a11d203bc02f057a00bc3788077157903a634780e880ef18ac01786f10c66046c1f5849315ce367c08d83eb071a11dc098802f0de201dc4c78bf2871b27bc1c680fd1a59124e28b8d390b7a2ef42a6448587821062099c39d090a04cc472420d873a08320a5c2fd0295079e37586090bb2079c36b4485956608a2238c66b1515046e08d888288d30a743e5411b805e046c15e4463865619b465442bd89ae0af208dc02f09ae046a22fc5cb0275116e22f8a20823700bc378811b15790f3620283cc887f11ac21bcbe50851046e017811b07fe0f362358be5146906f63368cac823700bc3788abd0c66048c315802f0dd6046c0de8497191a126c23b859b005e245c3358a8b195a0c541e686cd02a22ad46b943cd8ae2346433b87df0fba26344758881079a106e52e887c879b00bc33583ff10be212c1188a2a878b24943368334857b101415e4335804e00a430a83350db9046e08d8347868e00ba1c2c3310db10d1e692840509ae19ac623842c864b185c199802a857b19ac5d18daf09ae0404514411b805e135c0178385005e0af431981230de2046a15ec02f0dd618cc09186f1037a01dc3ef898d064a22b468b82cf12be33bc6ec82bc864b263423b8ac280ef15c403b43238cda30fa15ecd87173906f60178609064600bc304830d005e135c1a38639057a0ffc091802f0c1206f45fa846f079a0f120dec02f0dd622142b8802f064a1bc41a3847700ee1f7c4c6844103790f165008d2d07190d1e01782bd09ae18242458bd5037e16fc579839d1a85079e0f383468713148c1cf892e870b1bc455e435b8c120c321a3c76f11f5079e00c86090ca631d40f388fc864b0af41ff83251566126c2384325857a048c09843238c660c3626b8a30857b0af455e430580f6003a161c00f00f610b215ec02f0de218242638a308577019c5a342898512203c21b88108513111421f888a84f31a54588420d8f2a122a100cc791919035e06a80d704c907de53486ae839f00cc02b41bb8c8a139c2df404586e226b2017c045005e06ec44b81f7168506ee21d88cc829706ec0a58ca4835f058c671405f84920b9a022c045190e017a0a2c20d0c89017e0a2805f008a1b843738493035e18d427c88e8835f124c357414580be011437089fb0dcd039610b82e2819f12643fb8b150d5e23a453480d119b20e32041cab30c1a2c0202fcbc7008b220c0178083008a017c06784c31abd033e25a8a6f019e1a640a283ff093206bc48240cf828a0ffc24c83471799017e0418045005e073c02f80cf04f20aea067c4a91abd017e01780450106073c100805f04f218ba02fc08304021a642b8802f093e01140e78a6f031e0a2413c8449019e19dc21d8abd03c20e14072805e819f17dc3ee8969019e07fa144c083040200bc02281cf132e09e61ff8c5111590806022802f039e08041ff89df08d5080655e86f5179907fe3488a8e8107020c44141cf89262e3a065c303037e36f432d82e6810701142ec8123080a11a429a8abc808b00bc2b884490106011406588b708b6232a0d7c7fd0f620e2420c40cb808a020c01781af03ee357c01781f7149615c40178cf703ee367c22481cf0ffa281413f85f7019627da0e7c6bf0bee09fa0d7c2bb19ee09e4317840510b61fec55e8997098617dc161419f848a3062022c883033e00bc02281f71abd01160cf83ff008a06bc3fe87fb0f62263422081ff115e22a42808389039e30940de41ff805e07da0d7c1d3008a34ec04181ae83ef123c69189b1148506be0d78ae0808b01140e9c44110f501160cf83ff005e123c521804513622cf455941cf8f620e24098419f8392220a0a2c4c31579050e24285d114b5020e04188828163303410386c0810712d401785710892020c0e480b1116622d40a286770882111c4538143102505163f287dd123625a44fa89f7174e081c1e780ef08c502c60e4808319ee00bc53784b5093e063c2b88449016223044638d51019e19dc2208447115e206c0a1c32316923462067c7df0fca1f743d787c5123625a44fa89f7174e081c1e784ad06e603bc392875b0efa1d342d6811702da0c6c10085cb03a614ba058c1c9010600bc06780b1191a22b402283c10be502c61ff802f14de12d400e8019016201145e18b6f071226c42e2800d0f661fd452d84771b06362a058c57107fe12d409888ad091e26ac5a480b082630ffc4e3811a819f15c4067410b8ba60bcc54e40cf8fbe22044c687af07fe103c25a82c30bfa0d6a041c0831566177431a8633096a00bc08583ff191a0e6423580cf13620e32085c4b5064a2af2041c083024612d408583ff191a0e6423583970ada106a096c7ab0e29042e0418abd024612d41e2860b003e042c2068142821712d43058bf502460f1400f800f033e) (q (ReplayFast.packedGroup 6 0x9ec32684a68adf11c44d284d70cd20ffc2b7837b078b0f14216461b8c1e135c33483ff02ba245c015837d0851182e33480270c151166334802701fa0ccc4278475001a147c1a7845882f305e436543c5878a0e8c427801b0f39079611e8d7305fa0794173460b8dbe03f44278475069e253213dc62104f5177633086ed162d158e30789368a77091467d44a7989a24b4253800e857b1bb415e44db8486116a102c245124d08061ff84db0c3a0e7410684750a4633ca06cc11101aa036420e412387fe2f8c03482b304020acc10281230d0914e64d885bf136214ec2e142bd857a283a213c53b02450b4e30d877084c305ec1558c3d14f1092604a86630092092437684dc8493012404a86630dda2ba41b5802a81af035c088415d865a1b1a024c09502ba092428f85210a3a012405c81050965012602480950492057426a859f00560c9c2b140498aea109c04a858d04921474290851f0cb619640ae86630b3e02ec2b580290c26039416980490ad2269429c4049884a0124130868485a70de456482d28aeb2e5c04a456b867a084a29cc2150ae912ce012800f0496084a1b6c9e9005509260ae80950cc616341c8824913d22d3a124c09502ba1364331858d07220db4124800f00562e242ba42498cc616341c8800b04910e461f183e70ac9092666684c084272084174420f8426083c2b3415d812a2e5c0ae41b7837e17742de415d812a109c0ae86590a4214742cf80bb122604c423a88dd00520e442594131817604c4489415d812a16344ee80950cc616340db8249084e05741b684050a710de600d8ac6836f02542c68663121a15ac30881b70aca11d41bc8cf28ad7109c0ae80950cc616341b68101017214e423a824b001e0d3c4bf44b38966072c06f8b82894f0f841ee84a6826304c44fc4539812a18d429c436d8982269449c856682bb02542c6842706da10142cf89dd02ba102e1248cfa82bb109c1b680950b1a198c305800f081618f42b5834f02ba11d430980b30ace12cc10783c30776190a31ec46b08de02e4260834f001d182e1b6860b1566003c059890d12f915ae21388dd012a1634331856b0aca003c309821d0816072c05c863515920b9231ac23d127905c60b888968c1723945d7802a898315ac10e8564836f0f841ee856482e310f440e410f8dee172a04aca770986130433284c3080a10b40c586f70cfe1a0c21f8be50b2616643058475036e043c424809509f60fb431a863d17e205c432f410f898610140c58be508ea1bdc605883717e2043c1f684fa91f314242d548f181ca2e0c6cc4575849626ea206c575081a22ca477c6890d86274454e48ed8d122872474c22f03c607b417048e78caa2f4423748e5901602e41b6867b001d202e01280271015235615a8aca87d30fa444748398cca020415688390f3d234e3328970919b166461048ad8a3630e2072c0e505cd2246324863f042608ba445c05b001d109e3798427160a2f321fbc3f710f521c61248b5c886b10d444548618cca26d242ec87b086b10d4221880e90931014214842d17ca212242dc9b90a8d216654f8862909f11d4629846e909721fc412888102d633e2424c71108e920ee04089e086df0f041b74839934a0a1a41bc665080a26740408c0b09aa2fc421740c381861a9a41ac01902ae2512411c23d17b22f6c132815700ca007a410cb2f0395137626e8811865e1b6a213c6af084e1ac2405c39f02b920261cf85c2900b199c121828518860a2a3fcc6c30d7e0c542fa85308b43148c5fd4539804a02e42378475076a2b2446e84b305ce03742d08539074600340e54539873e14e23fac68f0d2a233a3f7c69504722c2a3bec6610ef91e2e1548cd08b9716642e543bd8c8e0ef4320477d86621bb430b86d8810b002404243d78dc60f5a2f1c4e5195509f6082827c8197178c06547138a461e2a368c2af0ef913862fe8712894f19c436843b78cd63102186c619061a14745d689a90cd61b5c270802b042e170c69c83b7134a31a42b743078dea0c1c2538c9c87171a4c1c545a181761682001c6b90005021612380848d5708f435547d787fa35723e8c67319791ece337895a84fb009413e47a5803a320a3d0c57318211e5611e8aa28267136c09944658aee11920b0c01d02c11e3e0828d2e8f1719646d845638ce2158a2c5c00d0b151df61fe8aee8577126c15d40838032020a3b7c50d136d1d461198d76817b02f45fa47478d1e272a39ac66b199d1c4e0fa8b3e8dff19a44ed46eb8ca6336a368c52113f91b3e2668cd48d930ffc63846c78cd2312235bc29d16a11ad60c18208874f14945764343874e0d0a348c24f1a3119363398cc68c7319c446a462b847e32ca313c5150d6d183635c8d3a8bff0d2c5e045fd83ea2f3a2f9c03104050f6e32483db07e1177e48e85588bb3101421685170bae197c2a480430242003a2e5c2b50d0d16c62f485468a83053c4a1427b84f61b7a148c291101914fe2bb8bea8a6f10f4406440d8afa20b21d6c00b081a0eb423a4085810a2f7a21fc405087d063610d818c8a6b146c56844f9847e189a134c1eb03da09a2273c11d001d1306332849d880a127421644b98fe62a72256c00b0111127e4f18864893b10a45f283c48927344445d43e9912217dc44b433987fe126419c415982b21b721a3c02f0dc20d1a1e2c46b176e) (ReplayFast.packedGroup 6 0x164c37983c086871bcc2c98b8b0bca1bcc2c9864913d6275a0d8c3cb03621d743c18023097e0d0a2e4c51d0b910c8e1db832314e909ee1bd827a8a83003428d854086c30d8400f422f83d608ba3d4c5150f51134e4f5889089a31344269467f8cc21bbc33f48f18a2e175c59644d389a600aa095c8f101ca04ac480490b856a2cda125c51710e2273459c824b126123fe662835a83d3009c0f44785851e08c45098785122123f611e82e68ca308e43288b0291f719642de83e10b810cfe36b86d914fa0cfa473c3bf083d1e4e1938b948e3f019c06f841c8957241c37984ab1799105601380290675094e3d887930e3e253c129841491cb0b9c17080fd0679237624d809490b314544858bd70a91017e0e3805e909f180c18e86c09093142c5a248378de2195463048218a3e0dec40ccdc909961b2e67486cb1b9107860f085150c4e161c41a801f10321acc4d5481987fa07823e9cc7319711e962a4854702ae266a359c06b0873129420e4289851210e20c2c02b030a2a420f9c1f302b50e461c884c083c3078440c843d11251aae6668bb9134a041453840ad815a11ca308c67102f6163c02945ef8c2617ba2f8cb67086517be308802a80a71474029456d854a1e7a26ec4dd1302133425280871741156637884cd0db913a61df80df09610f16223880c818f04dc0008bb504aa031c58c420b8d7e082c36143c18d5e151c1df89d6860316fc47f864506aa0fb41d040498de601220f4c0290679047e20c841d078215b2024c3010d6607a408f802f093201220f4c3010d621acc1e18559047a00240f484e9003e1e5401e87a483d3006406e82b0823f0c0435886b30786156411e8bbb03d21efc00f83c501ba047c1584559847a0c0435886b312ba17bc2f880d31b36053c35543dd899a0f721e7c9c30c020f3c2ac44578d2e1f4a1d5c45707561a8a40ec4a308391e7633285b7056a26ca3b8c2ed083d1dae20f83bf12951bfe03f807b06da003a365c66f084a040c26046c78cca2752326c2b3014201a45bc40d7856608ec50c879f01ee035a31ec9910ced066e2fe80df0a460efc1a5819b003d18d62008363084217f42a64621805e21e230ec3fd1296107c1b284b08c371364519412387fa199405081230d9a2f8c1df84b0897325bc25c4619803212c2306cb3705662e5c2db460b88862032187c30f10c517663f4801e8b63221423e88768adf0c3c58144f3805208ba26ec4cd09e5129e5978c4505c50dae1b584b50fc201cc26e8d2108ee252c02584a7130a15ba26ec4dd0fe50dae34483fd0b62012c20e847706d516de406844310f516c63068ae10ffa1dac442856f940620f412b82f110c513763ba84a68907120c1e844d781ca0cf2263ca6310c5129e42c8850811300ec04482ec893b11dc30242ed87fa199417687e081130ff40448483804e040c4e28ab081130f44044841d001612ac1b444798b3201b63798a0e80770ff4332841f00da00ec005843f8fc23554217441b810234a21e6c65d080e139c13141098212228c4578479112909662c8826084a3196c32e835683cf0a7c11b804d04b104fe3d78beb026e04fc4c6850314ba27cc0f3825105f21d7c38c87b90a1d028603582b3191602821c6c23d04ca2f6c03581f3003d0dae57089d11a410d6e28a8ab8805f00bc1e6835a805f10fc01784c7079a0e3419a866d06d50e361e6841b005e131c556838d005510fe1e6802f087e36bc55644718b9a173c38c44598cda0cac36d42a1904a0a84406443f805e131c19780b909ba239c32a849108dd106e01784c7079a0f76556821f14610f5633486230dad0f36378802e84f71454657417d8c2e05f2017c4d704f600bc2b18094878b366c2db43b98172213a1d6c5e90c850e8e28a8b2282eb05d437f438d880a040407e80bb12c90e16055811305950ce60928184857b02ac165405b80b60c92037c23b00fa01ba13dc27b005e2d8a14bc515183d09ee0178abc82a725140a9801e84530a346688b088403120c5f9417d8cda0e120aec5790afe22ca0acc8a70dd222e2099c5810ced02ee05d8474826319b4198817d048a0a2a079c22b077102f62fe8c8081770f741a7884e805f00bc26b80bd0cd61272017c02f09ae182424580bb036e194c49a40bb8c3a0e744a0820080df0a94142402f817a0af426b802f0dc20ce43358d85091e10fa017c06f07fe135c017848f08d625ec37880bb07da29ac0ac861701e613da037c4d7005e25ec05c83ff091e11ac37880bb07de0fb41d1892d065a01ba05dc48f1a1d00be15e8883017a19ac26b849d02ba08f461b8133092e19ac64684d7017a0af4017813101762f9c366884882bb19ac26b80bd093a0af4099866b092e323423b84d7017a00bc098815d11a202ec13f841b0fe61c34106c6770af2292a05dc3ff045222b405d800f0a320d8c2d8415d826612646cf41318656057205dc0bb02620eb423a83d50c86078c0f68b8282bb090c0de8b2f0c2e18545e9414d8a3605342a44133817a135c1e640bd8cd2135c13d8cb102ba02f409985870bb104ce13d851d07fe04cc26b8cb102ba02f43348c2d041a126c5598d39150600aa106c38d1961057630c851d09ae0574106829684f7135c1ff860f08e209ec012860b0b1e116213dc4d70c36183c33483ff04f615bc28f83c484f7135c334802906fa))) (q (ReplayFast.packedGroup 6 0x55c1e3841f04ca0d8c5e4426b84ce153413545f380ae00042f946638492198c1ff865e8c6b2ce42a58547023a18a451c454d8cb618d45e4436b8a360daa278c3630a9905fe0bf8208865b19ac51886d9065a2bf2268c4d109e119fe6078c31051118b61fe8665031610bc267852d87a212b41b4841e8a4f120438c44fb808e149a24ec21f0da903de377849d0cfe133430b86150c5a00ac27d80f71559127633086ef099a1b5a1eac75b0ec5028605083918ff61eec1ea40a18f5e263429686a306b2127203bc8510cce0ab458d86850dc21bb437b8599002a028403b8887000e0e4203bcb1b0dc201dc62b471787fa1bc433584cd13021bfe62384288dfb19cc2678c228de70efc5f3453b854a2d4a27ec6ed15d205c429d43ef80360fbc1df84fc8dbf0ab4153803a8db71bdc58d46bd846204f41e7875f07e6106a2e7c5cf03fe2e9c39789f68d63120455446af93421dda355c577046204f412a876d0ece246c4758a0b0d762442183c6ed0cc60c1c1ec833e8d371bc453e84d10dad1a66086809e872301dc431407b8cde1a64674842900fe01ec1c846998cde196446c8cc48d030dec1be866f0dfd02860348b1b01421bdc5bc40fb8d0203ec0044681808203ec0054601938618045c9467d852608c407646758c022582328c9dd0d9506b628e81ac8c9b2b4c0074633869610622f8c6650adf164c4ab44f9849a0bb21b5c519001d02de3328049119a25c405b836a868713e41a1456d998a30cc39d817716cd14d61eb87a10e2d13e6017869889cf134436d44b3883a026c02e440986e212d4519440380c6197a200c02f16f902161238084879b33142f843678cea000a199c4070add0cc634a884e845308a44684245848a20ea05ac0b509650a266628dca8343101c410411184861e4a05fc23b0ad9026e2008b3280c7100404d400f80c6003a057c0af001d02d605a800e80b30164007405d80ba003a01fc03f001d011e023800e8087010c007409b8806003a01ec03d001d00b6016800e8017002c05f4009801202fa038c5b110f1016e11d80710ce615b40408c3306660cc439a8afd0fa214d40c3805b001d01c633986590cba0ff42048cc5080e13e414382850262139c195882915fa01c41e6867306ce249433e40718cba19cc27c8285105218cc199840907fa068403888370222026c14446338cba19cc27c828508120a1c414840709ce0ff432c801b06cf250c1b3854d0c6605c227cccc507fa020427c81a1010e020421186730c9a32ec36f464d87fa20a441b82888c93004c0d145e5920627322cfc87907ea21da2b7cafd085114ee3308a7289e3204401544a98fc629b400744a399ca223a0d6c671035a2d7c007449f8fea2b3443940d78cce0812042c081055a005404280d71a51119e0398c1287ef00541fe83f70d8d10d60348d94884b0204176441b84621404147857716950f3e2bb816b0ea61dcc3dd87fb032203b423283cf142901de3328081055a090c00a8285013e027403b80670221105e118813d0d7901ee03d859e87ef0acc5f1864d09e2287a123c663055a0204123865d13b23312123c2ad0e76235c1be83f7020a091c32d883887ef1f6c1fb424791ae0df439d8105107224e412282470d550fde66684250f0d0f560ff89f7096a06a61b88ab0834f17bc2b440b7816e21420afc53b0026069c0d481eb02bd0f2e017888687030dec4a640cf819e00bc0248cf6819f0124067430788ce269c1ea8d42819f2b9406788c684eb0b9c07281ca83430684662865d0cca0ab413a883b00290a6e3048291899a28c213ac3fd08120ab420d41a183420ff442e41a18cca068412cc201056e262a100c59912d9076e32e865904b1068637b83fd0add05c626f86151461033e34b88a2816f0a4441e4089896e07fa036c885159a21dc43d83a50401012602486f30f02022437980491636199c05b806d0b1a068443b83fd0d0609d401d40898de6012458d80b709520f2c21a404989460124036858d0de6022405b8ca1111d012604486f31942022402480b7093e033c036859903422234444882710a6203c43284170a020a5434d86510702076a044c0b7093e033c036858d0b3215c4183808907962224413888f10a6203c41f8c7d082e140414d80110462064c3a9875f07021a4c0b84089816e01b42c681a107ee022444743f794060c1c05b849f019e01b42cc85710a020fdc4448827101e20fc4328c7d082e0a6c008869b12650fde036858d03420222183c0b700da16340d08089111902de05b830707ee02dc37986c6816f103c37980b70adf2c6c1dd449f819e127c1fa8878893f127c43b44ab913a0fd4447449f893e199c1f986f3034201b42c68b1b0f0200ec1e5868304eb0bb413a87f70cbe1bf45f3449f893e128e37986c7016d127e379806d0b1a06846508088887b22a41c1c4431029076e24f8896816f068443e806d0b1a21fc036859907021a741c1883d104a21440b5828f0ade218c0ed83cb016d0e0e41e806d0ae216643bb891b0e1e1dcc3d78501104a21440b58c6b027a0a3c0c983830a25033e036858d0de6033c04a41f78fee128c0fb881c87971bcc25587f68783009c01286248777203421e88768687219c437869b113d068637985930bca0d0c1e086530d021abc35880df03da007c1df83bb0a9e068444843c18bca) (q (ReplayFast.packedGroup 6 0x1f24600868f05e21a9c1d7803303be1d041198709022a1cfc3af8039063e02940108001070900e64c6868f05e21a9c019874101d21d1c089844d004300cc4c68c0103be1a3c17886a7075e1c743ae87190e921c2439f8741046605044f98203007202ac01080e704f1013e550868f046600cc4c682f10d4e30041d781150ebe077c272876904ae1044052850e800700cc4c686e31802077c34782f10d4e0ebc3a08769046611a41b3829d0e8e095c55085d50006104402740a58066263460081df0d1e0bc435383af0212149a051cc73129500ce0d5802d0f9200ca036c0631969013e226850e80671da411982f104b629843a0898d0d1e300435383af0192013c294803300da1c242ea873f0e66015c14f875f0b4a0b1c16580e7006202940554003931a300401687410d1e08cc3af80030b4a03a2036c76904660bc412d898d0d1e1a9c209876904660bc412d868f0e82263460081d70596028c019804f0b8a012c530828d049e015c149829f0ebe2c2427f885110ee165403685490a8e05241b182fb1ace01e44064057805a220a019c76904660bc412d898d0d1e1a9c06484771802012c530802d0e821044019811903ae2ca416580e7089a02ac39e873100ae0a7c5a688a0823300cc20883f3019211dc1d7804b0e121ccc02b829f083a224a046c24d1acd013e3b4823305e2096c4c6868f0d4e0324530804f082200cc08c808d00ad04664c6868f05e21a9c60083af03561d04119872d0e661ce438487ab03ae2ca445d82cb063e1134055404f8ed208cc178825b131a1a3c35380c918020ebc530802d0ebe013c14f804d116e141c096404f8d1e08cc3af898d1802376c2ce876905e2096c35380c9075e29840d5802d0e82093c02788b7117617546e281d716522c2430882cb116600c4286850b0e0a1c1c39f87330eba0464052cb9900ad013e4c6868f05e21a9c0648c01075e1d0411987ab0efe1c2438e873f0e661d742f9820308fa013a036c6590caa19740318149014a33c2027c98d0d1e0f2417886a718021d041198411009e1d7c05580e700d9046618e831f02320af2036c0e90e8e01b408c4109931a1a3c17886a7090230041d78741046604240d9427996ee03a20d9c1150ebd06ae0d986150c1e06ac02a802f04660c2c24e898104f10c2e642805484f321fc2cf8b9a83670154378829083570154378829b110104de30a84df0db9042622687b902261d4202ac02f005a263434782f10d3a015445088990dd212b43534055805a1a746c2898d05e20afc3ec887a805b015443e868f03562634016805505e21aa46ed81370dc21984084830d141e0c8c1fe885110fe166420d8824835700b411982f10ed2042433081370dc211dc4a587f70d0504de016810900aa1d044c6868f05e230043538ddb08ee04da08ac1df1986045209bc6610dda182436c831501d206ac29c8604805b00b44434109805a221c09b80550e82263434782f10d3a03dc33081090d5228942e28ddb0dc2273c30486d9062a041407481ab0b7a16fc29183df00560e841d88b7a826f00b41e540a58356049451e82c680ab1da44c6868f05e21a7411980550b26283c34286e1051a3004353895504ae171423b812f0096152432c8515083a025437b810880e324440b585de80ab00b43308886805b0154016876905e208cc37b80a510fa164c343828d12aa095c097804b00e1029601686f70ed20804412830b0f9501c62c9856f0ca6195421c8944805b21ec02a8741131a1a3c178869d04661b945558c010d4e17141d78477005a14a4038812f03be153c478871d0e96001c0c78141095a044c3cd8cd880e300b42c982f10ed229841468a8c805b21f44c686e505e20afc3ec8879131a1b946008ddb0d1e0bc4353847700aa1da411983ff005a1d0c12d402d931a1b9460085c50d1e0bc43538477071201541ff87ab0b3a0ebc55582bf0fb21d0411981370a561c74384875d0e7e080c051846f096a01c4428866716be00b40558021063e06cc074407186361fbc074803916ee01b601080aa80ab015435c898d0d3a093c15f857500d901564c6868f05e21a74052859f00e221e443b86a900aa128c28a887c814b21e4052887707ea09e427f84a385e226345cc86e108fa21f44c682f10d1e1aa42e287690b26152409789d314c102964c6868f05e21a74407888f113a128c25586a900ab171c2e885d30e821da434782f1046609e43bf85050a56029410180550eb1203e34782330a02167c3af47f7851a2a5a3fac6e90fb1045629581148fc7120431e47db847630cc5cf879e8fa328fc35147a1991a116c59787110fc11e4e0a8823b04ce173e536800e81b724346bf84af08e502b648680df01b602b41cf8d668b9b123c05c84c913dd127e02e841e884b17342e74249914a092424f424780d20f1a07cc247084a286439d87e901f11e3e02483a48f07024c176452d87fa1994558842f020614b23b6c41b0f751d6e02e841c8e6b199c528824314da018c0e3875b11f61cd23adc5bd0b820f841d0473586f21cbe31d82e08acf003c132456587fa252c379841e82ff1964662856502fe159a377c51f0a42003a256c87908f62212203c667048616841ff866714a22d7c6368cf3022211cc5b5802b0f1e23ca0c5c4070cca062c21784cf09591b562c48b208a9b2d6425343c784d6) (ReplayFast.packedGroup 6 0x93c33283ff00a22144528808f11020e4402b87af00760c241a6814110f9023e12180ad07fe19944388c93080e29b446e811119190146016869d074a21fc443800710c61a24412809510ee093c04780e310fa095417b805081c719942c9824a811f209443f816b051e221c016869d074a1994440884b14a612d43e0842d0ef2119a028c28f0a021af2026c79d005b043c07b888710fe092434486650be21bdc5d8887d163a2094206813d002201341fe802d110200dc2fb87ad12d22544362840913ed00b633286f70d060a3409e8501163617c407b88870d12093c3cb81d510f2218c01682330f961d4c3dd8767032619d4232877b0e36059c4708746809b0ff433286f70d060a345d888250be221f409e80f7110e093c028804d0d7617dc25c888103aa27c2028c6f71762209458e80110cca1a0c14685f110fa04f428080f7110e093c6ed85d303aa218c016831d063e1d4c3dd81970cea2852026c6f71762209458e80110cca1a0c14685f110fa04f4280826d01ee221c344824f14261eb43da87b712a21f0c39b875712f219d4544855308ca065c3e5805106e20dcc39388630faa03ac07181d510f2023c440804d0b5223e437d838703a21c52087c0f7110e21fc124868910a2043c412828f0be221f4206850104aa0bdc35e869f0f0a105c35d83f304890756332824314da094c37b8b1b14a2075425084a518e62f9c55981bf083e2d6417482e7065207b4649830084a7123c5218b6d07fe101c4d88c90821f093c37b810f17620962124c877012b0f2c04a866504a61b841ae4095856a262407b82530dc21a74207824907a60254206887907ea14dc045883d10fa209443f8501027a253c3d6871b04622cc21e9cb9713110ad61e982b50a6d0f4e12986e115810f3e32c842f085a132c5f843b9838a168a129c2531312199437b835d93aa14da04fc5bd1436191203ec10d00fa027a129c53704a61b6c4c442539312199437b8b8d13121bdc41e83cb0d3a103c07b8249110e2e5c2e58095081a21fc43e88790a020fd423e83b90d4e1fcc1ae825284b3199412c43cb8be226221e4c2390ea6115c44043c789fa218a1e0c6ed13290e4e376839308b1082e25b89690e521b0c1058c2b08a6039c39343b98a020bdc428882504620a3c09e875f079d0ec6024888482232acc0df8cf30b7e04441ce802a84c300ec53684f8848b14043b68a0a809f01a421a804f0f45076e1188245122100ce28a826112ee18e40ed803305f50c961928bde8673085419c43af823a061a197c025065e084a11fc23f17f10eb62c98b3886ef034407d42ef86ee2a02096c65902590a7614e813d12e60bba176c6590839033604c80cd1acd0956280813d04620a3c12a878d0d561da42e983ce82871b940a142ab8c0a0bb44a5415f8b220aac0ed815e87330ff43f5439386561df4231810301fe2012128c25112050e2614a891085db120c176438585f609345ef43678cca08f40e38402848f0acc12340d781ae0d8c36f40d787fa1b7c06b84f8868f007430c430d847e148432f430b847614ea178c2af148d091e03482470c56018a093c0290cbe049c5c041a786fa069a055c65d015509ae03482af02aa09aa166c89107b613cc1f841eb80320eb40f58944859714543328634858f0ff403482a5078d09e64ee85ef08a200aa0fac10313d9056e006815a8273146428d888a820b04e417b87ce81b70f6432140bb97b20392056c3ff004a02e4056800d058e036c11e8213020a040405d842a81b70b1c056800d01720ffc0fa849916b627bc06d839304f2241c2f641f5858e02e401281f505930ffc5b280bb156107d601782c70b9a02b400680b9004a0ffc37c8b65073202ec30d86570cde0f041a381f505ce2abc0f1864083eb0b1c01785cd01720ffc0128b650176186c337834707820e6437c81ed03ea1902163c0ad07fe202c1cf852316b632340df8dbd03ea2dfa08cc093083d02b605c80ad0732240c59781190ca600941ff8dad0801046605c80ad13de12642e68903073200bc16486f9058e06fc08c81ed0bfa0ffc23a865f0a3a16cc1a38640859302e4056839912060cdc59740ad858e240c1ff81050206116c0568b5a858f0ffc01384d907710af646589f3116d02b605c82e3165e0e5c33d80ad003d09e6006802507fe32340e58b5b08422dfc1c989071889096e45685e50169091620d87728407164c4dc87a483bf15fc2c2882c83ab10641f78368806f21fc43e88250a7e220201ac0fb085d008e3a0823911c62b5418d8a9f154e03b41e98a09004600dc01a875d0ebe299c16681d50b4d075e6ed8a9283671bcc61b41ab8ce60aa41224149970e155a0a0c8ad09f104b628d8519093d046601280270e5e239208ac54b0692250a089cafd0f65042633480c881f31964662811d0a9103a6290849e81931bc434d8a7d0c2a1342062ccb500ce1f4a052c0a5015730a40a38062814b01a461481511969015e1fe80f8809f04746194039801e1072019c34f0c520d242af4021937217a46f040038356221c0d5802d131a1a3c3e48003031e00cc1e480208007015c4c6868f05e200b40d587c90d4e1da412785e31612001c001804e8067015c4c6868f05e200b40d587c90d4e11dc3a087690466063c01080c515420b24146829f0d220c544068b5510ed00864c6802d0356)))) (q (q (ReplayFast.packedGroup 6 0xe545264035810a19941fe887100a206fc01a84191296024c32d8903069636f201ac66500a20ff40428035060606fc00e804d00c22cbc32d89031b7a23d40cd834f096210bc214818b023213b434140618cca01441fe8085006a0c0c17e81bf003a21c402682d514da27340478060806b06fc17082e50cb6240c6de88f5069e00d2042c3fd007601442d784e105ca2acc00c8bc5023d00ee028804d0cca14c40318085037e071406588790076196c48180d70b8a039400f87e906c60d242178429066614b40818b670f1e019c4a587bf16ce0d643328885119a069c0c2887f0fe621f420685011a3d03961e1848481af16ec46d83950bb100ee33280510a62013453684030a3a00ec0af82aa8077014406b82e30a62018c04281bf01be007c1df841f010a19940288531037e035c17180df003e0efc201851d00c629b4326805d0075035e042866500a214c40318a6d037e02bc01e801f11ce19940288531080629b401e82ec819707140df80ad0916323401583df16d6279c16f85a0810b01442988665010a023c32d88091205023e5368cf305d1021602885310cca0214047809394da00f4174408f811e014429880630cb6240c31985c2811f02140288bc501262acc29889c90b7a2f64483865b0a4600f42534085811e0214049c3c3076a16fa042c051011e2f14042408f80a214c40f64085803e06dc028801f02c214c4026865b0a46145c44d82ed00c306b42584051809a014416e866505b629b4030806319e600f405780fd01ae2acc2df8085074217fc1da8420810b07a41ef893680a30144030c66507fa21c2028c08f010a0134332806300a229b429182d9066e035c2e1834b069e0e6c30287e9083e2ac4217867f1256138c2768093145d0146031808f010a19944818dab00c216e4173804900a20de41d083df139d018603086ed00c2052c1964061829619940318dab120601340f4805101961efc072802b02021c4c03085e116ae0b442df40e5842e039448485be80a301340f4866500c61794481808f010a06b4120833700a109064818063009a01740af8d67068e040418984d6835b018c12c815f16d2127a0a5c04d066e035a047c3fd0cca08f4536804d10e219e451d864d1ace040404780d7029606fc16882b0829723f42df8c7f17b1035e47b8b90811f16e447e8bd9076a0ecc21040858cca0ffc43880ad005e013419e8b91010a11cc1cf8dab02be147402682aa810b19941ff8c8d048236ac095851d0bfa2c0422e8436809b19941218085009a0ffc06b8a6d035a023a06bc04d0092090c042866507fe197c06b814b055a0a9c191854d0ac90c8e0a582a7009a035c1568243010a19941ff865f064e0b245ac856481af052c0268243010a19941ff865f0a2a035a0a5c86104860134042866507fe197c3428a23084e181420f87e9191a0c8c1a9855b17e20f8c1c2899d029630c2191c085009a02b46c08ab1064e136a189c0df06250136191804d0761057e031875a80ef242c0af404d865e1a7419288871b22013443c8693010a09b4332834d00ee26d41ad84b710f2221c349869d1b22376c65b87fb0d7e124c1ae8443102d0d7643c847b0d3a221c6c88a5d0fda25a40ff838286b729bc6ed88a7115622a441580a18aee02821a6c04d0d3a0214121866514da0d341ad87350a4a13e4042834d0d3a0d6c39a85250cb219941218a6d009a127c01d435b865e0214332824314da1a7419285db17860e621a6c32f010a0a9c1ad834d0bb62f641c6435b810a19941218a6d0cb219342b2434d810a090c332865f06ce23ec31d82530ea90cbe192887b0cca164c5fe804d137e001c13bc443100d01361928c070d3a01320d3ca9310f5013633280850b1a2ff412183fd009a19942c6868506520c9c13b81a700550c965cb86650ade00b41928c9f10850c96294808507fa294464f8b970dee2c6c01d83ef17cd0c8e19583c1072502164308049110a021404a86f7172e1e04016883e810b1994042885c864302541d8416d953217042de88e507c21cba08bc5d70a2e16f42dd8c5919ad008e2928c1c800b05b408b80050b5900064d1823900460004504413986d614f46b240798a361454329813900f20a94192431d80d2353a0bac52102e90c0628c84f0846f08dc38142f786422fda004c0d100110ad607f832e851f183c0de405780ae1cea036c23f00d909861fe890306b5095632084ef0c85094e121872f049f0ddc174424b843e3622103c231154d03be0778207130509160318999007107b6031841c83b71404300853483ab1bc408841d186ee0b820cbc6f10d9d064e28687028073018c01c4171979212a2087c47f021d050611d85c8822319ac0b88a7e821f1a343cc87f3075503ae09c8afa81c7187c57e405783563312026c54d083a013420f40518056138c21683d10e22107420f84e901c901361df84b101a62452003c09510ee19940268825000e1bb4617868310fa0a3409e8051006e1edc4bc87cb078d014633286ed0d060a34617887d10fe182436c831507fa0c8c0ed8850800f0134016869d074a21fc443800710c60054071887901d620942be809510ee093c33283fd00a221c4428824300ae0982075c02d10f612dc43f88250afa025443b884b10a2015c30540e3809a00b434e83a510fe221c0038863104a15f400a809510ee) (q (ReplayFast.packedGroup 6 0x6f43148458809b19b4121832b0516061c3078afd0379011e336824306560a2c023865f0252061c2ae851f0ac202d40de802b07b223a43214047800e19b4121832b050a0a341458163003a00bc43c8047030e29bc0928a9500120ba417580ff019206f422c85f50dc2013446288b7117e20cc15e85770f7a1fca026ca6f026616043ef87e5131a246c2aa88c103ae22a2023c243065600bc3c38213008e01d40e582e101a2013203ac32b0f0e090c0178019009b002c15a828e803b0134121832b0cda0a2c03b8a951006085455781cb003a00640f18243065619b4145807517de054c32c851904b600ac30a80db037901de121832b0cda01341458077024a085416b821280ef090c19582e901a219b4026828b137201dc57e8ba301f210b203bc04d01a219b4121832b051600bc01480250262060c0058cc51ac501d633681870c1e0e8c0de83e304fa00aa026c32b048600bc026824f05c10136026832b048600bc0388219037a0934211851917fd01c610981cb003203ea026c32b048600bc024c04d03820122026cce70011012657e81bd010e329a004c2e100120ba2020c0070bea232c336811b050a0a2c370828d035d00f602c8d66807700ec43c868d110900ee01788850d12221a019c1c5064e03ca016c559026e25d200dc6cd077e0c7461486d117b231ea003c03b0b1a17ac00d8863000e00b43c787a70092221404a887700761634003803d00ee00cc5d8403d805a1e3c443801b009202dc442403b8092221401d800791a61834003403784be173a01acdc903ea33a2003c049110a025443b8049002a00b40038123087a00d451186ed005a00da01ac007005a0a9c4288035006d001e01e802d0036001c420884518ae00d4376885114460ab413b40078092001c442403d8092221401686e10f1e21fc511803510a20a9c01dc007107900b600d88630cca03dc1d8809500761b8443b8b970be20804016887f10fa2094341883d0a020a3415982a710a20c3c11c89110eee0aac48d84a118d60dc4316403b8762025443b86650dee1a0c146803d193e00ec428403d87622e5c016883c80771bdc511866512ae15c410085f1172e0ff400d886307621a3c07b888704da08e418d87230076263423b84a11a420fdc316837110fe006c431823910fa2034412850102d61abc1c440378f1e006c43185b707ee1e9a01ac035006d00ee1fe841d0c0a1e0c15540378bd616644124035806e00d425a87e1156201cc1b8816b031e006c43182390cca1bb46178a1114de10340a44037982a00d601a80f70cca273c3768609076e045c36c83fd15fa085c108853903761fa45594035876203dc43d80370afa00d201bc18f000e20341fb883c806b05ac01788790036218c0458295006a0044440803b02d6063c01788790036218c01e85f9185e1c84392876110fa07643a983c90f5e1ee409a8036807b03dc34e802f04da0aac1a3816b031e006c43182391a4e1f043ab8779032a09cc488822300e60c543f0804115fa00340c481cd0c2e088201dc01b10c608e40fc85fb062e2bf40d48070806b08e408380750632029c139877501e1006e01e887d0076013400d803d009222146ed84fd110e021401a8a6f019e023c44080a11049023e01a887e809b023c370803d141e15c4026887c811f13f444380350036356a026c049110a13f444386e1003600f46ed8085006a29bc067804d10a20afc511828d110221fc0038825107a294c0b586c70f761f0440687af0f8a1d5c008852f08be16ac0ca813503f6089c1ea8946810b021433289711079021623c8885006a001a01ec03d0761014618286ea807b0924332803d001a14641b18051048e23541d64051807a0ff41b1841f0fd214641018c0e807b0ff433288ad007901061fe8040807b00f448183fd003601446e1841d010a006406f8274810b0ff40288dc30ed6007c23683fd00a2370c3b5801f010a0c1402680930b26023a049c66508f2165c4ab861c810b014418283fd1b86004c20e841f0ed600f448180350036013433283eb14aa1e84164840303ca0634108853d034a0ada028c3fd006a0106332843e807b0ff401a8051007a01043b8405187fa19944564035806a171402885150076199436a8363120630d2028c0350036376c1d8403580a200ec01a85890c1a261c165836304c100d65cb80350f1e021443c86650b1a1a1402680510b1a1e2402680510c1a0adc01d80ad0cca006c2c6803507fe102c049802b0092240c679812b093e198c1bc8be6812700a4093865b0a3e33cc2b5408f8cca295a042c01b019e18340248885010a1a8c3f987b100a2220443e8825107a160c1844085809222145cb806188f621ea028cb970f3900ee1908876806b19942c6860f0ac61bb4574833f060e07bc2ee864707c606742b4401b8092221404a887700760144026866507fa21c40428035003602bc049401b87fa1fa400c801b0cca148c1b1834b069214b46ee842f08520aec0338cb5066601fc1f384e2806b021433283fd10e200ec0288035003e1dac030808f0127240c2da8daa811f19941fe8871010a00d400f876b00c200ec2fa8a6d0a460d7c1ca823d0c0a0944177890f1bba1b2460787bf18e60dc41bd802b10f2221403f868d0fc212d407188870f1e1afc46687fd081a281443e89af10fd018601e8a6d0a46) (ReplayFast.packedGroup 6 0x13940b78031107a086403dc40f0cee1f7c001811b0052042443740318062031c5a04031815a027c018816500e208642c781230b6e01ec0eb837d0192184c0e940c78062059204fc87d015a0864018883d02ca01c40ed80c70b8a376c28e86070b7a16ec62c8145013d076e01880ad1b3e059610c8143829604dc0fc40918122326a08cc0ad1b3d031e0ef803b081e19dc3e887df0f5e26343d586a5018e0be4220850e818f00ec0a18533105500c643e80c7015a05bc018883d0fbe26342c7811900e2069c00585c50a3a181c31f8c590b7504662728219081e0ff406f88810afe046a06fc58f034219bc30387c701be07841048b6718ba10b2063c57f0ced00c643e8887107a086408c816f03be1544207882500761f4424086770fbe11fc4c687ab0e3a1d943a787150e021f7447589690fca1c3c3a28769027a248406381fd0c96141c33e89c111be00c425e82711489046641e8219081e05bc0ef85510076174c2e886770fbe2634358871d0eca1d3c3ee88eb12d21f943878769104a031c08c816482df02b444241658076174c33b87df131a1ac42e8871d0eca089c38c874f0e02171c3ee88eb12d21f943878769027a031c0c887cf0cfa059435088df0f7212f41c540c7827a07f4113819102de2bd4063419380760fd40c941858076076a058c03b0c0602c2060c03b01821ac417c8ab30296049431e818503d9086e0598ab3030908660e48046842f052c092842c842b1bc405b41958256065201dc0ad0075084e02b83af186502e609280c9017108461fe86ef157107b623b8186817307b40c380b90055081e0928189030e2f946da41a397ca06220c9c84903261d7a0abc1a3189e055a102cdd50fc90116092804500ae0322022c673186602040b180450865080e2bc886c835704940a581aa815b011c05681c882b302e40ac8186840304940a584288307060c0c341fb846a08da0e9c22b077902b602380ad03a506160c280b9192507e609189df031107de337830c83eb062c257818683471bfc51441018476051c080419f848a007a080c173033e0a1c0d1810104220cea0f7c1d3008d07b609a818883d3196c29285230acd079609485c0830b02cc0f183a70309078e09585230b7507862908a4083b32d9c66281a10cde0b0a0ebc66f00f61a0421641d182c210720bcc62302f1073628a89dc8397007c0598186838b04d40a98188838304a40c441bd8166062a04dc73b0ce6252c37e809b0852123464c837e8377132c339894b0832026c4e28205051105f632a86f1106e05f441484e681c717bc5d580e300560fb41178642835f1bf407d41ad854a208a0d5c73b07750656006851f06f633141ab4087810e1bf40abc42b06a20dfa07dc5150b0e03ea0a4c37f138a0c0420f8157181d04fe09f8149003d00460088295032906a61b08184807b1b341b18bc907fa1b345f183bf031a366c069814f0079057e16385b68273146c543413186ca35cc2a181570599040e0348c3702721f9a064c15f026200aa05bc60f052102b61fe810280af30cc10d80be800f20f40e980b7000e2c2414f887f101a03240568057010206a444084b5099a052c11486970a12221c18a85f70af21ffc36240c986e203220d4cb6700ad06961518792818f08d4063419b8d9e1372047c08f1a4103a628f80e880f3146403c40f38cde03ca0c6c4490961062e2398878831311ac43c418788de21e20c2ccf310f1060e6ef887882ff125c43c4161893621e2059c0b310f102e605c887882bf136443c4159899221e20a9c4c510f1052e26188788293125443c413f892221e209bc48f10f104d61ce88788263135443c412b873e21e2094c39710f1049e4868878824b101443c412387fe21e208fc69d00762aaa08dc68b027d04661498206820f0d0c48241038dea07da01eccc5007903fe337827a81fb16540a940fb8ce209e2074c65901d103e615287da81ef2d9c3eb4079979201e2079c51f199103c632a817e81cb06ac2b640e38ce2114206fc51d05a502d615480b481b719bc1c0405582b2015203bc27f00ed035e4cb8076819f19a412e40cb869233aa064c1ab198a235a05bc28d000e2c2441e829f101a02d604081ab198a19cc0bd84310502196c17d837b1992092c21940ad810206ac662873b11ae2d9c0bb878b015a085c10f865b05f60d3c2e140af87ca0874312821f051502b6339808105520a1a053c6950d8500f6182803c800f001c68c40a1800e078204bc007012d025600386e68127001c6c2408f800e1f22042c007178d01de00388c480eb001c15c4071800e1be202ac007116d0126003859a8073018c00780391a96107a017c98d005e21e44f887f510d201544204029800e00a4441401b8036306a014c02903a501060038299110500a6378829a803b090c141854c8017376c0d34009803a0cac121866d005e00240128029051604c410a818305c20ba427d80d1001500a60038009005e00a41958253043206f42668b3a8013090c017832b00120124020404d94de04cc3ef87c50b5620c445a8921108d0106109807103a100260048afd000e19b40648d8504860cac14282a9051605ec146801d005e21e40de86150082376c0d387f30e1a011c33b87f10ae6292a020c8b900822302023c00711050026121832b0cda0a2c0178047009a049400482e901fe))) (q (q (ReplayFast.packedGroup 6 0x36c1fe8113004a05e44f480d900ba025a010c0cf16922af2004c5b702de2af401080090116000c41e80290c42103c03b8a4b006615e46ba87df131a1da40d3803b10a208c42388b9b0e621ee40e786b71049008608c8a4b157a002c2ca80030cd600a41fe812d06ca0d8c028801900ce1c7c4a5847701a600b44818020805b00cc4f88579026500864568274801305bc0018029001200cc01781648023009c01640038016000c0f780110042010c1dd405986522eca021c4cf004a161c3378515021a01fc0ec842b0b16045400a811d01320a5c60b80dd02c613da010c00b0b0e073433785150bde00ac07d84c106da03c45e5820f002a01d401083ba807f161c32180cb0f5100862c380db0cde1a0404e842d00b226e412a40118b0e19bc28a83fd03420044267842d01ea317401081210cbd00862c38515100203a431b40118b0e0734337836d11fe161c33781cd06da17bc0d083fd0a2a00fc02180a3129610b427581ea8007011c44381c9107a21fc0f7800307fa1bf40428091004215e40b7807512a61f744b482250af2254c3ee88eb12d21f94387801501c22144412810502d60bdc50a8c13002201cc34c880c804307bc00580870789000e443887f0186000c0f7800b02de0f140e483fd018a008404d80af904a21444408579040a2c9a04dc517192606da010c3fd018a00841218673142e2d24040809b139a02bc5b384eb09da317a061c1ef078a002c04381c8811f15e45b840878b2a0ff409c812d094212941b18050804f009c26780868007011c0b7883d110e1b8c0018477012207bc00589f1011e04cc3f685710406144409780d5018603a6252894481ab08cc3bd896909fe194c28b83cf01d2041c137844f061e1d1a025c6e312a604f409987e50fba0bd448d896906621092001c83d010a012c461808d10ea000c2bc83a8809705bc025886300061f7c4a980c38af218ba025c9f1010a02440f7800b1296012c04d8a03061e095c061876712d21dec073844b0e8e218a04dc3fd0376026a05cc43b07d102460f78091001614542c380b9024a052c33780d50776085c09b8711030d035609281ae8173049433788190d02085a048c04701220722056c43b017102460f7800b026e048c056894b0296059c07e818901aa03145f2814d012210aa0b3c137015a052c1034139804212cc2ca813881ab26e406a863681fb04dc0a581230966081a060c445018101462ca89b901fa04e4028412d87fa04b43f4885a82cb1f7c10641638c6213d2056c67307fa04dc0a581a30401029e25f80a68017002c023403d815a00f201dc03b0d61054e056818c801302b40044145815a0fea000c03b000104f601d87d0827700ec3004133807618f208fc0ad0b61030e01d80c2823702b456c4085815a0212076c03b01d9042601d89a281d300ec38d40e780762b82064c03b0d8101c60568070818f02b442f40c1815a206a05cc0ad1129027e05688c0812702b4457408d815a233a044c0ad062101ee05688b880ab00ec354401d815a21ca00bc0ad1172229c02a8a92801721f4005887f002e0074019c0ad0125005e0568017005215cc41e8621003a086420786770fbe22144c68ddb1526046c4554017803a002c525801d0432221c41e80ad074a2214019840f07fa005a019c5730cee1f7c4c6811f10f5005e43d803b015a15cc33b87df131a14043d7804d07ae005c3c8871d0eba1c6439887dd11d625a43f2891b030a19f438a8003016218043a287690976291436181ff1102218c42885f5062a039c0da87f90486022403d809f104a086c01982e3165e0c4c05c4089807602b4001886310a2090c3af808903f6086c1a084a70119027e01d83f908f60e3c22a407b8c9e0a7403d81ce811300ec23d820a80f704f43b7851303ce0d1437d4005815a00ec46086010e4a1d343858791118e3544044800513e9018e41483ed0335007603180ad02de007410c808500f6221c01d85730cee1f744b487df09ca103c04f8123026e20f4001811b10c622040ac821b030e062c25a815302561b0c01589030771027e01d85730cee1f744b487e51236140430087df0f5e263402688eb09ca103c018883d10c6046c35888810a6a038425f867d19261fe4428803301ed01ee005887e809b00ec2e986a503ba14ba018c03b0ae6254c3ee89690fca246c3ef86e300460bd43f1402380762634371810b0ae6140430083d70a6a2c7c5d4401d815a0214443816f107a00c400581330fbe16043ee88eb12d21f9448d870f043221fc412803b015a0ff41eb80b1131a1eac00187af027a284c28985c506b2218c06081850e02038433e87631926214411380230ce6064407b8163064e007420f4031815a05bc00584e50432103c01880851bb629bc2c0813312421f7c08d8830806300ec6ed800b0b0221344228847103e318c371895319c6291402687df0fba05a40b387af131a1f144b48c8f02762a742d48a4f058206c2005c0ad0016024c01880638e2e0862018c0ad010a002e0058d5f001600c441e8219015a22e4084886b00061f7c33b857103be0ff42238813099a075a005c09f00f6002c2b880310cd20864307817500c6036c2db811300ba2f2c0748d4b05d9002e005807b843200c40b7857f09ca01ec41e409f83be027c005c16f006219dc3ef898d0c4200a4005409f83be) (ReplayFast.packedGroup 6 0xc2c0f880a2800b000c11e821b000a002a008c021001b2af40068009000601a4000894b0d9a0efc0a98d7306d200640ad400d957a000c004807100d2000c0918001047a107420f816102fe2f9c1b48d73003e197c00681f304d219bc02483da801f0ca403740098012000c000823d014a0722005c1270316002c09480ba8013002455e40058006086c00240098006000411e8012800b071c02f852517b2176c0f24001800a0eec000800500820a8414680090b6d00160008011051a00140078ba500b6000a008c003001e09ac0e4400f8002003c5d28005032e2af40018001001e2e9411d828d009d003e00280290392000c0b78ddb03de22040088069015632d420e841f05e211dc1ac82eb00aa1fcc3d88ad710f90016002800e802f19bc03f8681060a17bc4a64005800608ec00b8001051a0014150879f00ae30cc20a86ad030233140408671132600ca002c003198232fc00284150939005e00d800f861e221c00081ef174a01040b781c900060294055826b00d2306c36686571792028c1a48429045a0bc425a84cf09da13ac00b800e8037000400d80230542000c02b80bf004e0cea011c01b0046000c07283ba8047006c000828d0013000c1fe823b014a1bf4359800904c60224116864902e605dc07b401b8036000415080231579006e55e800304762794009c01b0005003e17586e311dd00160018671054605ec65f80b501e6004c080824c800305bc00780050002161c00185410a2a331407f8650805701c426982cc801f000c00780050002161c0128627003e01ac05083fd196a00f2007c003024600040028587004a189c00f806b03a10016015800f0c4200d40ef80050de202dc00040358056000401a8215157900d60018001005605d42c7860f01b600e2015c00f010a00ac01a87df002219da01acddb0f5e220443e88770a061f32015c0850022000c00083fd03ee003c6ed813d08ee10745f1803904220dec11d8034802315fc43e400f8392000c000860700560ff400781df00221acc5598036802300a404286770fbe2634000800f0c0e00442e28036801f000c1fe866f0052181c28e858f01be277402981e101b601c41de8bc9001e06740cc8266806f000c1fe866f0a3a07dc0a085bd02e20ce4079402b8006000401586070a3a19bc092803706de065465740378006000428e81e3195d00ce00180bf186606044d2888b1b1d00ae0008003024a19bc303851d00562b4c0b880f301b604ac2c78339127d00ae0a08002804b000c28a8834802300cc0d340018002051401581190003000c01b8025000219ac01d86f1099a010c1fe8a3300221acc19a89b902921f4a021c037077500463788063002100ee2db8037806e00ae000802b039100de001802500021884018c03d157900be52c8002804b00940e4402b800600ac378866b099a1b345198335138900ae001806902fa10d418581f11969009600080290e2e0004310815d000b00cc6ed8061027900060b7888710fe000c002830f010a0004431885104723674412872b007635c2002c87f000a009401588631102047c2bc804a804b000c0028085000214a42ce872b0056218c43b8825023e0fd42bd8133027a254c17982f50fbe1f7438685d512d2043c1128025066202a416281930e4900ae0018001058e0f12002c00508c200ac002862e805700bc272802b0af200c2015c02f006e0c3c04280010a2e175c015803b811e1ff2015c14b024a139426380e7021217d430181e30b7a16ec4c18129026a038401581c3037204fc0c1801e806f00bc00281aa806302144a987e50fba246c4b48107110214244fa8ba7027603ba017cabd000b000c091802f026e2f8c002402f910e00bc2bc887e805f21fc017830f00e2021400089530fba25a45d380c90bea045c440402f8006057c000402d8af2161441740058296001409b8206803b215c00140018002072200bc5c51bb6324c322400587fa04dc002894a800300040b74009800605440a38c73033d00064318001110e21fc018887c8003050c000400582961bf46968186800300140048095013e0074046807b0126031c08d85730cee1f7c3ee896911d603245528445000100264318003000a025443f887d110e27944288573183608e423b800905ea04ca004c6770fbe263408587dd11d625a43f2891b001206140768854800b025400b809f011a01ec04985010ae619dc3f287dd123625a4058800500460302002c08d003a19dc3ee8969154a1f9448d87df0f8a09b40c7802d0009005e00b85b70047000c1098434802f000c0ae80950cee1f7c3ee89690fca246c4c682a3047600ec431802305d6375c13280371bb629bc0178016806f000c0a38673006d00ee00189e510fe011443e402f800626343d7809506ea22f446488ab009a0022011c0950cee04cc3ef87e50fba11ec240891b12d222a44588023114d00b600182a30ce608ec1fe8a6d0cbe2d7c32681e9049a06946b380d10111001e092814b027e001c0e54025863e029a010c12502961cea005c159038a00aa003c1250381000e0238007000500264c68487154a0612001c0470006002437884cd0cd6002c30786d680170024010800b0775008600180090de20444266866b0d9e0cd464283dd02ad002e38b8002801316dc004800300422af400580030cd2183c1d185870d02)) (q (ReplayFast.packedGroup 4 0xb428a8571004a00ac4dc85e700ca35cc2a2812d15790036006800f0a82000c2c38515047a002c4ee866f0f12076466280170d96222c309820f019a26e401f400f800614542c3883500d2189c5ec806c801b000c2c38515047a0a940d6867110b2179c00780e2800b000400480050392001e00180690d9a0ff4062836508d9001600280090062000a002c003000208f4004800b000e14542c38835001a20043d4802b029e004409f81270da600140fa81bd0351003600185d713720bfc0598065047e1e52003c003000208f4004800b010a04940068ba50cee1f744b480130022006406485f50172145c0db800680332e94000831510fe02bc001823d04362cbc0034013801201c455e8003000208f400580690d9a306c09881611371003600180790039002e00182af02aa03ac017400982de072400180850012077c0058ba50cee1f7c4c6800d000201a40098003010a08f423b8c73059e0bf405e8269037e1224472816d00720d5404140139836000a008c003026e048c5f1400b801a0024008800b08c2021400a80190036000c33882a500fa30cc04080570025006e001800b054a000411e80f90ce61e7c04080570426016418a8b6704c610ac1758be5127223b44a0862f0bee035a00cc00b023d004e0c086b50799002e0018069086a) (ReplayFast.packedGroup 2 0x8e0f14000800503aa000c000823d000e00140818abc800f000400281d500060014000823d157a01a44a581b30fcd001600280010012002c00380ac80170464002c00100120014005843b000e225a005cb41000b000c000823d0012002c00a80050ae200b400680030012000411e800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448801 : (runProg 6 (evenMask 217) (s2448801,get4 s2448801 0) p2448801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2448801 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),(R u121 Z2098 121),Z2823⟩,⟨⟨(R u107 Z510 107),(R (R Z4097 u32 32) u96 96),(R u107 Z510 107),(R u107 Z510 107)⟩,Z1369,Z2339,(R Z3100 u122 122)⟩,⟨(R u71 Z729 71),Z1514,(R u57 Z2490 57),Z3320⟩,⟨Z939,(R u44 (R u36 Z1801 36) 44),Z2662,Z3598⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4033,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R Z2168 u122 122),Z2849⟩,⟨⟨(R Z579 u108 108),Z4137,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1395,Z2366,Z3178⟩,⟨(R u65 Z826 65),Z1552,(R u121 Z2529 121),Z3382⟩,⟨Z988,(R Z1900 u69 69),Z2704,Z3754⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4055,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1252 121),(R u44 (R u36 Z2240 36) 44),(R u120 Z2907 120)⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1430,(R Z2404 u43 43),(R Z3233 u59 59)⟩,⟨(R Z868 u2 2),Z1640,Z2580,Z3463⟩,⟨Z1041,(R u70 Z1950 70),(R Z2751 u125 125),Z3792⟩⟩,⟨⟨⟨Z454,Z4076,Z454,Z454⟩,Z1307,Z2309,(R u121 Z3026 121)⟩,⟨Z686,(R Z1476 u125 125),(R u107 Z2427 107),Z3264⟩,⟨(R Z897 u66 66),Z1725,Z2633,Z3545⟩,⟨Z1079,(R u71 Z2000 71),Z2787,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u121 (R u107 Z2106 107) 121),(R u120 Z2834 120)⟩,⟨⟨(R Z521 u67 67),Z4114,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1373,Z2346,(R u57 Z3106 57)⟩,⟨(R (R Z760 u8 8) u32 32),Z1526,(R u57 Z2499 57),Z3327⟩,⟨(R Z948 u67 67),Z1866,Z2675,Z3620⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4039,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u120 Z1193 120),(R (R u107 Z2217 107) u108 108),(R u120 Z2887 120)⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1409,Z2371,(R Z3183 u58 58)⟩,⟨(R u65 Z834 65),Z1572,Z2541,Z3388⟩,⟨Z1002,(R u6 Z1914 6),Z2721,Z3763⟩⟩,⟨⟨⟨Z417,Z4060,Z417,Z417⟩,(R u121 Z1260 121),Z2276,(R u120 Z2911 120)⟩,⟨⟨(R u6 Z651 6),Z4161,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2412,Z3244⟩,⟨Z875,(R u65 Z1670 65),(R Z2589 u122 122),Z3491⟩,⟨(R Z1051 u69 69),(R u7 Z1971 7),Z2759,Z3817⟩⟩,⟨⟨⟨Z463,Z4082,Z463,Z463⟩,(R Z1320 u122 122),Z2320,(R u121 Z3036 121)⟩,⟨(R u7 Z701 7),(R Z1480 u125 125),Z2459,Z3276⟩,⟨Z905,(R (R Z1742 u66 66) u100 100),Z2643,Z3564⟩,⟨(R u70 Z1093 70),Z2005,(R u120 Z2792 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4024,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1144 71),Z2124,(R u120 Z2838 120)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,Z1378,Z2357,(R u57 Z3116 57)⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1531 u96 96),(R u57 Z2506 57),Z3339⟩,⟨Z973,Z1880,Z2682,Z3670⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4043,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R (R u107 Z2221 107) u108 108),(R u120 Z2893 120)⟩,⟨⟨Z613,Z4146,Z613,Z613⟩,Z1416,Z2379,(R (R Z3206 u122 122) u125 125)⟩,⟨Z846,Z1578,(R Z2565 u58 58),Z3415⟩,⟨(R Z1025 u5 5),(R u70 Z1935 70),Z2736,Z3778⟩⟩,⟨⟨⟨Z433,(R (R Z4064 u32 32) u96 96),Z433,Z433⟩,Z1274,Z2297,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u70 Z667 70),Z1456,Z2416,Z3255⟩,⟨Z882,(R u65 Z1681 65),Z2594,Z3508⟩,⟨(R u6 Z1060 6),(R u7 Z1977 7),Z2770,Z3833⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4087,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1345 u59 59),(R Z2326 u125 125),(R u121 Z3040 121)⟩,⟨Z709,Z1488,Z2477,(R u120 Z3298 120)⟩,⟨Z925,Z1746,Z2647,Z3572⟩,⟨(R u70 Z1100 70),(R (R Z2059 u72 72) u100 100),Z2797,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4029,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R (R Z2164 u108 108) u122 122),Z2843⟩,⟨⟨(R Z575 u108 108),Z4132,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1385,Z2361,(R u57 Z3123 57)⟩,⟨(R u1 Z811 1),Z1546,(R u121 Z2522 121),Z3375⟩,⟨Z978,Z1889,(R u120 Z2691 120),Z3737⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4048,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1229 57),(R u44 Z2236 44),(R u120 Z2902 120)⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,(R Z1423 u96 96),Z2390,Z3211⟩,⟨Z856,(R Z1583 u96 96),Z2571,Z3441⟩,⟨Z1034,(R u70 Z1944 70),Z2745,Z3784⟩⟩,⟨⟨⟨Z448,Z4071,Z448,Z448⟩,(R Z1293 u58 58),Z2302,(R u121 Z2942 121)⟩,⟨(R u70 Z674 70),Z1465,(R u107 Z2421 107),(R Z3259 u125 125)⟩,⟨(R Z892 u66 66),Z1693,(R Z2619 u59 59),Z3517⟩,⟨(R u6 Z1069 6),(R u71 Z1993 71),(R u120 Z2781 120),Z3841⟩⟩,⟨⟨⟨Z503,(R (R Z4093 u32 32) u96 96),Z503,Z503⟩,Z1355,Z2330,Z3083⟩,⟨(R u71 Z721 71),Z1500,Z2485,(R Z3313 u96 96)⟩,⟨Z931,Z1784,(R u36 Z2655 36),Z3579⟩,⟨Z1110,(R u57 Z2081 57),Z2818,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1124 7),(R u121 Z2100 121),Z2824⟩,⟨⟨(R u107 Z513 107),(R (R Z4099 u32 32) u96 96),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1370,Z2341,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u71 Z730 71),Z1516,(R u57 Z2493 57),Z3321⟩,⟨Z942,(R u36 Z1803 36),(R u36 Z2663 36),Z3606⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4034,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R u107 Z2209 107),Z2850⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,Z1403,Z2367,(R Z3179 u58 58)⟩,⟨(R u65 Z828 65),Z1553,(R u121 Z2531 121),Z3384⟩,⟨Z998,(R Z1901 u69 69),Z2706,Z3756⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4056,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1255 121),(R u44 (R u36 Z2241 36) 44),(R u120 Z2908 120)⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u107 Z2409 107),(R Z3234 u59 59)⟩,⟨(R Z870 u2 2),(R u1 Z1647 1),Z2583,Z3470⟩,⟨Z1043,(R u70 Z1951 70),(R Z2752 u125 125),Z3801⟩⟩,⟨⟨⟨Z457,(R (R Z4077 u32 32) u96 96),Z457,Z457⟩,(R Z1317 u122 122),Z2311,(R u121 Z3027 121)⟩,⟨(R u7 Z694 7),(R Z1477 u125 125),Z2432,Z3265⟩,⟨Z898,Z1727,Z2639,Z3546⟩,⟨(R u70 Z1086 70),(R u71 Z2002 71),Z2788,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u121 Z2107 121),(R u120 Z2835 120)⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,Z1374,Z2348,(R u57 Z3110 57)⟩,⟨Z769,(R Z1528 u96 96),(R u57 Z2502 57),Z3328⟩,⟨(R Z949 u67 67),Z1869,Z2677,Z3661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4040,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u120 Z1196 120),(R (R u107 Z2218 107) u108 108),(R u120 Z2890 120)⟩,⟨⟨(R Z602 u5 5),Z4142,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,Z2372,Z3200⟩,⟨(R u65 Z835 65),Z1573,Z2548,Z3390⟩,⟨Z1004,(R u6 Z1915 6),Z2722,Z3771⟩⟩,⟨⟨⟨Z421,Z4061,Z421,Z421⟩,(R u121 Z1261 121),Z2280,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z653 6),Z4165,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1453,(R u107 Z2413 107),Z3245⟩,⟨Z876,(R u65 Z1673 65),(R Z2591 u122 122),Z3495⟩,⟨(R Z1053 u69 69),(R u7 Z1973 7),Z2760,Z3823⟩⟩,⟨⟨⟨Z466,Z4083,Z466,Z466⟩,(R Z1321 u122 122),(R Z2323 u125 125),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u7 Z703 7),Z1481,Z2463,(R u120 Z3292 120)⟩,⟨Z907,(R (R Z1743 u66 66) u100 100),Z2644,Z3566⟩,⟨(R u70 Z1095 70),(R u120 Z2040 120),(R u120 Z2793 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4025,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1146 71),(R u44 Z2130 44),(R u120 Z2839 120)⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,Z1379,Z2358,(R u57 Z3117 57)⟩,⟨(R u1 Z798 1),(R Z1533 u96 96),Z2511,Z3341⟩,⟨Z975,Z1883,(R u120 Z2684 120),Z3710⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4045,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R u107 Z2222 107),(R u120 Z2896 120)⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1417,Z2381,(R (R Z3207 u122 122) u125 125)⟩,⟨Z847,Z1579,(R Z2567 u58 58),Z3417⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),Z2738,Z3780⟩⟩,⟨⟨⟨Z437,Z4066,Z437,Z437⟩,Z1277,Z2299,(R u121 Z2936 121)⟩,⟨(R u70 Z668 70),Z1457,Z2418,Z3256⟩,⟨Z884,(R u65 Z1682 65),(R Z2615 u59 59),Z3509⟩,⟨(R u6 Z1063 6),(R u7 Z1978 7),Z2771,Z3835⟩⟩,⟨⟨⟨Z474,Z4088,Z474,Z474⟩,(R Z1346 u59 59),(R Z2327 u125 125),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u71 Z714 71),Z1490,(R Z2482 u108 108),(R u120 Z3301 120)⟩,⟨Z926,(R u36 Z1749 36),Z2649,Z3574⟩,⟨(R u70 Z1102 70),Z2064,Z2804,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4030,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R Z2165 u108 108),Z2845⟩,⟨⟨(R Z576 u108 108),Z4133,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1389,Z2362,(R u57 Z3124 57)⟩,⟨Z814,Z1547,(R u121 Z2523 121),Z3376⟩,⟨Z981,Z1890,(R Z2697 u100 100),Z3742⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4049,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),(R u44 (R u36 Z2237 36) 44),(R u120 Z2903 120)⟩,⟨⟨Z625,Z4152,Z625,Z625⟩,(R Z1424 u96 96),Z2392,Z3220⟩,⟨Z858,(R Z1584 u96 96),Z2573,Z3443⟩,⟨Z1035,(R u70 Z1946 70),(R Z2747 u125 125),Z3786⟩⟩,⟨⟨⟨Z450,Z4072,Z450,Z450⟩,(R Z1294 u58 58),Z2303,(R u121 Z2943 121)⟩,⟨(R u70 Z676 70),Z1466,Z2422,(R Z3260 u125 125)⟩,⟨(R Z894 u66 66),(R u36 Z1705 36),Z2623,Z3519⟩,⟨(R u6 Z1071 6),(R u71 Z1994 71),(R u120 Z2782 120),Z3854⟩⟩,⟨⟨⟨(R u107 Z504 107),(R (R Z4094 u32 32) u96 96),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1360,Z2332,Z3087⟩,⟨(R u71 Z723 71),(R Z1505 u32 32),(R Z2486 u108 108),Z3317⟩,⟨Z933,(R u107 Z1786 107),Z2656,Z3589⟩,⟨(R u7 Z1113 7),(R u57 Z2083 57),Z2819,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4015,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1126 7),(R u121 (R u107 Z2102 107) 121),(R Z2829 u56 56)⟩,⟨⟨(R u107 Z516 107),(R (R Z4100 u32 32) u96 96),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1371,Z2343,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u71 Z732 71),Z1517,(R u57 Z2496 57),Z3323⟩,⟨(R Z945 u67 67),Z1852,(R u36 Z2667 36),Z3610⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4035 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1164,(R u107 Z2214 107),Z2858⟩,⟨⟨Z590,Z4139,Z590,Z590⟩,Z1404,Z2368,(R Z3180 u58 58)⟩,⟨(R u65 Z830 65),(R Z1555 u32 32),(R u121 Z2532 121),Z3385⟩,⟨Z1000,(R u6 Z1909 6),Z2707,Z3757⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4057,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R u44 Z2242 44),(R u120 Z2909 120)⟩,⟨⟨(R u6 Z642 6),Z4159,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,Z2410,(R Z3237 u59 59)⟩,⟨Z872,(R u1 Z1649 1),Z2586,Z3477⟩,⟨Z1045,Z1952,Z2753,Z3803⟩⟩,⟨⟨⟨Z459,Z4079,Z459,Z459⟩,(R Z1318 u122 122),Z2313,(R u121 (R u107 Z3028 107) 121)⟩,⟨(R u7 Z697 7),(R Z1478 u125 125),Z2435,Z3267⟩,⟨Z900,Z1736,Z2641,Z3550⟩,⟨(R u70 Z1089 70),(R u71 Z2003 71),(R u120 Z2790 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4019 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R u121 Z2109 121),(R u120 Z2836 120)⟩,⟨⟨(R u44 Z543 44),Z4116,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1375,Z2351,(R u57 Z3111 57)⟩,⟨Z772,(R Z1529 u96 96),(R u57 Z2503 57),Z3333⟩,⟨(R Z950 u67 67),(R Z1874 u5 5),(R u120 Z2678 120),Z3663⟩⟩,⟨⟨⟨Z368,Z4041,Z368,Z368⟩,(R u120 Z1202 120),(R (R u107 Z2219 107) u108 108),(R u120 Z2891 120)⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,Z1411,Z2374,Z3204⟩,⟨Z840,Z1575,(R Z2562 u58 58),Z3412⟩,⟨Z1013,(R u6 Z1923 6),Z2726,Z3775⟩⟩,⟨⟨⟨Z424,Z4062,Z424,Z424⟩,Z1263,Z2283,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z661 70),Z4166,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1454,(R u107 Z2414 107),Z3246⟩,⟨Z878,(R u65 Z1676 65),(R Z2592 u122 122),Z3501⟩,⟨(R Z1055 u69 69),(R u7 Z1974 7),Z2761,Z3824⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4084,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1322,Z2324,(R u121 Z3038 121)⟩,⟨(R u7 Z704 7),Z1486,Z2464,(R u120 Z3295 120)⟩,⟨(R Z919 u3 3),(R Z1744 u66 66),Z2645,Z3568⟩,⟨(R u70 Z1097 70),(R u120 Z2045 120),(R u120 Z2794 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4026,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1148 71),(R Z2142 u58 58),(R u120 Z2840 120)⟩,⟨⟨Z559,Z4121,Z559,Z559⟩,Z1383,Z2359,(R u57 Z3118 57)⟩,⟨(R u1 Z802 1),Z1534,(R u121 Z2516 121),Z3372⟩,⟨Z976,Z1884,(R u120 Z2686 120),Z3733⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u44 (R u36 Z2234 36) 44),(R u120 Z2897 120)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1421,Z2382,(R (R Z3209 u122 122) u125 125)⟩,⟨Z849,(R Z1581 u96 96),Z2568,Z3425⟩,⟨(R Z1028 u5 5),(R u70 Z1940 70),Z2739,Z3782⟩⟩,⟨⟨⟨Z440,Z4069,Z440,Z440⟩,(R Z1291 u58 58),Z2300,(R u121 Z2937 121)⟩,⟨(R u70 Z670 70),Z1460,(R u107 Z2419 107),Z3257⟩,⟨Z886,(R u65 Z1685 65),(R Z2616 u59 59),Z3512⟩,⟨(R u6 Z1065 6),(R u71 Z1988 71),(R Z2776 u56 56),Z3837⟩⟩,⟨⟨⟨Z480,Z4089,Z480,Z480⟩,Z1351,(R Z2328 u125 125),Z3052⟩,⟨(R u71 Z717 71),Z1491,(R Z2483 u108 108),(R u120 Z3304 120)⟩,⟨Z928,(R u36 Z1752 36),(R u36 Z2650 36),Z3575⟩,⟨(R u70 Z1103 70),(R u57 Z2070 57),Z2806,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4031,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R (R Z2166 u108 108) u122 122),Z2846⟩,⟨⟨(R Z577 u108 108),Z4134,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1390,Z2363,Z3158⟩,⟨(R u65 Z821 65),Z1549,(R u121 Z2525 121),Z3378⟩,⟨Z982,Z1892,Z2700,Z3746⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4050 u32 32) u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),(R u44 (R u36 Z2238 36) 44),(R u120 Z2904 120)⟩,⟨⟨(R Z627 u69 69),Z4153,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u96 96),Z2396,Z3231⟩,⟨Z860,(R Z1585 u96 96),Z2577,Z3445⟩,⟨Z1037,(R u70 Z1947 70),(R Z2748 u125 125),Z3787⟩⟩,⟨⟨⟨Z451,Z4074,Z451,Z451⟩,(R Z1295 u58 58),Z2304,(R u121 Z2944 121)⟩,⟨(R u70 Z677 70),Z1468,Z2424,(R Z3261 u125 125)⟩,⟨(R Z895 u66 66),(R u36 Z1707 36),Z2624,Z3524⟩,⟨(R u6 Z1074 6),(R u71 Z1997 71),(R u120 Z2783 120),Z3858⟩⟩,⟨⟨⟨Z506,(R (R Z4095 u32 32) u96 96),Z506,Z506⟩,Z1365,Z2335,Z3096⟩,⟨(R u71 Z726 71),Z1512,(R Z2487 u108 108),Z3318⟩,⟨Z935,(R u107 Z1789 107),(R u36 Z2657 36),Z3591⟩,⟨(R u7 Z1118 7),(R u121 (R u107 Z2093 107) 121),Z2820,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4016,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u121 (R u107 Z2104 107) 121),(R u120 Z2833 120)⟩,⟨⟨(R u107 Z519 107),(R (R Z4101 u32 32) u96 96),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1372,Z2345,(R (R Z3104 u108 108) u122 122)⟩,⟨Z746,Z1525,(R u57 Z2497 57),Z3325⟩,⟨(R Z947 u67 67),Z1860,(R u120 Z2674 120),Z3613⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4037,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u107 Z2215 107),(R u120 Z2886 120)⟩,⟨⟨Z596,Z4140,Z596,Z596⟩,Z1405,Z2369,(R Z3181 u58 58)⟩,⟨(R u65 Z832 65),Z1571,Z2537,Z3386⟩,⟨Z1001,(R u6 Z1912 6),Z2713,Z3762⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4058,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),(R u44 (R u36 Z2243 36) 44),(R u120 Z2910 120)⟩,⟨⟨(R u6 Z650 6),Z4160,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,Z2411,Z3243⟩,⟨Z873,(R u1 Z1659 1),(R Z2588 u122 122),Z3488⟩,⟨Z1048,(R u7 Z1962 7),Z2758,Z3816⟩⟩,⟨⟨⟨Z460,Z4081,Z460,Z460⟩,(R Z1319 u122 122),Z2317,(R u121 Z3029 121)⟩,⟨(R u7 Z700 7),(R Z1479 u125 125),(R u44 Z2436 44),Z3270⟩,⟨Z902,(R (R Z1741 u66 66) u100 100),Z2642,Z3563⟩,⟨(R u70 Z1091 70),(R u71 Z2004 71),(R u120 Z2791 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4021,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),Z2117,(R u120 Z2837 120)⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,Z1377,Z2356,(R u57 Z3112 57)⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1530 u96 96),(R u57 Z2505 57),Z3335⟩,⟨Z951,(R Z1875 u5 5),(R u120 Z2680 120),Z3668⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4042,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1210 u72 72) u96 96),(R (R u107 Z2220 107) u108 108),(R u120 Z2892 120)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,Z1415,Z2377,(R (R Z3205 u122 122) u125 125)⟩,⟨Z845,Z1576,(R Z2563 u58 58),Z3413⟩,⟨Z1022,(R u6 Z1925 6),Z2730,Z3776⟩⟩,⟨⟨⟨Z431,Z4063,Z431,Z431⟩,Z1269,Z2289,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R u107 Z2415 107),Z3247⟩,⟨Z880,(R u65 Z1679 65),(R Z2593 u122 122),Z3505⟩,⟨Z1057,(R u7 Z1976 7),Z2762,Z3830⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4085,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1344 u59 59),(R Z2325 u125 125),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u7 Z706 7),Z1487,Z2469,Z3296⟩,⟨(R Z924 u3 3),(R (R Z1745 u66 66) u100 100),Z2646,Z3570⟩,⟨(R u70 Z1099 70),(R u120 Z2051 120),Z2796,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4027,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),Z2161,(R u120 Z2841 120)⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,Z1384,Z2360,(R u57 Z3122 57)⟩,⟨(R u1 Z804 1),Z1545,(R u121 Z2519 121),Z3373⟩,⟨Z977,Z1886,Z2688,Z3735⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4047,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1226 57),(R u44 Z2235 44),(R u120 Z2899 120)⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,(R Z1422 u96 96),Z2385,(R Z3210 u122 122)⟩,⟨Z854,(R Z1582 u96 96),Z2570,Z3437⟩,⟨Z1032,(R u70 Z1941 70),Z2742,Z3783⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4070,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1292 u58 58),Z2301,(R u121 Z2938 121)⟩,⟨(R u70 Z673 70),Z1462,(R u107 Z2420 107),(R Z3258 u125 125)⟩,⟨Z889,Z1687,(R Z2618 u59 59),Z3515⟩,⟨(R u6 Z1067 6),(R u71 Z1991 71),(R u120 Z2780 120),Z3839⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4091 u32 32) u96 96),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1353,Z2329,(R (R Z3074 u58 58) u59 59)⟩,⟨(R u71 Z720 71),Z1499,(R Z2484 u108 108),(R u120 Z3307 120)⟩,⟨Z929,(R u107 Z1783 107),Z2651,Z3577⟩,⟨Z1105,(R u57 Z2072 57),Z2817,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4032,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),(R (R Z2167 u108 108) u122 122),Z2847⟩,⟨⟨(R Z578 u108 108),Z4135,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1391,Z2365,Z3173⟩,⟨(R u65 Z824 65),Z1550,(R u121 Z2528 121),Z3380⟩,⟨Z986,Z1895,Z2701,Z3749⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4052,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1251 121),(R u44 Z2239 44),(R u120 Z2906 120)⟩,⟨⟨(R Z628 u69 69),Z4155,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2398,(R Z3232 u59 59)⟩,⟨Z863,Z1586,Z2579,Z3446⟩,⟨Z1039,(R u70 Z1949 70),(R Z2750 u125 125),Z3789⟩⟩,⟨⟨⟨Z453,Z4075,Z453,Z453⟩,Z1303,Z2306,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u70 Z679 70),Z1471,(R u107 Z2425 107),(R Z3263 u125 125)⟩,⟨(R Z896 u66 66),Z1724,Z2626,Z3534⟩,⟨(R u6 Z1076 6),(R u71 Z1999 71),Z2784,Z3859⟩⟩,⟨⟨⟨(R u107 Z507 107),(R (R Z4096 u32 32) u96 96),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1366,Z2337,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u71 Z727 71),Z1513,Z2488,Z3319⟩,⟨Z937,(R (R Z1795 u67 67) u100 100),(R u36 Z2661 36),Z3593⟩,⟨(R u7 Z1120 7),(R u121 Z2096 121),Z2821,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448801 ok2448801)
