import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2473943 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091627) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3195211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103366643761306) (lf 131953878499386) (lf 103366643761306) (lf 103366643761306)) (lf 5839151171)) (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 6241869901)) (node (node (lf 819742003734659206) (lf 141303956250817) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416622121) (lf 16912523388) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 6913024035)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 128108608659657))) (node (node (node (lf 1597587) (lf 8855504637150434525356) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3424599) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723839311901) (lf 125357748158536) (lf 68723839311901) (lf 68723839311901)) (lf 6376054807)) (node (node (lf 401425) (lf 8892402629997261095088) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 3416479) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 139103322218701)) (node (node (lf 32437673615379) (lf 3416479) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751766697) (lf 13422362631) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 15906709733)) (node (node (lf 35736342749209) (lf 3162419) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279119897) (lf 138548666662936) (lf 66524279119897) (lf 66524279119897)) (lf 8707854109071898132676) (lf 132506789159081))) (node (node (node (lf 581639) (lf 7449927759) (lf 581639) (lf 581639)) (node (lf 31338833174565) (lf 3195235) (lf 31338833174565) (lf 31338833174565)) (node (lf 139101174472877) (lf 126458467762266) (lf 139101174472877) (lf 139101174472877)) (lf 794697)) (node (node (lf 10134659219) (lf 206716307046456) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 1187973) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 105784551419033653416149022)) (node (node (lf 981871590655615122) (lf 3162383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 16643981319) (lf 3959840787) (lf 3959840787)) (lf 1044945627757707400) (lf 128108608413863)) (node (node (lf 8265006124671624773776) (lf 3227961) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614297241) (lf 102266661453876) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 61030076801067))) (node (node (node (lf 368669) (lf 62129856946281) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 3457387) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211743) (lf 128658296356966) (lf 35738356211743) (lf 35738356211743)) (lf 12765570287955624935450)) (node (node (lf 810733704834072708) (lf 16980484285) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468971) (lf 1089622) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 141302345474257)) (node (node (lf 14832345243) (lf 3490073) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930791) (lf 13422960712) (lf 34638441930791) (lf 34638441930791)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 29139809902627) (lf 3473729) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399027) (lf 119858981978166) (lf 34638710399027) (lf 34638710399027)) (lf 123709085573325) (lf 68727060930667)))) (node (node (node (node (lf 548871) (lf 130307900350637) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 3490127) (lf 1368103) (lf 1368103)) (node (lf 35738222026797) (lf 12885606464) (lf 35738222026797) (lf 35738222026797)) (lf 679957)) (node (node (lf 1302673) (lf 132507191877809) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 3252619) (lf 58827831894059) (lf 58827831894059)) (lf 864796144030826654) (lf 68725718605853)) (node (node (lf 101715631349911) (lf 1157563659344281792) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695672361) (lf 10200743943) (lf 62125695672361) (lf 62125695672361)) (lf 56630687948871) (lf 1876069)) (node (node (lf 10805829787) (lf 3457321) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 100065759117336) (lf 66524279136309) (lf 66524279136309)) (lf 7315628109) (lf 132506789404841))) (node (node (node (lf 73733) (lf 1957999) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (node (lf 95509714830349899919622172) (lf 136352864600136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52232641372183)) (node (node (lf 1450129) (lf 811091) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 141300197744825) (lf 1135030266232406172)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 14630469639) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436416009) (lf 15906676933)) (node (node (lf 87046200935750735069642768) (lf 3391797) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524279021593) (lf 105564391079976) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 8855486620552901755048))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 3424613) (lf 57727649128487) (lf 57727649128487)) (node (lf 7084401006900703232156) (lf 138553095848026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 598041)) (node (node (lf 1220629) (lf 141303956185273) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 11275378728) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 122610177917086)) (node (node (lf 4093878299) (lf 3293455) (lf 4093878299) (lf 4093878299)) (node (lf 29140480991253) (lf 10200743953) (lf 29140480991253) (lf 29140480991253)) (lf 50032947060803) (lf 1071984270166769830)) (node (node (lf 3422855203) (lf 3440955) (lf 3422855203) (lf 3422855203)) (node (lf 101716973658265) (lf 119858847760436) (lf 101716973658265) (lf 101716973658265)) (lf 14966972615) (lf 13355929156955920744490))) (node (node (node (lf 1286289) (lf 62129856913457) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 3309933) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228341815) (lf 131957099724906) (lf 4228341815) (lf 4228341815)) (lf 122610379350171)) (node (node (lf 47830836387863) (lf 25636487262) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 15033475168) (lf 11879702699) (lf 11879702699)) (lf 6778593349) (lf 1153045214564942032)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835947542) (lf 14630920282) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 55528357437477) (lf 3424579) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576050203) (lf 128655075131446) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937) (lf 68726792478797)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057823949) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 3342673) (lf 56628003282983) (lf 56628003282983)) (node (lf 33539064504349) (lf 126456722931776) (lf 33539064504349) (lf 33539064504349)) (lf 761925)) (node (node (lf 1433735) (lf 141303419347153) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228145) (lf 68725987057693)) (node (node (lf 720660063086346376) (lf 3162371) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91882494582086001678942224) (lf 12080021511) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 10671579287) (lf 3244331) (lf 10671579287) (lf 10671579287)) (node (lf 31339772715033) (lf 10201251864) (lf 31339772715033) (lf 31339772715033)) (lf 14832738507) (lf 136905372803301))) (node (node (node (lf 1122437) (lf 62129856897071) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 3539291) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472891) (lf 15301640278) (lf 139101174472891) (lf 139101174472891)) (lf 991319)) (node (node (lf 1812111379) (lf 2072825) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 3441023) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 6510338127)) (node (node (lf 102814874558611) (lf 3227913) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421747) (lf 15301640199) (lf 3691421747) (lf 3691421747)) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 123705863954585) (lf 3522869) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107974313) (lf 123156577386536) (lf 101717107974313) (lf 101717107974313)) (lf 7449731147) (lf 1925227))) (node (node (node (lf 110512261243017) (lf 131407411994831) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 3359079) (lf 57728185999397) (lf 57728185999397)) (node (lf 9298010295745849426076) (lf 131956428636256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1794139)) (node (node (lf 29139004497941) (lf 208915598770268) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 12214902838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 6510321745)) (node (node (lf 6241394717) (lf 3490067) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 12080021521) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979639883) (lf 62129454243941)) (node (node (lf 6644097059) (lf 3309885) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184553) (lf 128654940913716) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 1679517) (lf 13577312605488510992432) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 3342703) (lf 128105521225897) (lf 128105521225897)) (node (lf 4228309023) (lf 138554572243056) (lf 4228309023) (lf 4228309023)) (lf 999920078253801626)) (node (node (lf 84022336846697872777953286) (lf 210014103650366) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 15436128358) (lf 11745452199) (lf 11745452199)) (lf 125907571876035) (lf 1153045214564843680)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 105015777091751) (lf 15302008932) (lf 105015777091751) (lf 105015777091751)) (lf 981897982156300482) (lf 66528037642313)) (node (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584825526706189451290) (lf 105565599039546) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8265082710607389065360) (lf 62129722662957)))) (node (node (node (node (lf 1204359) (lf 139104127590605) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 3473749) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738221977645) (lf 138551351017536) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456344330260)) (node (node (lf 1695919) (lf 132506789224625) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 139103322218715)) (node (node (lf 828750302635262088) (lf 3227907) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849709) (lf 12482723847) (lf 132503030849709) (lf 132503030849709)) (lf 927851487757353094) (lf 13134568226422340206628)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542169) (lf 126454038577176) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 136904835899561))) (node (node (node (lf 1105927) (lf 61030076833871) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100906021021) (lf 16643981398) (lf 139100906021021) (lf 139100906021021)) (lf 6510272537)) (node (node (lf 5570224147) (lf 2072757) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 57349) (lf 7315234853) (lf 7315234853)) (lf 106115288670369) (lf 6376087631)) (node (node (lf 120407194820755) (lf 3244301) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959873587) (lf 15704342535) (lf 3959873587) (lf 3959873587)) (lf 128106595131529) (lf 13208364209916567142438)) (node (node (lf 123708011454621) (lf 3473719) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288719513) (lf 131952670539816) (lf 106115288719513) (lf 106115288719513)) (lf 100949364644900102929465414) (lf 59930565173323))) (node (node (node (lf 237585) (lf 1080995317913600174) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 3228009) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356244527) (lf 128658162139236) (lf 35738356244527) (lf 35738356244527)) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 1711436585126035516) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 12885991488) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 85837127663781805736280084) (lf 3277077) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058213) (lf 12482723857) (lf 12685058213) (lf 12685058213)) (lf 12175328519692063703115) (lf 66528037642343)) (node (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594008) (lf 102266795671606) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 62128917192777) (lf 129758144315562))) (node (node (node (lf 385041) (lf 13577312604388730732592) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 3457393) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 1810525)) (node (node (lf 100615985504407) (lf 141304224686305) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 16107217008) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 6375612447) (lf 3227941) (lf 6375612447) (lf 6375612447)) (node (lf 104465954168982) (lf 16107044881) (lf 104465954168982) (lf 104465954168982)) (lf 5167996997) (lf 108807751488355205487820872)) (node (node (lf 125905692565667) (lf 3227975) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (lf 745555) (lf 68726792429613))))) (node (node (node (node (node (lf 548869) (lf 132507057873101) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 3293515) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 104466155389082) (lf 136351925076026) (lf 104466155389082) (lf 104466155389082)) (lf 5839151123)) (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 3473779) (lf 32438747504683) (lf 32438747504683)) (lf 864796144299327662) (lf 8389369947)) (node (node (lf 1253401) (lf 141303956119745) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 139271) (lf 62125695688745) (lf 62125695688745)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 6375596055) (lf 3309863) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558581) (lf 16912621692) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 128108608659625))) (node (node (node (lf 1597603) (lf 9298240007368015970476) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3473751) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570810925) (lf 126457259802696) (lf 68723570810925) (lf 68723570810925)) (lf 5839052823)) (node (node (lf 663569) (lf 9445818464107209818288) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 3441021) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 13422878792) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 15638241477)) (node (node (lf 53330676293663) (lf 3195187) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953443865) (lf 98967321215016) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 136904835670185))) (node (node (node (lf 1122439) (lf 7449927727) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 3309923) (lf 57727112241189) (lf 57727112241189)) (node (lf 139101174472861) (lf 128657491050586) (lf 139101174472861) (lf 139101174472861)) (lf 991329)) (node (node (lf 10403094675) (lf 17249018089) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 10200743941) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 1286173) (lf 3211535) (lf 1286173) (lf 1286173)) (node (lf 92484965266054652776169490) (lf 16644104312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1044949476249747592) (lf 131407143297191)) (node (node (lf 1335331) (lf 3277113) (lf 1335331) (lf 1335331)) (node (lf 106115288703145) (lf 105565196386356) (lf 106115288703145) (lf 106115288703145)) (lf 13893198023) (lf 61030076604459))) (node (node (node (lf 630813) (lf 62129856946257) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 3506539) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592311) (lf 131956831289446) (lf 4362592311) (lf 4362592311)) (lf 12765561280206010400794)) (node (node (lf 810733705035423876) (lf 16980353213) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243495) (lf 14630469637) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930775) (lf 704529) (lf 34638441930775) (lf 34638441930775)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 55528088969251) (lf 3522881) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064487979) (lf 123157516910646) (lf 33539064487979) (lf 33539064487979)) (lf 123709085573321) (lf 68726792478821)))) (node (node (node (node (lf 286739) (lf 139104127639757) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 3178833) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738222026781) (lf 119859653066816) (lf 35738222026781) (lf 35738222026781)) (lf 6241804357)) (node (node (lf 1433745) (lf 141303419347177) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 3375481) (lf 58827831861283) (lf 58827831861283)) (lf 860289795624386718) (lf 6510321741)) (node (node (lf 101715094462601) (lf 1157563659344150720) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446957) (lf 10201653272) (lf 62126769446957) (lf 62126769446957)) (lf 98530627489893313900199942) (lf 57731139264549)) (node (node (lf 10805829783) (lf 3522857) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558569) (lf 102264782405656) (lf 35737953558569) (lf 35737953558569)) (lf 100344827939109294114947140) (lf 136904835915977))) (node (node (node (lf 172037) (lf 62129856929895) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 3391835) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557187765) (lf 138551887888456) (lf 106115557187765) (lf 106115557187765)) (lf 12617996332616565440534)) (node (node (lf 1712273) (lf 811059) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 1826911)) (node (node (lf 10404369013426501156891) (lf 3383707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8855234388183685070992) (lf 14630838362) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754491495030974873608) (lf 1062977070777794724)) (node (node (lf 88521357631641) (lf 3424565) (lf 88521357631641) (lf 88521357631641)) (node (lf 94298575369917379513745432) (lf 109962437656616) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7449747535) (lf 9150634525732254580904))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 3457381) (lf 57728185999399) (lf 57728185999399)) (node (lf 9298023808194401697964) (lf 125359358771296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 991257)) (node (node (lf 29138736029715) (lf 140754200363192) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 12080021509) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 1843297)) (node (node (lf 6241361947) (lf 3326223) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286613) (lf 10201735192) (lf 33538930286613) (lf 33538930286613)) (lf 58829040083011) (lf 127558852591782)) (node (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (node (lf 136901614280873) (lf 123157382692916) (lf 136901614280873) (lf 136901614280873)) (lf 16040714439) (lf 13355938164155175485482))) (node (node (node (lf 1679505) (lf 62129722695761) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 3342701) (lf 128105521160359) (lf 128105521160359)) (node (lf 4228341807) (lf 136355146301546) (lf 4228341807) (lf 4228341807)) (lf 121510733373595)) (node (node (lf 47832447000599) (lf 25636487230) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 15301640197) (lf 11879702695) (lf 11879702695)) (lf 6778626117) (lf 1013431976714698912)) (node (node (lf 14832345237) (lf 3490077) (lf 14832345237) (lf 14832345237)) (node (lf 11437233557518980268054) (lf 15033171985) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 55528894308389) (lf 3457347) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051498) (lf 131953610063926) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132505178579145) (lf 68726792478765)))) (node (node (node (node (lf 1204357) (lf 132507057823917) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3375445) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860085) (lf 128655746220096) (lf 68723570860085) (lf 68723570860085)) (lf 761877)) (node (node (lf 1695879) (lf 132507057660081) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 3473785) (lf 129204361732267) (lf 129204361732267)) (lf 35738222010417) (lf 8389369933)) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494649641645491191824) (lf 12080701492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007083520195) (lf 59930430971941)) (node (node (lf 12819095707) (lf 3260715) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136297) (lf 119856968712216) (lf 66524279136297) (lf 66524279136297)) (lf 15906480331) (lf 132506789388489))) (node (node (node (lf 1220741) (lf 7584211023) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 3211615) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399665325) (lf 15435874390) (lf 103916399665325) (lf 103916399665325)) (lf 712729)) (node (node (lf 3422724115) (lf 2040037) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 3473791) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 6510338079)) (node (node (lf 120407060603027) (lf 3293449) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959857203) (lf 15301927012) (lf 3959857203) (lf 3959857203)) (lf 128107132035271) (lf 13208364209916567371846)) (node (node (lf 123708011454623) (lf 3359031) (lf 123708011454623) (lf 123708011454623)) (node (lf 101717107974297) (lf 125355600674856) (lf 101717107974297) (lf 101717107974297)) (lf 6375989319) (lf 61030211084387))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 3408231) (lf 57728186064937) (lf 57728186064937)) (node (lf 9298023808193998979228) (lf 136354475212896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189259)) (node (node (lf 3556974613) (lf 208915598770236) (lf 3556974613) (lf 3556974613)) (node (lf 1433647) (lf 12482723845) (lf 1433647) (lf 1433647)) (lf 6644359235) (lf 12986944728738600452128)) (node (node (lf 4093878293) (lf 3522835) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 12080783412) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 3422904355) (lf 3211583) (lf 3422904355) (lf 3422904355)) (node (lf 136902151184537) (lf 131953475846196) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 130857723322570))) (node (node (node (lf 1679533) (lf 111225344864161882050265136) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 3375473) (lf 128104984289417) (lf 128104984289417)) (node (lf 96111964126363120197550110) (lf 138555109113976) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122060556427418)) (node (node (lf 84023517438318590189256710) (lf 141304224751857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 15704342533) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 1153045214430625952)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091735) (lf 15435874321) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 95119098552483) (lf 3342661) (lf 95119098552483) (lf 95119098552483)) (node (lf 11584834533905444192282) (lf 109963645616186) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8855378520966094717072) (lf 68727060930637)))) (node (node (node (node (lf 1335431) (lf 139104127590573) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 3490133) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738221977629) (lf 13422477384) (lf 35738221977629) (lf 35738221977629)) (lf 6376054867)) (node (node (lf 927837191354318982) (lf 141303419117745) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3219847) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779502624) (lf 123709890977949)) (node (node (lf 1269787) (lf 3293443) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 12483354682) (lf 106114751783081) (lf 106114751783081)) (lf 1035937878814244998) (lf 13134550210374361710628)) (node (node (lf 14966841503) (lf 3244337) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023605) (lf 128653061865496) (lf 66524816023605) (lf 66524816023605)) (lf 14832738501) (lf 128108474212521))) (node (node (node (lf 73735) (lf 61030076833839) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 3490145) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557138605) (lf 16912449622) (lf 106115557138605) (lf 106115557138605)) (lf 8120885321)) (node (node (lf 3422773267) (lf 1876149) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 1105925) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 6376087583)) (node (node (lf 120409073901723) (lf 3260685) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405347) (lf 15704580202) (lf 3691405347) (lf 3691405347)) (lf 1044949476249747652) (lf 13208364209366475784230)) (node (node (lf 123708011454617) (lf 3506487) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184567) (lf 136350717116456) (lf 136902151184567) (lf 136902151184567)) (lf 14027448523) (lf 59930565173291))) (node (node (node (lf 368657) (lf 1080995317645164718) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3359083) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356244511) (lf 131956697071716) (lf 35738356244511) (lf 35738356244511)) (lf 52232909905947)) (node (node (lf 99516071190675) (lf 17249050813) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 13422362629) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3162391) (lf 10805813403) (lf 10805813403)) (node (lf 12148056213) (lf 12885426193) (lf 12148056213) (lf 12148056213)) (lf 12175328519692063694914) (lf 62129454243913)) (node (node (lf 11476983971) (lf 3375425) (lf 11476983971) (lf 11476983971)) (node (lf 9150418326558640242840) (lf 105565330604086) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 101553310987325458780586000) (lf 130857655943338))) (node (node (node (lf 647185) (lf 132507192107241) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 3482023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691372719) (lf 6510321755)) (node (node (lf 100615985488019) (lf 141304224686273) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 16643981317) (lf 16040583343) (lf 16040583343)) (lf 1026930679425286276) (lf 6778806307)) (node (node (lf 2080595991) (lf 3309861) (lf 2080595991) (lf 2080595991)) (node (lf 101167352037526) (lf 16107315312) (lf 101167352037526) (lf 101167352037526)) (lf 6241755211) (lf 108807751488355205353373736)) (node (node (lf 99517413531813) (lf 3342663) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466222637226) (lf 125356808634426) (lf 104466222637226) (lf 104466222637226)) (lf 680003) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 155655) (lf 132507057873069) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 3342667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (lf 6107586627)) (node (node (lf 647215) (lf 132507192074449) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 3506547) (lf 32438613270563) (lf 32438613270563)) (lf 864796144299327646) (lf 6241869853)) (node (node (lf 84626873552489231146975240) (lf 141303419248833) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62126769446959) (lf 1105937) (lf 62126769446959) (lf 62126769446959)) (lf 56630151012419) (lf 7181459491)) (node (node (lf 6375858207) (lf 3408169) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813353) (lf 92369177608216) (lf 31339772813353) (lf 31339772813353)) (lf 6241755205) (lf 136905372803303))) (node (node (node (lf 873787397950718084) (lf 9298226494919463764140) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3490135) (lf 127004935774371) (lf 127004935774371)) (node (lf 68723570810909) (lf 128656283091016) (lf 68723570810909) (lf 68723570810909)) (lf 52232641470535)) (node (node (lf 1187977) (lf 9445818464106941382832) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 3473789) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 1008927827197264028)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 704519) (lf 132504104607917) (lf 132504104607917)) (lf 5436416071) (lf 15638241445)) (node (node (lf 53330676293657) (lf 3227955) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524816023593) (lf 100066832859176) (lf 66524816023593) (lf 66524816023593)) (lf 5436465227) (lf 9150666052579048063176))) (node (node (node (lf 1237127) (lf 110620845065368920025317422) (lf 1237127) (lf 1237127)) (node (lf 31339370061863) (lf 3375461) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (lf 794649)) (node (node (lf 10403111059) (lf 17249018041) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 10201636888) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 2214830107) (lf 3244303) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 16912449543) (lf 1482805) (lf 1482805)) (lf 1044949476249731208) (lf 130857454854342)) (node (node (lf 2617548835) (lf 3359035) (lf 2617548835) (lf 2617548835)) (node (lf 106115288703129) (lf 109963242962996) (lf 106115288703129) (lf 106115288703129)) (lf 14966972619) (lf 13355938164705535475786))) (node (node (node (lf 630829) (lf 62129856946225) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 3178861) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362592303) (lf 136354877866086) (lf 4362592303) (lf 4362592303)) (lf 12765570287405265141786)) (node (node (lf 1237015) (lf 1153060608667254972) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 14630821978) (lf 7449468967) (lf 7449468967)) (lf 6778560579) (lf 141302345474209)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 34638307680279) (lf 1187926) (lf 34638307680279) (lf 34638307680279)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 55528894275619) (lf 3547567) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115755) (lf 125356540198966) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529) (lf 59930565189709)))) (node (node (node (node (lf 548883) (lf 139104127639725) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 3211601) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (lf 6241804309)) (node (node (lf 1695889) (lf 132507057856721) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 3408249) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 8389402717)) (node (node (lf 101715631349897) (lf 1157563658807279808) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 11274616839) (lf 62126769446953) (lf 62126769446953)) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3162411) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558553) (lf 105563317338136) (lf 35737953558553) (lf 35737953558553)) (lf 14027432139) (lf 136904835915945))) (node (node (node (lf 303109) (lf 7584211051) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557187757) (lf 14630469718) (lf 106115557187757) (lf 106115557187757)) (lf 794711)) (node (node (lf 1204243) (lf 679987) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 3383707) (lf 4094009387) (lf 4094009387)) (lf 106115557171377) (lf 6510338139)) (node (node (lf 102815008792731) (lf 3178761) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 15033171975) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455614661) (lf 1892455)) (node (node (lf 123705863954589) (lf 3473717) (lf 123705863954589) (lf 123705863954589)) (node (lf 94300641436780481776779288) (lf 11274993704) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 5302214727) (lf 9150666052579047833768))) (node (node (node (lf 40134926082057) (lf 132507192058063) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 3506533) (lf 31339370061861) (lf 31339370061861)) (node (lf 9298023808194401697948) (lf 126458870415456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120967241)) (node (node (lf 1946329107) (lf 2072701) (lf 1946329107) (lf 1946329107)) (node (lf 15906218149) (lf 12080685108) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 53332690051153)) (node (node (lf 2214830101) (lf 3358995) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 11274616849) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979623499) (lf 130857387475110)) (node (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280857) (lf 125356405981236) (lf 136901614280857) (lf 136901614280857)) (lf 16040845519) (lf 131407546245323))) (node (node (node (lf 1417349) (lf 62129722695729) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 3285391) (lf 128105521160357) (lf 128105521160357)) (node (lf 4228341791) (lf 138554169589866) (lf 4228341791) (lf 4228341791)) (lf 122610245001371)) (node (node (lf 47832446984211) (lf 25636356158) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 15301910628) (lf 12819243183) (lf 12819243183)) (lf 97926681079912863791333380) (lf 1153045214564941984)) (node (node (lf 14832607389) (lf 3522847) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835849238) (lf 15033573472) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455804051482) (lf 136351656640566) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132506252353741) (lf 68727060930661)))) (node (node (node (node (lf 1335429) (lf 139104396091597) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 3391829) (lf 56628003266595) (lf 56628003266595)) (node (lf 68723570860077) (lf 131954281152576) (lf 68723570860077) (lf 68723570860077)) (lf 565269)) (node (node (lf 1433759) (lf 141303419314385) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3506553) (lf 102815948431523) (lf 102815948431523)) (lf 96716463925156082222497824) (lf 8389369885)) (node (node (lf 828746454143238280) (lf 3195139) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524526761) (lf 12214255623) (lf 97318524526761) (lf 97318524526761)) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136281) (lf 123155503644696) (lf 66524279136281) (lf 66524279136281)) (lf 14027432133) (lf 132506789388457))) (node (node (node (lf 1351813) (lf 7584210991) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3318163) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 103916399665309) (lf 15704342614) (lf 103916399665309) (lf 103916399665309)) (lf 6510272585)) (node (node (lf 1812127763) (lf 2039989) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 6376087639)) (node (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187619) (lf 15435874311) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 13208364209916567371814)) (node (node (lf 106113677893785) (lf 3408183) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297269) (lf 126455112319016) (lf 136901614297269) (lf 136901614297269)) (lf 7449731143) (lf 61030211084363))) (node (node (node (lf 7379382255801213173892) (lf 1080995317913796814) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 3424615) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (lf 52233044189211)) (node (node (lf 3557007381) (lf 208915598639164) (lf 3557007381) (lf 3557007381)) (node (lf 3288719403) (lf 12483338298) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 123710025212113)) (node (node (lf 6241361941) (lf 3195157) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 12214255633) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175256455500821782594) (lf 57731273498697)) (node (node (lf 6644129827) (lf 3277119) (lf 6644129827) (lf 6644129827)) (node (lf 136901614182553) (lf 136351522422836) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 130857723322538))) (node (node (node (lf 918828892453732484) (lf 13577312605488510795824) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 3408241) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 120960977551514)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 15704563818) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 2214846487) (lf 3178789) (lf 2214846487) (lf 2214846487)) (node (lf 105015642742935) (lf 15436226662) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 62129453998121)) (node (node (lf 99517145063587) (lf 3162439) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559963) (lf 12482953274) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 68727060930605)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167116) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 3359063) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723839311925) (lf 119860189937736) (lf 68723839311925) (lf 68723839311925)) (lf 5839151175)) (node (node (lf 139273) (lf 9445818464107210014928) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 3375485) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 139103053766861)) (node (node (lf 32437539397651) (lf 3326211) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030849705) (lf 12885426183) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177416278150) (lf 13134568224772871192612)) (node (node (lf 8191210140627843104918) (lf 3309873) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339638497305) (lf 131951596797976) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 136905372803273))) (node (node (node (lf 188423) (lf 7449960527) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 123159932829786) (lf 106115557138589) (lf 106115557138589)) (lf 5839069209)) (node (node (lf 5570256915) (lf 138555109966004) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 6376054863)) (node (node (lf 120409073868947) (lf 3293453) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 16107044871) (lf 3691405331) (lf 3691405331)) (lf 936859236700815496) (lf 131407277777095)) (node (node (lf 7084274890716363292816) (lf 3522871) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107875993) (lf 138549740404776) (lf 101717107875993) (lf 101717107875993)) (lf 14027448519) (lf 59930564976683))) (node (node (node (lf 630801) (lf 1076488969238724782) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3391851) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4362592315) (lf 136354743648356) (lf 4362592315) (lf 4362592315)) (lf 12765570287955625001034)) (node (node (lf 99516339658901) (lf 141304224653501) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3227927) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 12886089792) (lf 846777897163456660) (lf 846777897163456660)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 93469629776035) (lf 3408193) (lf 93469629776035) (lf 93469629776035)) (node (lf 9150449853405299277976) (lf 109963377180726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553901283135817486237712) (lf 1941613))) (node (node (node (lf 253959) (lf 141303419363565) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 3359091) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372703) (lf 68725987057755)) (node (node (lf 711652314142883974) (lf 141304224555201) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 16644087928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878448541828) (lf 7181492323)) (node (node (lf 4228112411) (lf 3162407) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552431766) (lf 16643981329) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497035) (lf 132506789404901)) (node (node (lf 125905692598437) (lf 3490121) (lf 125905692598437) (lf 125905692598437)) (node (lf 104466222637210) (lf 126456320278586) (lf 104466222637210) (lf 104466222637210)) (lf 679955) (lf 110016824881924623630434348))))) (node (node (node (node (node (lf 286727) (lf 130307900350669) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 3490125) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222026805) (lf 109964048269376) (lf 35738222026805) (lf 35738222026805)) (lf 6107586579)) (node (node (lf 9961593105864873607174) (lf 132507192074417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 3539315) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299262110) (lf 68725718605901)) (node (node (lf 88520954929301) (lf 1157563659344281824) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 1187975) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 106993846205060452603936802)) (node (node (lf 86441664369572614550798358) (lf 3424553) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772813337) (lf 98966247473176) (lf 31339772813337) (lf 31339772813337)) (lf 7315497029) (lf 132506789404873))) (node (node (node (lf 1089541) (lf 9298240007367613317292) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 3178841) (lf 100617059377319) (lf 100617059377319)) (node (lf 95507501207548606221221916) (lf 131954818023496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52232641470487)) (node (node (lf 1319057) (lf 9445818463007429755056) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 3506557) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389089) (lf 1135028616763637916)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 1106006) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 87045020344130017658339344) (lf 3375413) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524816023577) (lf 102265856147496) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 9150666052579048063144))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 3391845) (lf 26940786663433) (lf 26940786663433)) (node (lf 139100905971869) (lf 136354072559706) (lf 139100905971869) (lf 139100905971869)) (lf 991305)) (node (node (lf 84672462880915) (lf 16712016057) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 11274616837) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 123160269275294)) (node (node (lf 1946378261) (lf 3260687) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834773) (lf 16912539772) (lf 33538661834773) (lf 33538661834773)) (lf 1663051) (lf 130857454854310)) (node (node (lf 2885984291) (lf 3391803) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184565) (lf 12080300084) (lf 136902151184565) (lf 136902151184565)) (lf 16040714443) (lf 13355938164705535475754))) (node (node (node (lf 9887797121271134814212) (lf 62129856913489) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 3195245) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362592287) (lf 138553901154406) (lf 4362592287) (lf 4362592287)) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 7449862207) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 15033171973) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 141302345375905)) (node (node (lf 14832378013) (lf 3244315) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947558) (lf 14630469649) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314784459) (lf 62129454227529)) (node (node (lf 29140078370853) (lf 3391811) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115739) (lf 126456051843126) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743) (lf 59930565189677)))) (node (node (node (node (lf 548899) (lf 139104396091621) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 3244369) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504365) (lf 125357211287616) (lf 33539064504365) (lf 33539064504365)) (lf 5570600981)) (node (node (lf 1302663) (lf 132507057856689) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 3424633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 6510321693)) (node (node (lf 6789122479188201341064) (lf 1157561459784024256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 11275395112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217821735768226848774) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3195179) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023607) (lf 109961363914776) (lf 66524816023607) (lf 66524816023607)) (lf 13758980293) (lf 128108608430249))) (node (node (node (lf 565253) (lf 7584211047) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 3490139) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557187741) (lf 15033172054) (lf 106115557187741) (lf 106115557187741)) (lf 712777)) (node (node (lf 1543675923) (lf 203416228479026) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 3408255) (lf 7315234859) (lf 7315234859)) (lf 106115557171361) (lf 6510338135)) (node (node (lf 120407194837147) (lf 3211529) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497287824) (lf 15033491552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 61029942616163)) (node (node (lf 106113677910169) (lf 3506485) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 119858042454056) (lf 106115288719541) (lf 106115288719541)) (lf 6375989323) (lf 9150666052578913616040))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 3539301) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298023808194401632412) (lf 128657893703776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12691900407449786056728)) (node (node (lf 3556941843) (lf 68726792364093) (lf 3556941843) (lf 3556941843)) (node (lf 15906349229) (lf 12214255621) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 6510338129)) (node (node (lf 4093911069) (lf 3391763) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 11275477032) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829174300739) (lf 1908841)) (node (node (lf 3422871587) (lf 3277117) (lf 3422871587) (lf 3422871587)) (node (lf 106115288604825) (lf 126455917625396) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 1417373) (lf 13577312605488510992464) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 3309935) (lf 101716705222793) (lf 101716705222793)) (node (lf 4228309039) (lf 136355548954736) (lf 4228309039) (lf 4228309039)) (lf 122060556427466)) (node (node (lf 47832447049751) (lf 210014103650366) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 15435874309) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 9445746397716005126304)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579116744491030) (lf 15301640209) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834534455803985946) (lf 138550679928886) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737) (lf 62129722662989)))) (node (node (node (node (lf 1597573) (lf 139104396091565) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 3424597) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723570860061) (lf 136352327729216) (lf 68723570860061) (lf 68723570860061)) (lf 6241689621)) (node (node (lf 1695903) (lf 141303419314353) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3539321) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 123709890977997)) (node (node (lf 828750302635278472) (lf 3219847) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 12214919222) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 13134568226422340206660)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542185) (lf 125354526933016) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 136904835899593))) (node (node (node (lf 1613957) (lf 7449960551) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3342687) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139100906021037) (lf 16107044950) (lf 139100906021037) (lf 139100906021037)) (lf 8120967255)) (node (node (lf 3422740499) (lf 2072805) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3195149) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187603) (lf 15436144742) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 13208337187768711561254)) (node (node (lf 123705863938201) (lf 3424567) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719529) (lf 128654135607336) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 61030211084331))) (node (node (node (lf 7379454313395251101828) (lf 1080995317913796782) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 3457383) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (lf 51133398278171)) (node (node (lf 83417800140907063963435012) (lf 1711436585126035516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 12885426181) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 141302345490653)) (node (node (lf 6241624093) (lf 3227925) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 12215001142) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3309887) (lf 11208532131) (lf 11208532131)) (node (lf 7084382990303170461848) (lf 138550545711156) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192781) (lf 1071986469458493610))) (node (node (node (lf 253969) (lf 13577312605488242360368) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 3441009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 141304224751809) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 16107044869) (lf 12819226791) (lf 12819226791)) (lf 918844288368394372) (lf 7181475939)) (node (node (lf 4228128799) (lf 3195173) (lf 4228128799) (lf 4228128799)) (node (lf 104465954168998) (lf 15704342545) (lf 104465954168998) (lf 104465954168998)) (lf 5436448843) (lf 66527500509225)) (node (node (lf 125905424130211) (lf 3211591) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399583387) (lf 119859250413626) (lf 103916399583387) (lf 103916399583387)) (lf 712787) (lf 68726792429645)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167084) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3408215) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723839311917) (lf 123158724870216) (lf 68723839311917) (lf 68723839311917)) (lf 6376054855)) (node (node (lf 270353) (lf 9445818464107210014896) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (lf 11806208974138999439392) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 12886007872) (lf 132504104607919) (lf 132504104607919)) (lf 1035941177349128326) (lf 13134568226422339960868)) (node (node (lf 1318945) (lf 3326257) (lf 1318945) (lf 1318945)) (node (lf 66524279119913) (lf 136349643374616) (lf 66524279119913) (lf 66524279119913)) (lf 15906611405) (lf 136905372803241))) (node (node (node (lf 319495) (lf 7449960495) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 3162467) (lf 26940786663461) (lf 26940786663461)) (node (lf 139101174472885) (lf 125358956118106) (lf 139101174472885) (lf 139101174472885)) (lf 8120885273)) (node (node (lf 82814444134824463330082835) (lf 2039929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 1089553) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 6376054815)) (node (node (lf 837756402579759250) (lf 3326221) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 16107233392) (lf 3959840803) (lf 3959840803)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 8264866511433774596240) (lf 3178809) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614297257) (lf 100067638165556) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 61030076801099))) (node (node (node (lf 368645) (lf 1974385) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 3441003) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356211759) (lf 138553766936676) (lf 35738356211759) (lf 35738356211759)) (lf 12765570287955625000986)) (node (node (lf 702645114753925252) (lf 16980484317) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 704517) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 12684861595) (lf 3277079) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 13422362641) (lf 1499191) (lf 1499191)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 1351717) (lf 3440961) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 12214517814) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 62129722712165))) (node (node (node (lf 647175) (lf 132507192107217) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 3391859) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 53332555816989)) (node (node (lf 819742003801809030) (lf 141303956250849) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1450033) (lf 16912449541) (lf 1450033) (lf 1450033)) (lf 1026932878649892996) (lf 6913024067)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (node (lf 104465886920854) (lf 16644186232) (lf 104465886920854) (lf 104465886920854)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 6641602578041397330052) (lf 3162443) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295844155546) (lf 128655343566906) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107619411) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p2473943 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14543a24dd79bae0d426e3c82911d126c64d88dc71181376e19384bc9b9f229c177889c9b7f1d3c3a54d8b8c622b7a6bbc45511d93556104874c9aa711a46cb49a995e61f8c575492188c623aa311cafb124226a43114d25948a20bc4958aab11e1188e56b874f0702039445988b51ada2bac5658a451256294456f86230c5e2b6c3d1878b158e2bbc1c286f5159e1cdc104837a95af0e0446549a992422bec6c589a915ae240c573862d15bd347e4768a4b924a23424d4c38101ca0e0c1cb8acf158e2b7c45988b106f20dec5758aff08aa08ac577862d15ce23fc57b8ca51aaa249669a8a9c92432bec6a98dbb158622d45658adf124203944d48ad7119600b44588aff1ada292c49289ad1a4a347a6b6c8b115fe22cc575874f005e00b46bb4d259a160cc45698d9b159d26a649088cb0e9e00bc016802b116622c45758aff083a36fc1aa4921805a00ac1e083d307aa2b3c56b8ac706620d444d48921130a35b4016802b06a226ac4918aa3134e24ac53e88b3116234945758aff15ce17dc457862f0dee1bd456d8af315de107465288d315ee1f742f78847113936fe4d68925149635de6e7871f0fda2bda6b6c02d00521d3c6bb4d5395f622d456580e515be354c3168ae7120623d447f8ad715fe2bdc6df8d6c9b5f2a8c4684d259b5e34926ecc92b155637626a9c8b5159636ec561802d00560f041e983d511922b3c56b8ac706620d444d3892b1556118c6a988eb0412084c414874715dd37663578dd29b5f10743468dae9baf0cc45674dd5955a29126d7c02d005636ba6e9c46311d928865488a20943b2ab450e4d779aee096a6e8cd091489373e3a787850f2237365778d2b15d527560438473128e29b44ea4dcb8ba21bba6e4c5030e6536462d48d909a930f0c6a44dc792522a5a4a5ca37123f021c48f894a9b8b104c1f64dc39b6223a26e0c331159536fe22a846306f22b3a6dec8c506f136ee3198ade9b7304f42014db7902201d24c5c929131536d642088e8930f2a444c34db391da36c669a8a449b5f0d546d6cda511a936ae522871a9a5700bc0168d2a9b5320544534da79022229a6c6c8151b19369664b89aa9b4720bc6d0c6f50e65367e37a87369b3b1bd441787510e69366e23a83789b3308ac3a34d978d5e23b26cac2f70135364e6c789dc9b2316ac47449cd939a10a26c7caa11351347e016802b116a347a523caa1148d363640b807492c328f44b04d8b959622d457d4d89992220bc6884d879a3a23aa6c2c40507f9360e41b873a9b0326cc55689da9aff248c5474d7d932e258e54c89629af72a3c54889de9af323b42db88ea9287021c094894312cb2a6c4b24d778e9e00b4014821304be2bbc186878515ed35d63f687511a09343668689a69ae710c41fe4d71906623a26b7c327098535b6016802b083a0d544d389a9135624ac49089231556277455188eb092e21944694d6b8bce228a6b4ca9314ae1cd26b3c40d11a935964d6825b131324944c44d63915e269c5568a7c9037206c03a4d61934e24ac55588e89abf1aac4744d5d91aa356e5468d5995422a7a6abc22b06f5355647f88eb105e2bda6a9c02d00560cc41a883671aa332cc4d34d4f905e291c39a8d4d9242294a6a5c5ef0de134a669489889a930c9c2624d47905223aa6a2c3bf06f5350e2b786769a8324a44d84d3f888201d250dc927143528565508a149a7b336c4d64d3b8dfa34e641b87329a6f2a2c69acaad155534ce3f68aea9a6334245454d2f951e2a4453b4d2d8cfa2352695c6f50e3534a653d8a929a4f117424b498195122602692c8b115fd348e1f589c592562712690c02d00560d4268fc351159527f649389fc9a3b2a445584d1b91662baa68cc94513f32a244fc4d178dfa22ba68acd0d1515344e28087329a232a2c687c92b155623aa673cce7135134364958aab11d9264e53689929a170ccc209834c9a132ab45284d0789d21c6a682c6f50e31340e2fc88ae99e3172c6784d0185421f6a67fc6f70fbe1f1a67ec2250f1a1d2a67dc8470fb533e637b87e30f8933de37b87e319461f1467aca9d19e72ab452d4cf185f6026a677c6f70f9533b62c982c300e933ae2c9867499d3291c673caa11519339607780ed19c526e61b387351372295e53d8a5699c7085c10c8c9d993a0042670c12d07f9337e09e867299bb11e41fe4cdb924a292a66cc0eb06d1335e109836699ab24844d4834e99a7245c0678cd1922a004265bc01103da32da667c69d00e9333621c8caa99971f543ed82cf0b2601d2664c2f703b9331e0ef81dc998b250c661c067126f245c49b4cc190561cd265fc913019e24464888010997b15bc3ec4cbb81aa32e60088cb780ce244454c8934996b2a2c659caad136532c63b28718995f021c2ed8cad92822a645054cab901a202c03a4ca988560ff2653c46911d532963f68ca3883a234a650c511193f15a426f4c9d810e245454d89429937250c0434c9991a2325e4918aa2992b136c3e94c93877a045a648c7591181323e115874a991b1d944604c8b80a209ea644cbcf0eb22f4a643c39b17b532165ed8c83874a2e92640cc81185e193460d4c818c6e18ec60f4c7f98fa2f6c1cd8bbe98fb0e241c78bc298f731ec62e8c650ea231ba63dcc7b18ae1d6462d4c7b8ea61d946314c7998ea31de3218631185d31d661c862d18a5) (ReplayFast.packedGroup 6 0x39c62818e709e77109446a4f3985ce0b941b34f3788e23cd635988ec9e6705541a7493d80ce28d449e4f319afe2302797c16b0dd53cb63f088d29e57227c2cc88a49d0317647408e3c9e53063c2614f279c9624947484f258372130248ac91500213c8e187893780ce24dc4cc49f1951227c2790c29f07f53c7e20283fa9e3b20bc71e49ef953627ba78dc0c302ba038278cc1d904093c5e0ed83fa995b176c41a8cac9e2b2aac4384f1380a2045a788c67d11a13c3e49288d29e1b085c38087349e1720dc4744cad995a021a784c2a107f53c1e20284bc9e0714047814f05836604ec0ce4f038ba214f2780c40511a53bfe3f688d29cff1fb477c4a519cfe294277ec7a311953bee48285ef11493be64388ef791a6356453a4db788060fec0af8cca903f204c6db481d903a01cc40f49f5953227d277ac22b06ed3bce1158df29de31da47274eef867211a41f64eed994e23ac775c45d17b51216118837e8907121404a84829dd311c4773c6bf11d9361e39c8a559b0e2952693cbb118a22fe41868d269dcb14642de85cb11413b8e2408cf09dc3339c1a64edf8d421a8c03a4edd80e201cc2244edb8336121a76cc5d910561d6c3f0886e9daf11f407c83789dab2ffc2068c129da716642f84ed187160ce422b83669d9f29fc45749b98dfa26e26cac0471b293b36199833117b1340e2748d030e2e336c5414ec983d63b246ea4ecb8dea1bdc630494195322502764cd3d06993b1e26d85729d8b1ccc6e887169d871a6463c4ec1810e03c44a38a6d12bd3afe199834c9ca3292c71e4b758fc623425b0c30d10f128963a8871680d72d945128b75124e02ac052806900d619e445888b317061aa45b88ac1118623fc5bd87511d6e14042818e50958302ac05386f0944b289405580a5158201ac75f8b610a86151428988b309f93afe3178b64942f2a4450b4a2596ca1e2c5124a9f90de2a7c53a4ebd8fc21abc75dca4b1c9529265488a489d730c3424e4eb3866238341c18eb29cdb1bd43ab8e6c9d6f1fb46d18e8511a13ad637e88371cc53ace55189b706d135564148d54937b27944de4eb188d20da2757c3b709893ab637a87ed12253aae41487d4953f2a8454f4ea983d60d42753cd3711d13a7e74f88ec9d4b1bd44178d1d915e23a468e8a809d4711541bb4a9f953e2342750c8eb1d3f34dc4604e9d956621dc53cca7b14f13a6e47c86f09d3311744754e978fbe3a4a74ac793114d3a4e37b8718928b25140434a3b947a28ea748c7e111a1278e010813d13c53a3e67a87c69d1b0eec2614e8b88262352744c1db05492a3e64687ed151d3a1e20e8e7a9d0b342454e4e8391aa07ac5548d4106993a064378aab955639fe5568a729cfb216c3e94e7b924a235273cc8d11cef24944744e75951e230251ccd59147139ce4158e718dfa1cca737c331069937560f58d04936737544d94e6d83d61c6a735c82f11d1248e52a89231cd32ac44744e678fba1c5a68ccd19010d399606983509cc7084c39a4e618662353610988af0e6a353453f4e5f88c6374c72ec3671cb72ac44dbca91136d39665588e579522295272ac1eb069a34f4683492b915e29f449589a7148a0d4430a871a924f249c729ce5716fd2c1e20288d4924f249c5b280a7014a01a456088b50c662d2c08880e100422c1c05580a500d62b0445984fd0a8a2892583cb65015602940468b0700d62b0472984fd0c5e2d843c5851f0a79394e3cb8a258c5e2d82493cb651ca61aac72a8b65124e26ee3198b4a924f2d4c05380a500d22b0449380f70782038408c492781ca2d942fb80ab014e02940448b0700d62b045ab810106620084060811907020f4c5ae8e271376249c512862b0c5e14045b085430f2e13f429e4e578c622d9272acb65116a394e3188b7e9ca3150c5b04e4f861a21c2726c8291141392e41688e89c9336c438c4e4799d21c62722c2310e99390e118874a93c715cc33b49299252278a720c5730ce934e62818d389c7f20b471ec6af11d138ee64b8e289c73118c1b34e3786720da271ac23f10e1325e64b8a489c670ebc2624e3189ce1c5a717c7e311ad38b634688d09c571bdc3f284eb0e2d38a63f188d29c4f118c1b44e2586ce361c4db4e2390521d12710c6f70fbe1d9438b491595362452668c5d9105a21ba48bc91709ca3342662ccc5010d384e70987c89c3f0cc41b44e1d8f961f1c2be85549c3720dc4904e19906e1cd270bc407093138561cd8333080e0d3264cc22b06fd24d649a8066951f32645474e1385c20a32708c7930e55383e19b8910922713a438b491192262442706c41d11a9382e1998e0981a60d3a703c4e91c0b1c5c701cc99149138060438845129228d45374dff850e0a2c32f865d023e04942a9854d197127fe54c89fe889b136c2c784fc88971134037844a9bfb1bd437b8c65108e31aa6fdc8d5153a24ac5558ca69bf30d441a98381080a13126d3c5ed1b4d37de115827c9a7f110c69f4df5909e08bc3a34df3876e0dda6f8c1b90d461bb26f7c59f00ea1a8c4124ded8b3613da6f5c59b09f9379e6f38deb17561da46104deb8eea1d9c5d94de9909e22926f3cc5b184e1dbc5dc4de59bca308c3b78bb49bcb1d543ab8baa9bc7062c0cb84c0999f1a7c6674de18b8e16ec4524a5b91ae2a744958a5b14fa1f1432c88ae9bbf0f3c0dd81169bbb)) (q (ReplayFast.packedGroup 6 0x2f0a7d4cfa907260e7c5df4fa997460e245d24af5880e2bd27d3cfa7187a1ad46174fa78d5a1abc6164fa586720d9a7d1cc530cfa311a7d0c5bf0b92150a7cfc457081a125a7cecba90ed230522ebc2a11b6d174e2eb85d319893e6e7cd8ba507522e227cdc39507262e127cccbe90fc62f927cbc2f505f207727cac22f0e993e4e5f68f7718053e4662e8e2918d53e3e1508f430fa93e367a187d29f1702642e287db15aa0a8a7c4c7870e8903fe0cc80fe9ef7172428f4e198dfa3862775ceeb1ef53e1e22e846917b53bae4768f771dd53e167bb8beb1c962fa27c1c82b0f893e060ca813e9eff3b2c7bec7e30e2d3dee5f88dd317b13de637b871696872d0c63487e318b53dde23488ec9eeb173442d8f19812a1b1a767c093011e1b1a764c88311161f4a6d1c19901f936063b4877318b935ce0528056968f2d1c5d2838d17092d1e1d1838b17112d0e3f087ed18b12cfe57e8b7f00e92cee5f28b0b177d2cde19582c916670af43ea4b2f9d1623443f68bcc8c6f2f2c5e3863717a92cae20987ed16162c9e6d288d2964701c409f4b1f8092011c3a64b1b8fa62b544134abb83b22aea58bc77311812c4e5c38b0f87822efa585c1eb1a152c165f283c1172d2bd6199839703d60d32572c4570716125a56ec56f09bd2b563e982c30fb52aee15f81fe955b0ce422b838b04260d9c550cd81092d2a6e0f48d0495331d5c7644a918ea2368a012caf900492a1e5708a86950b2b645424a8395a22a0a540cb01150129f65748a7c94f72bf453d4a6d95ea29b2533cadd14cd29665668a5894872b145214a4195e2290251fcaed147d28f65648a3c946b2b5451a4a2f95ca28ba544c4751ae528ae55f8a2a808700c40214039957a00e24ecc02713b102a601a8f1881370ba405440578062015a029c03100a501560188054809f027401d804e803b007404d401b8036026a00cc0190135009659f8024950f2c9c0124a85963e0092541cb1700492a065a3802494fb2cbc0124a7b96860092536cb3b0049299e591802494b32c4c0124a4396160092520cb37004928fe5998024947b2c3c0124a3596360092517cb2b004928ae582802481230244012408f811e0092024c0490049011e02380248087010c0124039807200924eccabb0049024e0498024808b0114012406793b2019a008c9d90021267e4ec899e810f28d4043491b946a246a501ca35140524ce51a8932927729b449d491d94da24724a6ca8912992466544891894532a2452c49c1951227024bcca8912f12576544895c92af2a244ab4931951224c2383ca9b0e0d0d0e54d834294132a6c5334a01953628024c7ca9b131d25de54d897692ab2a6c4aa496d953225b24a7ca99129d263654c898c92fb2a644be495b9532256a4d2ca91134925465488950940f2a8476749539542254a05fcaa1017d27ae5508a2a938f2a844e349a3955a268a49fcaad127d27965568a28830f27940c3494993ca25224e5c9e5139516e651e85b88b1728f42c54159947a05624a3ca3d128d27a651e8a2e89af29ec26b48af950e22ba4f3ca85115d269654088ae934729f445749a1950622ba383ca410e0d25b651f870692d7290c38345b9941216e22c5ca070b15135e4f584d692a7279c26b495193d2135a1a1c9a30685253e4d08342929b26941a1418792da061a0acc96b02b102fe4a780be9293254c05f494792a202fa49fc94d017d021e4a480869277251c0434067927e019a49cc93900cd247649d806680232474008491b9236004248cc91900213ade3a88eb69cab1dbc72a4ec58dea3b12672c03d19c9338e01f8ce29dcb01247724ead8eb63ab26c1c6fd1b053dce1ea8efc9dc701247714f7187aa3c4a7b7c3b91dad37563ab8dd49be323f46f840f3807a03ca189c0a106250c460508310834f027c0d341a9813e06a2187c0a1061d07be01681ee83e300b40f840f1807a03c210ec03f0439086e01f821a843f00fc10f450b8082142a287c0410a1d1436020850c89db00bc27645db8146176a027c029009d177605185dc81af00ac06b4f19857e3c62054c0a91edd3b4e0558ed29bdb00dc6f64deb806e37aa28fc0490a3d146602485188a37012428d451d8092147227dc03709f5015e02180568be302ac2f845f5815617d22f9c0ab0be5037e01980de81c300cc070432b81520caa194c0a906510cbe054832e837b029c0de40538086014a02ac04300a906fe05381be99e3012467840fd808a03f207fc04501fd08e60238238846b011c11a4101808a040227bc03709ed038e01980e2865b02a41964207806a081a0e0c0a7038108ee023823a846f011c11b44fd806e13f227cc03709f113fe01b84fe840b00d41024201806a0802101c035040507fe01a81fe9e3700cc78d4ec78b1e3b1a226c03708993dbe15e832c9edb06941cc84989ed705b43548f6980e6114a7b3c56d0fb1345e55588ea94ff2a8453f8d169ecb06d42624f638b9a16fc4524f61913e170445345238a4621ba7afc56d10a21f4a7aec0510a853d6e1c38cd894c329ec5304f5985ea0fea7abc46f11d53d5602881189ea734d47254f518f9e19d27a7c13b07f93d361a689ab952226aa52ecaa114b93d2e0ad84be9e930a4417e4f47832a0ff27a2c5ed0ddd3d0e401880500e93d0614c83fa928325040434f3f8ac21f4a79ec2c30549) (ReplayFast.packedGroup 6 0x249447650b5a16a1174235846d0666104c3468e8b15462a7455389ab13ca34d451d8d211d7e40ac7f7834f1616078406780d3216e1ab42fc88e90cba26942d887bf09aa42ec581c557140a019c5818010a17701742bb86d3034e25bc4a090b991662cc285bc8b3187d42d6235846d0666104c3468e8b0c862a8c54e8c4715f62d045be89ab13ca34d435685f91d7e0d3c474865d134a078406790b38b62135464e50b182f602d409450af8dea1d5c38d50ad82fa41da855c01b147942a600d8a7aa1230ccc84850a7864a229a852c83718c9428e4748db5105231943c3889f0e8e1f54175832504620a8a84ec1e706a5152e235846d0666104c35888e7128a326c48c8cc32042152c3f487030f89426e3dd828ea1133afc7f7907983c232e283bc3331fde0d3c48e80b112d204a2141c3331f6e104c83b907915ce2dac1418081185e17dc35f909d11d90a0e63c8bb116da2dac57386510666104c84d82d321120e141cb839d17c630345ca8c2f0bee428c4758ab1155e26946ac89c71d16234c1f683eb0d261a543ee87bb05020a0c48e8c4f197a25a43ea81290fb202b42e38a7d1ede006a851c2d316da2ba41998413105220d442182e118a231341f587850e8a1d1c4e582311552234c7b787dd204a16f444e508996d62b9c19984132142422447550a18666104c17083eb1392427e4d58b0b2101426e63c8bb116d62b9c3288333082630bc2fb909b213b2ac455789a51ab2271c74588d307d61a4c34a87bb03aa0abc49e8995051d426e5968ae716d6104c4758d791276021c4a08969132a426474588d30d261a5449a87f9210142661998aa3153a26ac4d289c507da0fac0ea87c1051e01840f39097825242560678352a1270ccc209908f1af242265588aaf135635644e3902b1fde3a2c1f686932112258c49a508f8666104c49d894112d2423c74588d30d261a5449a90919fde0abc691cd23134d423e1998aa3153a26ac4e2908907d941e619984130d1a3a2c54e89c51a6a0fb41f588eb11da365c3598c79175a0b8455186510826423c1c09078a11f0b844d583331d7e3fbc1a7908903c218244b489a5132642363e0828ea11703541a95089866640ac1a79087819e04a283bc3331f6e1154234845d18f241dc5f18c0d077630bc2fb8fdf119622cc3ce878b06ee312c6288c4d04121bd46ce908594ae2682841c78b119542064598c4aa0ff1e744655077a0ee41f63168baca0f722cc5d95077a0ee0e043468e8b08d611b43169079954626ac5248a9d0666104c83881eb11960d4c3a78d6d01aa033c304861520f2268c38f807b00fe1bec37c87f90fee32e283ccaa314922c945b18c9b20ca232c4d2874f0c1d41de3468e8b154626ac585862d20e141d64598c0ea0e722cc5cb5071916630c2837c28f07e141b637b8bd0a0d72f4c4178bcea0d32f444168bd2a0cf190c5e54917a0ca268c38d833f122d419637d86f91229418e41b8c4ea0c30e5c203845d0666269c6c789c51a6a27741f683eb11d623b424c817f05c216dc0a28941123e25bc51b81a90c661b0282fcc51105a313a82ec5fb0bfa245282dc2ff098541660ed82a29d8311b476050578bee30ea7b6c4071ed941564d18a450e31414e01d803f04b5414604e80a104bd413e1f6904d823619ca172c2db05ca095a825c8b716dd412645b8c5ca08f1014822c11b07d9410e6bf89c89f7f0da479c8fbf01e54106818828ea07f13a438f503d905a30d281dc82f182140e662d882d18b140de609882d182940d637b8c34a06721bc1278874a06317ec38189a49edb034c7b6902f9b260d3a816c2970fa940ae1998411205303541a75027831e1302812c01d0032011a811c7c70afa1f2a810c965131e0a3c1f8901f816204a27ffc1eb0dea37544218ffe9f9b1bdc41f8fcca03b069c36949b183d61db44d88ebea03707ac38f501998e220bc633494385c2250a80bc5c51d8d1a3e34783eca02b211c3a25013905a329a347c9cb156d1a2e347868b198540461cf8fef86663fba807c3510c1f22a4307871aa01b20bc653500b899a13b2804cd5115e9401e4588c46a00b135468686f70df624540088971140a069c36985770b4a155a801c5fb0bfa2442800c0d31709181e30389189d3f11741d28e9e9fff1c6c64d858719853ff623688ec9ff72dcc59a8cc49ff318145034ff78422083464e47778eee23027fac8371d4f3a9c4604ff39c2a093c24b4fd997763f646374ff1861a125a7f7c40f1fdb079c1a64feb84be09740e2821e9fd3181c302812319393f9e4ff89349fcb31547f1c62d18753f864e48a2d1bfe0faa7efc62d0c5e307a7eec929156d3f6e2348cd69fb30c341cb84969a3b1bf441b8d1c9faf2abc4744fd58b9614627e9c82911393f463bf87449f9f16f42f84fcd8e32326c3f28cc29f9711b42358cc49f9324644c8828e9a33049465c4b69955e23b2286c04108d623a42da8d190a1928be5b4801d0032006c5174aad861a2ab27e3c333140d3ede7db8c789f8b27946798dff0f8d3f0e5fc8fc18c5a2fd27d8cfb1024d3b062358ec09f7f25744a24fbd91622ef27dbcfb30c5a3eda7ddcf771f73281c5574fb7916231527dac1a7123a25ca7d9c8b118753ebe37c8fae9a1b11746868af49f63259464d4faf8df632727d6ca010aad3eae7d583a507362e8a7d5cba9073e))) (q (q (ReplayFast.packedGroup 6 0x3ebc4808c0d08ba0e5c80288ed1af223ac85090bf20c22a8c54e8aa913562714494902b07da12640bf9095a1ae06a2830cb6b165a3a2c341906115ea4202802c39708260ccc5588aaf156e26ac6ac89c7125240ac74583ed09321a0c349817320ed3ebe0d3828318f223cc62a841317622dac5738b2d0666314484c8faf11da35e44758835200a2a8c54e89ab138a0fb40bf8c9b0d9e17e484a50bf88260ccc1ce854b134e35044e28aa907da3a2c0bf8683211d3ebe2098aaf1ab23eba84dc1d5213542b64d5834ea1330a0c63c81a711e6314462a8bb1215a433455190bf135630bc5968ae716d6430c209833321314366236846b1282282c34986951f9643f43fa83090eea176c43a50cd88262dac5738b2d1d16234c34986950fea3f2c85fc6bd185d42b60d38c79050623cc62a841317622dac5738b2d0666349c8028aa3153a34d44748833218630bc5738b2d213317dc84ac9a51166312c83ec1eb212a4192805c6930d2a3f2c309909ca00b104c7d7c8d30fda42027d6c93d132a104c19990ac9a4f104c4d38d411a6a2aa44748e8b11a620cc34986950fea3f2a479cbb116d62cb419983df11ee23cc6068c5108ba101c1cb8d2713be27744ed89ab138e34d47f78ebf07da0fac47689ef9af223ac0f0817f05c2219e64d882d2199069e83e90ed18f20a0c0d390bf0826401435986b10d5e1a347458a9d1a6a23ac5928b630d9f0ccc54e89c507d60b841f68aa3135643ec043893b193626544b490990bfa417409481e121151a2e6d28e8a834f11740d3867f8c5a30222a5c39d1c11069e48081a70d5e1a345b18b250d5e30dc19984131d162a8c4d58a9d138a2a945308a7911ce19fc345854b0fea0c2436788748a970ccc7458a9d138a104c23680d50d62430c4b286ad019e04a41f88aa3135643ec5528a610a96075430489a48d170d4c128824d03d61b3c43b91068cff0ccc20990fb0d5a342c1a78fef20560784067854a850b36941a741a7882644148788aa3154e288451d90f7034e19f41428041007a17e43158b24850b2a7469a88e906662a8c4d590fb154e28ec4f2845d08d611b42fc867f1f5e269432e868b221213543df80651f5a430a0d3d0f10666104c55189ab1492069c59e90b90fda07ac3b483530c2a406a0d3d0f1154e28ec87b8a9d1a6a23a44e28aa31356261c22e846b08d211b42098333034e018403281e7213a1a34067862d0c8227bc861891f128a43644b28a11126226043698129009e17741f8882f0612219c142821f04b127be4198c36834f43c45538a3b21ee2a7469a88e90666104c55189ab21f61a340d3806301aa0d4c0f081eb0c8227bc88490c293df285c4f7905d134a402c30c41a791d20ccc20989ab21f61174235846d0d1607ac1a980cf0c12269483289712186069c2d586d28d1744243459106a1ef1a3487b51099066441e4598c5aa20b104c199839d21e22a8c881c9ab1c1143c63468e8aa15b342c85690f0a203002c058909d051d43fe1268876a1df1fd43f690ef198543f618487f510e143ee015802d06a543e6510862aa1ef028c04f86d28a1b23b42368f770a1a3b0431550f5850220a441a828f132a24f43ea8b768ba7028c2e950f380c20ccc0a6814506a643c61f881e1051d43be575877f15dd3db61cc8f6ca1db31e44588fe2a1d7415c503501da04a03ec1bc468b993624ec3458973203943a622e88eca13b0ccc207909ca1cf170c2b950dba1b619ba872cd5b1d15438e37a9048a1bf2634147467f8cfe437a870cc6b0dee31727f9c4071fe5437e08f865ea1bb197c2bd8664a1b7065433a501d8ba6407286cc1a721af24ec4b950d584661d32869c22d06ed32d63b08213118232d47d250d1866643424a1c333069e0fb41f580cf02fe250a868c4111e65433e2c48cc2a19b263c14750cb83c20d427b6c3331ed943261f890c785021f52859caf520910a0e14190b2a18b105446982af07d5430e236846b193543063fc8a9a9d630ce47584faf95462a744f2865f0cba04941f385b11f5e269285ec641178942d62c685f0a1673edc5e541a5881a069424c509f96a6006400e801b14b13ede3168bc68aef152432e428385063edc84f857717622d345868baf0cfa42fc745846d08d211ac22e8a9d13ca34d435688e90bf2191432e85b10c8625044df83ac8aef0a0c7db8577216630f47d388ed1adb1a0c6b650b39f4e401634690bc9adb24947454577a13e0e7c14183331f6e11b42358577165a2b9c5b58c3d18a63e9c34185f91d162a8c54e89a513ca34d432e865f11d216c40928c9b20ca42022bbd09f073a0e5c1cf838105063edc2bb868d1d162a8c54e8aa713ca28ec7d186ad149211b419985f9134a197432f811f024a18b432088b3119635b461886f5200a2cd43c58b209f4718b4616457788d611b41998c471f462d045be85f90d5a3a2c5518a9d154e26944f28d351476197432f88e90b621efc26a811f123e24ec50289730aae069c2bb86d2a13f0a0c1998fb70826427c5d88b4d158e2c345d7867d0d5a42fc745846d08d62a8c54e89ab13ca34d475f834f11d217e406789a50cba072c859509f85063edc85a8c3d18f21a0c745909f154542d61418fb70666104c85a90bf15c62ca45b3868d1d162a744e28d3507d623ac4768d7905c21acc84750bf8cfa1ab485ece8b2177) (ReplayFast.packedGroup 6 0x22cc62f876903d62e0c57f8b0117022d1435583330d7e1af435a8c490bee44c41ce8ba103761bb437886790d361a5c2e880750552162c4c7855b0822422c4d689a719b6271469a89a3122e3a5c85f86fb023a41ba2c5cc9b21863a722adc7691402330c3f7912509d6291452689a30b161bdc37c855aa26317dc48188b318be0ccc89889a713461bd4633863317420f4c465878b226b18bc61551318ed207ac57f8b81168a0ccc1a8913101a6326c8619135174145063b48e969297252c360513f8dee395289ecfb911d52b5e57c8ad7116231c48758c18a27713742e18518a2331bb437985bf0be543ae1cb911895af2be414188b1222622cc62f876912060ccc89d8ab1155e29244d5912521d62b5c893cc2b0c5e30ea56bc1eb15fe2e045a286f50df21bec63391270f162b5a89dcb831602240c1ef88ed1eee23a4725845517de20a44178c6d0776319c1bb823322732cdc26184bd037211441608cca9d2f07ac74b513791d2392c4178c60a22722c4638504387d6410c460510f8c8e2eaa57ccaf921673e4c5dd4ff19416176a7c9c631175937c67108d7b9b62392a4f7c9ef1fe12be657c90b31be2443c19982831f2635ec6148775222630e289ace9d037644ce2e886f0a26307ac1998fef20560d4466180cf224a4194897ccdb1341444e35586b5188e1a6482485f70dd217448898c6b105a1bdc3ef89a114f221ba889d1130cdd35ee1cf8773162e2a4c4c488b720b62a343238d7aa25b00ec01f8b31224707ac12d4d7b8666363c6908a47164230840f5912506a2183c6bd8a06a223028c0508876a17f11ac40dc83511d5206640c881aa0b741440f58b6e9fe706ec1dc84be9f273e4c61c8f931fb318bc6144f93873e2c5c5468a931516291c6c789891a6a23b447488330c6222dc808839f066634843b9902b158207ac8929051164a3f2a560c6471841249e4938ac09be331bc3238c269af71be437d912695f32be488d8fd918e2306485f845d1af63fc25a9d11b182a117474f88ed15622adc4d58ff295f342cc199828315f22d4c7c98c7318721aac35a8c470d3241242fb81eb16fe2bf46f886ed0dd206ec2f48b9f1a7e0e7406988e506a232ac4d38c6b20a71bdc4d14f93a19a0e7c58b8a8d1b1e40441998d211526262452387730a4218c481588b7186207ac892905106a2330c069860f125e281c02786f90df6096c01f9126928f17e419980cf024a251a6fcc82d11d52dee496804e96a731bc638839f16a62a345bd4b53873e2bdc59e848d0a420ccc5238d8f202222dc62d81eb0eda0d4446080d30c1e033c5498a8b122e26244978999009e097c12d82d706252be629090b305062be46fc8b45170231cc85f839f0ee62a4c54589891a6a23b47bb88e908aa11b42358bef105e20cc4a2893113022d4c5d0804f03760ee482d8fea9bf30a0c1ef911120a62e7c0dd8f93155e37e461c4f9396fe2bf447688e91c963e4c22a882918d60ee425f84c30886332c1748b369bf30a0c82983330bee2e7c2908a471b1e281c8918ab11566261c53c8df90e124122895c5db00ce2842894c6650cba049408f8681197137e65cf81bb16fa2d045bf8afd15f60ccc3658c5d1b0207ac37c86f50df644948938381070a422c8948cc3126a24bc4bf8a0d1222013c0678df906a60bfc2028259097e087c22a80850bb63a72894c2a906121fc476f88790ba21bca845c3330822422a893c3331fde40ac1a88cbf997e24d2892c4eb0fde406a891c28303762df45a08afb06660f7c47688e91f261154236846b10660ee464d84bf116e101483e8c5ca0a70ccc1cf8773162e2a345498a8b148e363c4c48d351a4223b447488330c6222dc61881eb20a20d4430780cf20a6245c86151118c964442890c7df0e2d44463198c3895f331bc638839f15f223b45588d7f16f723043b6911095f32be45bd845508d22fac3258b9d03760ee425f84411a7e3b7c2f486f2a23f301c88ec63b1811446622e8ff11fba23b2889c56d0ace17ca887cc3b185618ec63950b38506443c4848fd9a226446488d90b31a82363c54b89dd1fb1446e1cf8397182d42ce8899119223642cc54b89291fe230227eccb171fb1446e8899119223642ce58b90b3182d446e54b89290c623f6288cc45d182e445e3188c0893df277c4ee89db1356271c69a8fef1d7e0fb44f783ea9fe3101c7f8511595ea30fa889cc6f073e305420389b1222322dc62d4ff392523fca887c8fd221b4334639510b839a0a3a754c0d31d5143363188c3a9fb3305c2038fd89fe731bc7f98c14a17f31cc638839f162d2d4e31f8c3a85070a0c0d38bcb219a42fc5a9910912022f0c22e8bcb11da2abc6ac868d1acd2d4e0d38bcb16a644263578bc69d3b20d41818e9ca20f1a44882c41711a92d4e14190cd119a24340d390bf17a62f2c3208b52a1ef105480ec7f511a52d4e5e28b53203a23b271acd9d0fda38d46824b5388aa11a45df83bb16a623a480ecaaf1ab21a344598b2e96a72d4c5668829105e2f3c3c587470e8a08c411985130a2a407402350ed86260ad420a88d2a1af1fac46950cd834e2f5c45890be9d3b3a7447550bf834e18da850c2131f494266380820d0e69418626d858f09f128e651c86d2a00b28ec3694faf815e03ca479c2d904b9069e199828318f2069c5968ae716d62ec44798c550826)) (q (ReplayFast.packedGroup 6 0x1da43f68878807724dc2868aa31442292401d8041007a42e40f587690fda1c6459288a90c5500ee2868a9d1a6a23a4419833308262a8c4d590fb149211ac2368c9b007607ac3b487ed20fa1c6201dc50d153a34d41998413154626ac87d803b073a0e0423490eb1166303c5b88b9703761334838450d9d161a0c28645778dfe2692286c41311a61fb459f8d1b21721f843f990f71d1600ec23583330d2a402c693891d127a20cc4b4899511d22ac45578ab31442271c53c90710bee184c286403b88d611b42098333165642e468d8b3f00762a8c54e89ab138a279469a8d0b069e3fbc4748e4b03c220cc64d898f051e0fc40a380b11986408448a86871fd215da59fc8b316dd00ee20988d30fc21fcc74590f71656346c85c846b00763f2c41988e915622abc4d589c70d063eb201dc46b08d211b419990d1029626b44d38989138a34d41f888e9105e20cc4328861167e0a3c4ca89910076021a59fc1e1039a095a49bc4130666134c4768ab1155e26ac6ac8e8b1166316c0f5868f8c260d4a269cb7915ee1154234846b08ba2fac60a83bb1206232c459874f06ee316c10484d3073a2e740dd84c3097e0bac163832a89a707ac2098b0b135a35044c48aa904ae3a2c46982b521da1a54349893684a3104414184d3228a382459f868f21ca45147048b7d16821aac2098c390d7e1af41288a9d10cf34d436788ea84a3446c1ce8b9f03762df45a08afb08260ccc74588d321ee19e43f986eb0ba21a5448e8cc312d2326c2c590bf04a22ac455789ab138e0d4c84383ec8d1f2cfc8a28e0916fa2d0457d841306661a3c35c86bb0caa2a8c54e89ab138a34d46858fef07d642fc47581e110cd195635d86b908260ccc74590f70caa1a1c34483ed1986272c64d8ab7217d1a3e8a28e0916fa2d0457d868f1d822a72347d1451c122df45a08afb08263a2c46987f30d2a3b044d3868f20df1afc61c468f88260ccc84990770d1e42fa760c4130666271469a83ed217e35e40bf908e967f45147048ec120de2a8c4d58c390d6a4514704839d173e41bc54e89c5154a29e4551845d182e06ec4738b7d16822bec3558413066630e435e91470bee268c59f82530fe61fd4669cfcb2116094487f4b3f8bee2d045be90c3188e285c235846d15f60ccc36585d10dd61a6c34b8b3f055245342bf91490c3240c43828cd2a29b11ac23689412297282c31785daa293259419980630afe18640679021025207541f8425390de094c43a514796fa2d0457d86cb21b143d63f6886e9d8345147048ec11a822aa4837ce8b21ee2df45a08afb1d3a402a760ce090826342c0f08ec1153a41bc872c6b5187141be4e28333069e3fbc235846d16fa2d0457d902b019e30e435e85f72186268c810870312293b067f78b7d16822bec2098e8b11a643443f98fcb1d3b1af461c4e0988260ccc1cf8773162e2a345498a8b1ab2363c4e38a791a6a3a2c46990f721f60d3485f90d10fba1fcc3f081e11c120fac87a88ea9c134344199841321f6239c88889351f5a263432a906e96a70fac3db88ea8b4f0ccc20985498c260d3a269c41109a6446c2a490eb1d3a305c5ad8b17151634d44768ec111d115265a98c6e89a7104420983330506451426988ed15622abc4d58a211afe35644e390fb1d16234c87b83eb07da1f743f987ed0fc20a040a58549073e2df463589350faa1f644b1898d0b8e1a0c8588c390bee26942d3862a8a93052c199841321f6342c58b81e116fa24d44c6828f0d06020483b44d388262334199845508d215241c0839f073a2bec5bf8b4116fa2fb45cf83790376039461c88bd0e12349c2fb84cd15622abc51089a51ab218ac74588d321ee1c1c26985090d2a1a4c30987e1126a0d4c0f0896c8a933a74704854918713826235846908da2c5c5458d3511d2392c4178ec121ca38228a2cc6f213b18c461b4ec1906620bc7f783331a4211ac23484130ee62c5c5468a931ab2262474588d321a21fcc43289391f9600ee4c0803b1fd5169e26981d512da0a3c39682d310b514361a9833304a20784126828f10ee0fc42d390b10c5513362fb833311d2392c4178833099a032406781191d82015c2908707154628844d2862b09a61432383ce8b21ee402a266d0c308260ccc84e835303c207ac8058e8b1546285c4d28619099a1c1a805c6950d263f2a6b6c6870d123f2a2a4cfbd201617fc8728d6d0a91450e6ac86831d1543965be8b170d0643922a4c8e91066342c0f08fef0666104c1a78d21218640ac06786831f962454745854922632a744f2865ca01711ac7f783331a42104c8058ab1155e35fc6ac89c7162e3a2c4698b7d0d2a1a4c3f08faca01711ac234846d1f7a23a4725900b105e38227dec6311681382668581e11fde2df47048b17043e2a347de897ea01723a44198e4b08d611b468581e11fde0ccc209834f1a42430c815900b20423a2c864c9cb15513ef61998413069e35644e38e8b21a2408274ec4130666269c6a089c51a6a2aa454b88ed11d2392c74588d321ee2c5c414883318d61f743f98afb16822df47e5814b2191382604e80a116fa2be63b98b171a520972208caf908223ef2580c305092d2b5e0dd86ec93df0e64704441195f20ccc1418ad7082222c45a28b8118e2306422e8407072e27ba208c8b118e2104461d455b8a5e136427c44119206) (ReplayFast.packedGroup 6 0x6ec394cac500a61ca25a9c41108ba094414181030c962bf45bf8c1700a61ca4595c649185128de5cf8b9713630e7c4d84777908e1d1a394c905124e17bc3c985450e5213d444e88a710520c9403a81b90de61bc433c86ab1cee3a2a12dc39d08260ccc4d689a71a8226244e28aa9152e3a2c46985890eee2bec5be8c2918ba01340f58e290ede1fe412d825f21da265c4cc898d1986052c88583f08eef104c4d887771841289e5f68ff3173d25b65ee8ff3171d104622e846904a20ccc141841111622fbc60c88ff0776232c45987850f3a317c6338c2b03d613a437a90af148a415c4d149379a7a42ba433c6b911d1143635a8c3088231174234845504a20ccc141841115fa2dfc6398c1711f214342028d3f0d4217b440a86e90de61aac25981bb11462e7c4148d610a95143647c8bed16fe2bf47f98b9f073a034c45b850d18ba1a6446f8edf03d6311c19283510bf213044d386e3134637f4451441188ba11a422a83df0822192c4338b8317de30645d0890500af06ec1dc84c3058e11440b681690de604642f7805690cf0e7c202864b1362117423488b711f2249c6078aed172e110443381bb1dbe245e2f686f290cf34fc018803315a22b14327c1bb07720462208c39f08ba11a422a84111362192c32788f9116e1c1e6078be51fe62e5a208c45d08d21154208864b0c9d1b3e26c84f68823217c234846b08ba103c208845511f2249c45b8c0f15da2f942868edf064a12f41dc864b172d143647c892711ca36340dc850c88230e7c199870903d61db44608a8d15262a2c5238d8f131234841a8912d019e183c48b8a0712fe266437d86f5082119562fc865e8c9f2fbc60c8ba1120a3fca2d3c3251145143626088930de5104610f831304ad0946141841100762ee4128850c8a530c241f5450d961a2b1c5a6841306663e4c5dd852911da42fc4758d79105a14345518a9d135627141f583ed02fe24ec0438c9b12d2265418483532116033c09485f9134a419483d450d88261432294c413155e3564286c8d30fda41ea269cce7069d0c260e382ab051d094620983df08aa11a422e8ba5175242cc48183bb17722b245a788cd119622cc3a78377176608243f688d31546292472b8d9d176a1e2c119873f175613a438b86f722722eda0e5c353210e0fc20acc7651765020e0e581f08077104414182510076134c0ac808284a7343c54e408388260ccc12980830146028459f87690fda3bdc43c4253a1f6346c6a087ed1552234a041c4130666020c0f587690fda234c5518a4913561c7c126c61506a5075683e8c9a8107020c1ce8385117e104c19986cb217209345518aa5153a261c53c89c51a6a0fac1f690bf11d635e40bf882d105e1b3c64d8941128a1ad42fc898f144e26044d281d5051e087c0f387f50612193c3ba82590a5221e2126d0b908260ccc3658e8b11a643dc32a86930d2a1f8448e8067198624d44b48a1120e21afc35e85f7193620d418190bf15622abc5598e57134a271c53c83eb07da143416e8129001a25b43ae88770e72140c2ed408396562cfc5958d1b08260ccc041824d1656346c2d389a704a5169e745869521ee1a4c49e89950826234c3f086830666271469a8ec107d642fc003828e84a7169c7454083810601fc04286b9212509365518a9d1356271469a8d0b1fde0fac1f690bf11d607840bf882d051e265485c808682b300ec47384d308260ccc36589370e0e2a8c5528a9d149226ac53c8d3521f605640f587690fda422c888912521fa094c80d8cc31b2213a450685da82b30ccc2098707154626ac87d8a9d1a6a27145528a79154e24dc1ce846b117e1b2c85c8b3f20e609343f987f50fc2219c51b86b921863f2c4c780d521e6047c0ac4a378d9622fc49b870715462a9453c8a9d138a34d485c8b3f049a1fd43f98333082626ac87d88e720e21af451b8cd290cf1aac33c858b10cd09361998413135643ec1ce88e708d611b41298d91218625045058a27146e1ad45a985db0eea3be487e824d2116330a5a9c5d50c9d28de236846b123e28dc4a28333082626ac87d88e721b2430c50b86c10bee26948a6857f16a618648188705019e24625a9c06522911c1e20988d30fda1c1a49bc8e708d622fc20983330d962cac68d90b9167e1c1c5518aa5153a26ac53c89c51a6a152c8158d0b069e3fbc0f080cf126e40cc3f987e11f961ae47d6493788d611b46c890c312823f2c48a8a270baa40c432786b520411c1e59f90b91a361c1c35e907090cf117483a458b92062b5a269c03b09a62de457b8b3d0d56104c2c58397073a30545ce890303761bb433c8e8b186e2a7435f86bd0d6a219a2c5c4130666162c5518a9d1356271469a8d0b069e3fbc1f583ed11d635e40f080cf02fe0b844a2808712322654820458b88260ccc74588d30d261a54848893d198629a42c587fb1616269c4e28d3507d60fb44758d7902fe0b8464d458b866613344d59031069e033c84444cd93922ac45a9403b88260ccc3658937007623b45588aaf1356395c6ac89c721f63a2c46990f707d60fb43f987ed0fc2052c59f891d127a330c49a8969132a283485c8683099a14341479003010220d416e89a5025200344b6875d0e72162c29285da8a1b26ac0f081d506a618344d244cd810602148808128807724dc2868aa514f200ec05180a1167e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b641c18463232e2a048ce88eb1af23ba4013803306cd009e55f8abd1936282420e8027136a26dc6ac8d8f140e277c65188d5069a1ecc0ea919310ca0ae434987fa8067005c00a801315c22b148c683d5147a2b441098af10416082455f8abd15fa2b64231919d1af23ba40438a6f193623ac414841d06620e0c0198031004e0da471380ed022224540cf849913be27744d590311ab240a44228ca30e8e1fcc877519d883a118c198838315622adc8cdc9ab136e24a41a68367047e464a8ccc6830d6a42ec70651979162463a8b6c017002a004c5708ac5231e46341ea8a3d15a20cc457e8ad90706117c180820f06ce26dc4ef919322d9465635a8e5ea327107424b5191854a1002230c331070611840778368a0f3079c83c5029883640a270bc38308ae385a713cad106622bf456c838301ca389a8c7c017002a004c8a8c63114f500de01b80310f4245428c6c0330062004c08a8119031604028b7c8ed1af2252a570c017002a004c570916ea317114c1fe5167883a034c346916695c32b4457080eb06622bf456c8383002e005400988b115021074069834f134e32cc7135167869e26ac5518e0c95fb454c57e8ae10c5a18cc8b3512d802e0054009879d0f1644b28b3cae922ce2b1283fc90120fd46264168cfea30f0bc43a35185846a1d1a8c1c2350e99460641e8940a2ff11c41b4818311d945f63fb901b22f7161446851798162049a8bbc13b0ce545d61fd82f105494076211901ca2e71ab4476865f08aa273e08d83fc885310a448e89ce9bb723ec6ed51718c622a1a8b7c64b14f545b64588a80a2cf0f4c8b3516b916a2bf28b4c69311a1459e0198031144d45962658554a2c72c1c1fe5161923a273c213515f827619dc3e884029c6b1da471a515d93462a2a6b4c213072635a458b515b90de1494399515988560fea79ac46d1e69053e24e814f092d3ce61828f3910e1455e2378f3911d5455614f87d4a2a718c457051518bde15128a7c76d03d6391e72388c0a29b1d143a5884f0469452637c86fb122101b60368031006a09ec13f82eb0659451e1868256a28b3bdc51e5139905e3be2896d12d00492c9e593834ea25f139c5404ae5861a2b92896c4e7148144ae2818e72a2171ad46e951018e8e1d3487fc78b0a3143ee2738024a1e71fb401250ed81aa43ae27584e51971439634688d4a1b3268c54e50b3831e0702749c1ed1d25428e404880700e9424e038806f104942463ce8544a11f141c2848c9c888f11142238074a113115c8198368a10f2a8c469507d8bde150a83bc4d90a3d41062f786f2a067281c4da50219052227a805c1610801335666a89b49fe70ff416084029a9f1d4437a8dd50426353a697c86f1a5e23027f4c1890dd53f4e16e81cd05193eb61fe840105e63cf27c8c30d0ee621da77bc41d072e07ac7044ec18ed21bdc41687171d6f3bc474bca4714e938d637b912f1d2d160646988d10842107c2c0912a9c1329244d587191ac322ac1a64d27831e06f268dd12f0e2d29f65b6801b003229f2687c6730cee05b42c8807499cf1bec19a89a4996f079465b4cc188461b363fc88d28a471bec19a8a0689cf1fb437a8751105e148c47484e70e663b1475b8a531cae00bc2c28a471ab229dc68288d3222221bc0ab82b700ce36443668a1109d2176a273c7510dea1fb42738a7714ea29246ac87170c2223425bfc3b506ed29460208b7e89cf20bc29188e90b66139c02088eb14a206143a886f50fda44444378941123e282c4fd8cc10e2e336c55288d119a7160436685da998316cc264857f0a161abc2ed4523905e1d4437a87ed15622abc5598a491cae356453c8d050e2e34ac6ce8e3511a2234c8888871056e07142c282d702ae330c49e899912f60c3c65181ee89cf20bc3a886f50fda139c4748ab11566292453c85230e2d139e417875109ce444453b8a491d59139e41787510fda139c292886e89cf010441787510dea1fb453b8a7514e629246ac8d351a0a1c5c69588d111a623ac15b84e702ae29445bfccc316e1294641787510fda0b8c16c8d9d14a221c25b8c5b316a7061464d4a3784560efc13d496d8f3601442a047078dfa3302208c76d1181096e00d801d0089015e128828307be1044466870708962414209846908aa249c4b6825b1362015c5f6425b92da094414183df08222334383844b120a249c209846908aa2f9402bc25b00ae28da12dc96d0822094412d828292db094414183df08222334383844b120a249c234845516a625b45f68057173d25b65a9825105060f7c20888cd0e0e112c482846908aa2dc46b9864717ba25b45c74b7184a20a0c1ef88cd089624142f7879316e22a7469a8631172206ec37986f102da1aac22888e910263f4a513c1bb023125b61dc81bb09860464163816908a11ca635c8db48e0f1044209845d08d2115412882830e52096c38389b112d91c1e60789050e0d096e209845d08d611a442f833307be192c2a58afb16822df45f68c1718ba269c6a0825b120a34d455485ef1d16234c7c886790d261a543ee87f90dd23f2c35590a28e531174234845504a20a0c5a9872912db305c4828a268e531174234845504a20a0c3948647180e24144b6472988ba445c208846908aa094414189050c621ca47f98bde8e532414493872896e30a0c1288905124e17bc74586790de6) (ReplayFast.packedGroup 6 0x49b60698387069d2b962068ae4a4d71ac46da52698826234a933c4632361381e37a8e06a4cb07641004d139a2614f2931c2a10fa9498620e925f9dee421a92ec22306ed496e00f80e09c6f115c71b42d98932127c16c8310a4b31e8c2a2525786620daa92ac6fb038a1c62929c0230a31494642188eb05c64912366c4150d99493e3fb8cc49eb70cc47ad524d9cb223ba925c40520ef39ec4754b6d81fa46a25a7d09120ee150a034c069169e2db2924c41f1985491e23388eca48b1bd439a5243840e0772916c3c101f9394e1d284109a2f1fc449a4b8388c61bd43ab821314aa1cd25b2c82d1a2e3bc25aec27f04fa075c1024b578d5a374a5a7c62d16c926ee41a8876924f054424c40ab86620d3a053c7e3194502960a083fc811b1a243438cc280d301a45ae89271206394a045c42101131a5446a406980d2394a035c4e10c3101a605389bb245a2e0c03580ab0dd61aac45a808b0112023484f806907820f545ab8b4f233a374a034c0a7014a01a408c811701820382687c3051a1d48e632e88d10a8e48e2920c38d01a610741988cd5245126ee4dd8b64a47f20d47ab523d88ca48ee42188eaa4731f743e952378fda485291ac40d11a548ce20f8496a46316a42db886ea45f20b474c522d924e23d4729522b8d561baa914c46319b1489e2b7866e991f1e0c6475225861a127a135c74d0e8a09ac3d752238a8e19ba910c96f0351487e3b98e4ea43b0ad424b521b827a100290cc7e30e31485e34388d09c0b1fb470252158d062342489c7671225484e09e86749db33b643468a751ab23a42908c5d909d221bc74b87169c0f1a3470340ff81fe031a907cf170469432e19a90caa41b046408b80c10201482e3ee88a0a413150c83b8544a40f021c902c9830435480e3e985cb09bd098623a826102ba32a2130c8bb00de11d41d7835d06ee0fec1fe81db02b6080413084baa4030c9c44f51df8f06477a8ffc443195547f63ef87c4a3f72f6475a8bfea3f324a424b51a986f646a41bc51f78042037a8fac2a10fb147ce219843500e933263e682cd199236da40dc2d9103547c646888d50fe6105c49a49138fbe244a303c59f02da01d2302c6050c0d47be0ad81409f63199432e817d02963ec28f6ca491356358438d51eb8f1247a611487469c631fdc71851e7953a2794551865f0cba0f9c3df89a4a3cb2d5c00d8019003a2a0a8f1c8fb064e229a8f0c8eb1af205e416d8c9aa3bf1e2441351dd8bde241437951db805e00b438f51d78e8e475c3a251d98a2601228ebc51304620122535c06714d61fea8eac70f1ac12d2e6468ce91c41290e5a5801b003a006452151b186620e0c1b34d0f86163312009c0131a1d111e009844684b7004c12d481980262062851c0132145409600990249f1f004c7c745d78026175a048c01301213b3e0098ece9f1b004c7c6408f8026023a022c0130089024e0098092808f004c02340498026012258fc013163d207e009881e9dbf004c76f4db7802636da7a1c0131e8537be0098dee9b1b004c6c64d3f802634fa667c013199d33b60098cec80eb004c03a4ccb8026332a655c013195533360098ccca25b05b40b083fe9dc31ad44744d0b82be04fa65cc2bf05452ba60098ae8996f058c2604b5382ce06fa578c38906623b844604aed8b522d4a574c829105e2c7c5204ad9839a0872566c6bf08ce23ba46cc41d11b12b2627584e5196d0b9637a8037006201b417248f78bde1e1c29f40319a0a2a6c01842e59fee326c12b82b5198501b610882e50e6900de0f4803183c632e2013c3b708ea3bd200bc1e5066a0d4200ac79f1195004e5668017002a004c7138027002e00540098aed15d22b645648031077e29045788a67006e1e8c012806d11ee232a576c017002a004c3168a8695b346c45768017002a004c68588b115022b644658af1225a299a578c017002a004c3178a8695b346c45768017002a004c48188ff15b200943b48af09a17009c00b801500260f045218633150d1a2e3458d0aa2ab214c8aa51d38ff2107c46951d1908e1f4a8e7c19101f9473635a8e4aa39721fc37751c98f12366222dc41903da0d520c3c12308b6061a8e3c333153147162028afca3871aec47651c181a60d52068c42501a20d528dfc6bd1b69219611b82f910c946f625f84bb112e241a8ddc20906ee11548dcc83711d546de17f88a089c7138c37c871aa36b226c13f51458bce2272578d1b115da005c00a801309ce1fb46528af1154600c48a251b388ce3312897c6b511d923de8d88aed002e005400988f7225d00d62b688490fa500c60138031006a28de3c68a36a363005c00a80131166389a8d7c66f235b17343e9417982ee05e447651ab85da0cb28d4c2f7046d469e72b8e18a34b0c3420e8ef8a347125c8d0c8d3233f35644ee5197877206ec25d518f866e281a8c6c23706fd45c60c289d4a2db19e4468516b905621c2877c2e321dd454e0e781c5069943be16b84969fdb0cf42fe8a06815f02bc65c4e27a2e229ea57ec68311a9009e0138acd959a454c8b54ae188323fb2568c419069a0ac424b4ac5819e252255fc29f08052af64bc81f094df16cc3994a0993ba356470640278026005c00a8027150d219617887d483ab260410e403385f61222013d16d002e00540098ae1158a463c8c683d5147a17dc568833115fa)) (q (ReplayFast.packedGroup 6 0x2f0c91a845d081a1f7486383eea58b01a496284bf097a06e418b8074a58f01a40af8ccb052601d21b2c8b511622f5c45992c706ca2f449498bc123ce2abc6ac88d111aa2cbc6b387dd080a2f4c5e1831f2592227a8f3c069116a4a4c5e08f7721d22efc5e183bb06ee0bc417584bd098605946654365916a22c45eb85f711662f3437b87e316ea4aa45518a9d144234d447688e91c9620dc5e98bcf0f0a1d1c3a282330a022efc1b2862aa30f0b4c45a88b117ae2d445888683258e4b3454e8d3513ca23b4474865d0cbe16c42a3811b02fa326c9698bd1105a20dc8f38bd3179e2f043c2918708054b4e45a88b117ae1a0c56588b3179a2c4494987d317821f741f3812520ca4aa2966c8b511622f5c34188b3179a23445ba8afd0fba1fb45e8840517a64a4c3ea8bc105d2359c44f8bc32593231c25e52c7916a22c45eb88b3179a115417988ed155e35644688b750fba1f545e840ff916a22c45eb88b3179a03fc5e784e717a64b2435592c7116a03fc5e788b117ae22cc5e684e717a623fc96692d325ae22743ee92e1213e066c96d52e189ce2f4c96688ff0dea17243618bc90d0618bc4688bc515464ac42a18a491196138413787170eae2e8a96dc069116a22cc5e686ab258e03fc5e788b117ae139c5e988ff259a4b4c16487dd0dea17dc0c786c5032a2f2434188d125522a7469a89e50de623b432f860707ce0ff45e052d7916a22c45eb88b3179a139c5e9831f05da0ba418c8bc325ae22743ee92db25262f0496fd23525bb249487452db8fba22d45e188b117ae22cc5e89093106e114c47483fb155e2f0496ccd5924694b5e45a88b117ae22cc5e684e717a60c745d1831f17860bac17482ed118e223c1bb87d5177e2f4496ac83717054b4e45292c98f3a4afa07fd2c7116a1cb407f88ff0f0a1d1c3a285010b924b24362909f25a30bac45292cd8bde4afa964c8b511622f5c35585f716a222cc5e68b1117921b243418171033606549648bd10dee1f8c5ba92a915462a745108d350c5623b4319836516272c4c46552c98d06217c3d88959153a234457e87dd080a227c3ea83fd057a41624accd3513ca23b4474865d05ce16c470040ff916a22c45eb92c70d5617dc5a888b3179a2c445e987ed25922f4407f8bc90d0623445518a9d142e34d44f288ed11d2197432f82e71066151c0be8b1b1276326c2ba89591402155c00684e50c32051c880c63301ad03fe45a86ab0d861b1484f80ff153a34d4476845525262f048748f7717862efc11983bb06ed03fe45a86c30d8a427c4588bd711662f345e987ed11a6101496687db0faa19b42b3856f0802209c5e0806f059a0b2491a8bc3259e29648808903116a365411984c10376038c07f52cf845e0772966c8b511622f5c178829f05e60ba43a38bc11186231c91a84bd17854b2645a88b117ae22cc5e687ed0d561bdc7258ab1155e29244d28d5914ba244c46988d123122f14202868305020f8c3c58bc917821d1c36186c51b2a0fea963c6ab116a17dc4588bd711662f3441485cd258e23a45588aaf1ab22974964868317921b1484f82f505f6213c4298bd316862f448c488d30dee10144d292cb87f60f8c5e052c991a22dd43f68bd1108e2f4a963c6ab116a22cc5e68bcf258e22d45e788b3179a1bd441488b117ae139c5e988e911fe2ac45248e570e6614042818bc50f3a17bc465853b0a864b14270844d0e2e3a4c3ee8bd1114e212c3ec82bd04de0ca2963c7550ea21d5c5e28bd3174623fc7b992c2a58b0f4c961c633170d3df637b8f7ca58322cc45a92bb257f18bc5e252bd905221344248bcf17a2140c3aa87e31d894aee034879d0bde41fc37483d307a2014c95cd091256f150c26c8deaa56b13a428192b38eaa3b12958c79d0a754abe5e08339177d3ede45a8fb6a55b16442b952ab8bee4aa686c88d09a9f30045fd8ba717fa353c5ec52a797f607ac5d34b3b96762e92952c06f0d514a8e60087ed17f54a86062813e9d5b2f4c5e78ead17894a7e034801904b54a763468683187914c629885350b414a6e94c86770cde05842cb86a8a53316ec2c685f4a52f113433b866f02c2166c3545295844e0dda949c069053e36da948c16908a54a3e1e984be99ab335466c528d80d2006c00e801915014a2e28f92898a82150c2ca84fca50f065c678528580a209fa941c05104f948a617c9024a2cf459c5c8502580d240926a7c7ed1a9d015e1a28056807708f401d4e078eaa381a760c7df1d81069e1a281a69eff0e349144e938f623dfa42bc7e71d25215642a809910ad44a62fc912880af08f402b52118ece484201bc02d006d2b260168ac89ad31d846b4508f8082423a128c34504a13fde01f8ff6a29f0e7c8a74ffb95de3fea8fec6f723f9459e1cc916695c30e5c57051258ed2449254dc75715353e2e2e68f8aa1831d5c860512b8eb644aa489c6f7122547ae42791ea95db028c5764b7180822dc284dc2af2135416617890589973076465c528180d2006c00c801d148149fe034801b003200745424ddd9bba49f28e7c0c5239d49f60348019003a006c58f527b83320dfa93ccbef11622fb293bcbbb045631926cac0691b29409600d9024a4eb077c270872aa4e711a47d24e6f870639ba4ddc81b1375359626d84f6809b01346b28e64a4e3008409f4cd18eea3342937c413164d) (ReplayFast.packedGroup 6 0x4b5e45a92d3116a03fc5e988b117ae22cc5e687e325ae20a417782f505f6213c5e792db178a4acc2818bc6a5b701a445a80ff17a623fc96587b111622f5c4598bcd0f3a17bc95d86e9114e2f0c33c8def059e2dd41fd8a9d178234d474c52d7916a03fc5e988ff03922f1a959c4e925654b4e7db8bcaa5a308cc3a352c588d216065038aaf11e10d9673b8b7481ff1ec445a885f0b020d942e68859012a2f1c07f86c6a4930bec45a88b117ae19e434191e71792171c8c4c6730326427a1b2c581105222cc45a8bcd0dee22c45eb8365178a13a44898767148a381467991e70a8e33e21b2c8b511622f5c3d8858110be2154968882916a22b2c4598bcd16222f1c2fb92d30a02172c289885905a60bd417d83650cf21a4c34a91e70a8e15cc67c92c50b1a298447588e90dd22a940c286bd120638a464d924917850d9603488b50bee22c45eb92d10b0220a44598bcd0fc61bdc5a88b1116ea4aa45518aa5153a28845308d3519f233fc47588e92312151c0e983e50d6a1af45e08bc919360fec201866f131e057c34b836505194b4e45a87b10b02217c42a8bc70f1622c45eb88b3179a1bdc3a582f910b2171c2e091e70a76150c2708e050ed218cc5d18051170d4b4645988b5179a22c45eb8bcb0d1a2dd454e8d351c7e2f1a2c0c8b3116a2f344588bd70b024b362738bce8b031604965c8b5178e03fc964c62d1795160645a88b117ae22cc5e6882d0b0233e42a391e716ea2a9454e8a791a6a2f1c9648fb703922f2a964c8c3116a22c45eb882d11662f343f188eb25923edc5e1890317954b267788ba308c636645df51e7916a22c45eb86790d0619bc5e44581916a22c45eb882d11662f343f18b511596297c5308a5d14922a945598a7512263a44714868d17962f1c0e488eb1c96240c35e8bc30b02123c43a5187906e2f42676c069027a04d409d856d0ace15bc84f807514b20a7496387d505f63e5c589c2cb07f5255652488b50bee22cc5e684e50e2e25443a785010a0e1d145e747c983a60a3a0e4c8b511622f5c07f85f716a22b2c4598bcd0dee1f8c0e48ab1155e26946ac8a5d11a238a433c86930d061a545e4866f0a8e1f2467c82e103a60f8c1568935131a0a320e4c069116a22c45eb88b3179a1f8c37b80ff0bee2d44588895516ea4aa45528a61039223a44758cf90f8e1af435a86bf0a8e0b7c5e48c9b0cde263c34d869723ce0d961548074839325543d888b5105a20dc0e48bd3179e02543c2874705ee33b41b249558f6222d407f86cb11622f5c33c8683179219bc589882d106e25545e98bcf013202543c291871b2a1d1a589c0690cf203fc45a88b117ae1a0c5e4866f0a8e19cc4598bcd0dee1ec436585f711d633e422a8a5f14c226945528e29080a0f845e0813b026a04f41fd9187213e15a42af8093052a01d24aac8b501fe2f444588bd7105a20dc5e98bcf0f0a1d140e486790d062f2433785c309ba15cc28c85eb0dd1072645a8837179e20b45e987850e8a140441e883f11622f5c4598bcd0fc61bdc2fb8b5115962c445ba92a91546285c5109189193625540e48b13067a0cec030891509ca44068808618a3131afc47681810c552c4e03488b511622f5c4598bcd16ea2a945308aa314921bdc3f185f7255203fc41b8bcf105a2f4c3c287470e8a20fc5658b1112ee263c5898bc103920d7c19e833b122a0a3427287c90e3a151c2a981ef0c5e2f2411e8bc50cee08d428a813b0035072603488b511662f3407f882d17a620dc5e7878511622f5c37b87e30bee4aa45ba8aa3162629245df8d99174646241a181c90e321c743b784e1178a17bc84888cb0de204340295189916a02b48eb92be96270ce43198b1286cb01a407f88b511622f5c4598bcd0fc61bdc2fb8b5116220b4c1b286bd0d6a1afc5e48c9b0cde263c33c869b0d2e2dd49548075154a2a741548a611a6a46245e9831923ce20dc5e787850e8e227c1788233059e0fec95751e7a3ce1f1a8c4c82d2312479e47581d307ca0a328c3c8b511622f5c4598bcd17a21f8c5e583650d7a2d4458882d30d7e25045058c9b1596151c6768bd3105a33e452f8a6114ba29245528a751226234471486930d2a176c66182b310e933b645a88b117ae22cc5e68bd10fc633b43a7879d0f0a2f145e784e90a063b1641b8ec499db01a42a388b511622f5c4598bcd17a21f8c37b82d301fe0d9435e8b1116a21afc64d86b5179217dc56591870e8e2f3c41b91b919f2297c5308a49134a2a944688e290cf21a4c34a840507c219cc6618bc11536107c1fd813517462f0c6769200a30f22d49684365813222d407f85f7230e2f241b286790cde151c20a8bd123ce4b144748e4b106e2f4c5e787850e8a1d1c26e82eb1e5615ca962c8b511622f5c4598bcd0fc61bdc5588aaf134a356452e8e290f92101414092caa3cf22d44588bd711662f3422a8d9511da2abc52e8cf9105a20dc5e98bcf0f0a1d1a20ac41511da11548f344158f6222d42fb80ff230e2f241b286790ce6046c33788b117ae1a5434982d316a22b2c4598bcd155e35644e392c508aa0bcc3ea87dd11a64b1c5e09235082a2f0c49e847b132a2efc19c8a0707e61bec14752c780d215bc2b38135027a01d46648090a58b2abc4e38d59116a17dc07f918717920d9433c86730cde159c963811b11622f5c9498bc1258a))) (q (q (ReplayFast.packedGroup 6 0x22443755301a25e2f1a97fc77d11794bf63be8746a5f704d420052f985321f5297bc2ed11414bce07f895517a94bc63d09282a5df0e545df52d98336064c33952d7920a4802969c97d12e94b3620f830b092d4b2e0dd86f0a587263449a50df952e24a45458cb3151a271c6ac840d0672359c91a90f71f4a0fb41f5858902961f8449a90ef039a437a8bcc6630cba05fc8bc51898f42229a884c325098933b603488df0b4e3b7a4aac631178d10563238bc4835b01a444f889d064a17b476f8d3f11c903fe45a895517a6105407f88ff221103fe45a895517a646243c280ff17a2211c3a3901519da229417581ad213e145495f8bc6835b01a445a895517a603fc5e89189108e1e14676889d1e86105496581ad179204bc339869b221344245e541ad8d5a2f2c0d686f099db01a420a88b512aa2f4c8c4878501fe2f444238747202a4b2c2de8ced100a3d0c9618cfb05e2416484f812d0cee2f2435a8bc6a58701a445a80ff17a225545e988031e8646243c290150b7a4b2c26e8571258619cc0978133213e37d452c52c380d222d44aa8bd301fe2f447a1869b25a533b603488b512aa2f4c8c4878501fe2f4480a85bd108e1d1c96587d30faa227c26e858d05e2076c15e90590ae2427c047807519da19cc009816b07fa49260cb80c6882b22d45e388b512aa2f4c8c4878501fe2f4480a8847259618cc316862f170e2f2c5e288ff082a14542f7909f03621bc28c4c8b5178e18b403488b512aa2f4c96580ff17a222c45eb88b3179a2f2c47f9189178a1e742f788cb0dd21bc40b38f43113a229c96b8849213e06c45a7cb4f23cf01a41378052a31322d43178bc6a16b0f547aa4f018b7642d2656caaf194d255645a8bc7116a22c45eb92cb195a19e43468bcb12aa2f0c4818ad72585255645a88b117ae22cc5e687ed195a139c5e792cb0cf21a0c5e480ff17a2479c3398ced23123c0435f86bd1782046c2a38b5115962c4491a845d081a2a8c54e8d35138a42fc1f6894511560cfc1a089551231462645a92cb23ce22c45eb8683179203fc5e886790ce633b45e0856d0d1a2f2c4598bcd10524b5c924909f25de06245df86ed194e240c55792d9178532b645a862f178a22d43198b871e02188431688b117ae22cc5e687ed11a22a7469a85f7259603fc5e884e70d6a1af435f8bcf179232b441492d710a223ac84f845522be2f04234845d177e3dbc5e14cad80d222d44588bd711662f342738bcf0f161fb44688aa3136e03fc5e88747041232b417882f7046636dc8c48bbe995b01a445a88b117ae22cc5e684e7179e1e2c3a285130a2a1d1c10487ed11a22a8c4db80ff17a2427c656819701ea03e40248bbf0bae46265e08fb788d20ce41b74cad916a2f2c4588bd711662f342738bcf0f161d1428a909f0362144c3a3852110be4b2c07f8bd11ee232b402481db0fb61f542b3882700de038408881130a6a23143784cad916622d45e68ba30ed22f2c0d888b117ae1fb44688a9d1a6a2a9453c8aa3142e4b2c5a88b11003e04e40638235033a03247b784550c322f0c47584eb195a2d82780c069116a22c45eb88b3179a1fb496580ff17a23c04966918925e223445518a2125e64a4c2eb8bc70bee18bc5e2878b0e8a140428a8fb70a2618ac84f8bcb011e18cc0728137170e06c40ce52f581ea023a979c069116a22c45eb8f01231222cc5e687ed25e2234454e8d3517823ddc5df92cd10be03fc5e892df17860eec7798377050608cc4818b37098612f40dc8ccb05821142978c8b511622f5c78092cb11662f343f680ff17a219e4346868323ce2f2c5e4856d0ce633b45e08bc725be2f0c48186ed082a06cc84f52eb8a321d12974c8c30dd146269668f0110be4b2c45a80ff17a222c45eb918925d219e4346868323ce2f2c5e4856d0ace19cc0c98d950e8e1e2c2f986e8a5d322d44588bd708aa22cc5e687ed1a3d462645a88b117ae11549668f0111662f343f688c30e8e1d1417b8d1f259622d44588bd70cf21a0c8f38bc90b864622966c8b511622f5c45992cd17993c0645a88b117ae3c045e188b3179a03fc5e892d710521fb496584e7179e214484f92eb177e4ba445a88b117ae22cc5e684e7179e1fb497788d1154a29e47788ba3077e3bd2977d2cb116a03fc5e888b117ae19e434191e7179219cc2b781910272121404752eb916a22c45eb92cb25c2374c33c8683155e2f246ac8673246a04ec5e04f01916a22cc5e688b117ae03fc5e892d710521fb496584e7179e214484f92eb1e02231473c86790d1a2f2c976c1b30dd93c0645a88b117ae39e434688e917962abc48181b31ab23c0425f52eb916a20a496588b117ae4ba69248e78a5cf0eec96052e191a224946e952d790a6212c5e792c989ce2f4a960c19903360de295ec2bd065142f603486dd03723d0c4514cf5844e37ca587c0bb024d072614087c681ff22d45e392c9116a2f1c07f8bd3217a1e7496588b117ae22cc5e688ff0bde4aec0e488cb0dd21bc45e188290cf2059c9708b7517922a7467a8d35031223ac0de8463161d42f645a8bc5217a2f2c45a80ff17a623fc4598bcd09d24b5c96588b117ae1f8c5e381c925824af44148bc3213e4b845e48cf502764b965e092e39d32249491a4cf58cee19cc2a3867919f233d45ba52e18d061ad41b250bd916a42f296dc22504f5) (ReplayFast.packedGroup 6 0x319c5de8bef17ae123e198848ea83730ec3578c54a833505c27393ffa7fe30c2a0bcc4d0d5e30caa0acc370d5e314211cd3fd116608e2a09cc3b18da31546338f1d22555046631935b18d150266318503184d08e69fe80230e9e13f422684fb00e61654297878b0f4608e4a04540f98e230ec6368c5f18aa1f7c38b8db11c7d502e7658c590dfa315a11cc6c323ea19d41fc8239116a081a11cc0990d560774104823908ea22c407f940b281b31b49ad8c66a8174f9c9fb8aaf226d4ff639193fca81347d442a85cea80f30e43578c52a80b34d489b54039b621c5a740c82d1d014ff622693fca803139c62653ff8d5e312a9fec66f27f71b0c63c53f98d1a312a9fbcc3727eb18b462853f398e231cc6368df118bd4fc63468c2e9c4330e46188c371c4230d29f5d3eb27df18b49f6c63317294fae61793e98c8a2e429f3cb431ab24f9665188d10d1a30329f1cbd5177e2f4c5e88bcd18fa2d2a9f0c72309f94f7e21c8074a7bb165427b53db87020e241bd91e4a7b304d40b4840099c7338c1b350fba1f628fa9ebc0750ace3e329eac2f709114f4e0c880c502014f463b287df0dee346a9e7cc670d0631029e6c07100e61142965c905259534c63a992451a62230241dc21110761cd248bc905122d4f2e2ca859b0de54f2618d93c788f6130a9e2cccf08821a7c34c8a8908ea04ec25e84c1077206fa9e1c84910964a7a9e0c1f525b54efe1a089a2a73f08949cf53bd8e8a1d343c18234a77707ec1ae53b98f061d1a68cc11f1a314ede07b83dca76b1f848d253b3a2821f7c75b53b1882649a49d7d0c907d94eb609d9280a7570ee41be53a988263cb29d3c0f906f94e963258647171d4e8e20e8498a74348a43a5539f8f061d2a9cec47507f94e6611583b70f124e629cdcd3f11c94e667a38ef2a72f0bb445153958a8e19729c9ceb70e314e462e6819b05f6006a9c7c47d1b2a0ebc23d929f06f54e364298851253d4e2e452889d05920ca29c4c97912714e1e40f88a0a70b15bc98841c983920fea8fcd1f915514e0e1d88ef4a703007400c801b150d4dfe1d88d568abb15742e7859509bd4df613e827b058a0cb29bdc3b125294de66108c2b1c5230929bbc747046637729bac5bd0a314dce1948ee4a6e3356c6b3536fa69e178c2e7844d0a794c263629308a6db212c15ac31d11410aae0e282dd05560ad29b5c1bb02254da6175832aa6cf0f4425e84bf0642059c03a5181907e46029b2c3b91b354d8e3188c30a5a71a0c33151e1912e222c168443b887a10ec03a50cf8ce619bc09a856700e91cc620e90ef092e0d34568823f056b087496981f0815f118c39886ff015d054620e89df15462ac48c984991946383415a91e102a2433a6c9c4971b260d329b0c3c1077e014a9afc4371e814d769ae8b8d071e2e229aec3a7072a2f6a693c6f31a4e1ba2057c41d07060cc44758ab1155e2adc4d589b71ab224a41b383691c1a328c568834f22a605542c480ae9a7b34f458542a785820a9a9adc837124638629accc37105e30ca7eacaf50dea358a6b6c7471faa1d2a1f1cab1155e29744d283e30f8d02365468a8b1ab234d485f808d1ada20cc4334d6d88da43dc6b6894123e102365458d35217e2a346ac90f711da35e435d8941193602348f850df88ae437a9abc29d0035457637e915ca087117482153558462088c3d65353912a1bb29a8c42f085a01d29a7c7811bb94d3621c843700e94d2e2a68cc4a6931bdc71487e31d1d4d1e5d6876d18614d1623a8376a6872eb49a0c3a5181138064758d791c01487615d921ca67f0e2c19d820b1c714cf614a83faa67721244258018a6731f4c3ec82f5109242aa8ffd1ff17661d8462b51ff8ea61db45da406980d247fa664c0691991181e0348606802701a4009444780d2111a12dc06904b520660348818a14701a48514f8f80d23e3a2ebc0690bad3e360348f8c803701a400d401980d2006200ec0690039207e034881e9dc701a47714edf80d23b7a6dbc0691b6d3d0e0348f429bdf01a46f74d8d80d2363269fc0691a7d333e0348cce80a701a4029405580d20152678c06919e101d60348074999701a46654cab80d232aa666c06919994cde15d9160a66b4ccc62f88b118b94cce45b88b318e54cc607f8bd511763172997c06907f60ff414c813500e94cb61a683510e36054c2c38938a6571d4c0f68d0505760d32994c787109a14543a4532780d2409400c801d003601243a453258dea1d4c38b5323873632428aed15d1921486637b9218a6430b2c10250a980d20074854531f88c6305298ecbe30426313286fc38f21bd4c6e37686f10b2e17ca86fd0df118147ce03491f2a633467c91a53178d1a2dd2943c78b0a75472e0348cab0fa921f643e91caa15701a400e90aa9e8f01a41bd874b250e1d1a4e6c161254116d60cd8f46891f0e1410987570dea07ac38d8a45149e3424659898b1a82491439b836706d601b412b834d06a216d40c082b3091e054c4a089cca62b0be411a531388c623ba723c7651c8d4c463ec87d305ea0a8a51ac0690036006400e8a349e3b295c5598f1c802b0f444808014a61f170c26e8570a61b1a6c339530b804615ac152530980d2159c03a869b025e19ca4a4c78d0e8d03366618915019a04744a4530783ee3e5a982c0950132146401080fca543064495053038dda)) (q (ReplayFast.packedGroup 6 0x460e3c69182a8cf1aac270874f28ce13ea9f3c01900492da6a31943d0d561134a2d845509c21d3c23a94a3003a1b0c07f949b27ce2da2a52c641185d528e22684fb0f161e8c8d4c675027a231c02291a8a87708e42418e2128c60f7c226945b291a1154270874f0f3a1e7c3c284fb09fe0074039866f0b9a1aac46188a328760ca2a31c44d28b611542709463294613843a7943d0d564fec00e80192152479427d84a30f420e4c8555463889a516c22a84e108ea518ca51c66f0d564feca50c01d003242a4a4eca6d147e37c4012546389c21d3ca1e86ab27f6007400c927f215213ec3d084a3074a42aaa1ec44d0cdd500e10987069c43120c1ef844d28b614bc11c845509c21d3c04c82fb05ee11dc17982ed08fe19d4337813d07ea04d435580911c422394458874d281651548904c87990e2fb41c18c16990f31f46434e21a91a14bc270874f280613bc03a82d103be50f4710878b0f46520a710c6ab1c4150f63ce878728c5500e355874f168e38843a688b52805388689088ed15622924710863121c12d1e355874f1146230c48586df09462d1c3c49429285f18c468ac64718352d1e1c08d73241a2d1c68a8c16894736cc4768ab11afe2304a174483889a516ca4684e109065284243943d291e2c8c251866f0d561734a5188b911624f4622a874f27a21e3ca4e53d188aa448414188a911562ffc5fd8c0327a23002a51c8fb2902128447254a1889a516c270874f287a523c591866f0d864fec3ce878b0f46526c45a94589647007400c8b2309f9526e62f8c6d0dee503a251c8fd11ca128c379548191f6228a241c4831162025422684830cde1aac17682f705f60264a46845509c21d3ca40949b293b502c890c8ed15622924710863118ba31ac8908c6ea903228ca2ac8f90d8d49c647288b91dba057c93884fc890702542268675291e19bc355845509c21d3ca4e848308f65154a33c78b0f465202a2ac095291e14e417682f70132523422a84e10e9e1b1ca2a94a10f4e519c0ef8274a9430bdc17d949b8a5e1d32a2ac4a92935513606194548907113433a866f012a523c35582ed05ee0bec22a84e10e9e120c3c587a3281623b45588aaf14923564a4b944d01fd517e45a80ff28b2069c60244838906113433a948f0a725234297845509c21d343d3945f1179527e4e588aea93b0254a47853905da0bdc17d8099291a138445187870f3a5274a3286c6a93b1d3c22a94290d56120c48588ed0dbe2ac46bf88c107020dec06280fd28aa0462a4dc4a70de55266a0588ed15622abc5248d59292e2d0ca20549798be31b48908c70a92b2d0c469549398ca139c637545f8e9e0ec413a81df28ce517aa48c6471849523e27d84ff00422c8aa46c5370b2a13faa44c643189551e62ca88a2889f01c4039844e8a5f14bc26c84faa807502c3a794790f3e522462f8c6d18e223b43ef9402a917292438b5489968623b45588aaf1492356438b88d328f7303c20e8bcca8f35074476947315622924a1c543f956235fca184d159a2a51ea663c30d181d13de5a1947918bd08e611c8023287e331c3939487003604ec0cd86711d8e159c15084f70faa1e043c9885aa90f0bdca42c29b03b9331ea1f823900461154270874f09fa113427d807100e647d429c852f0cde066c9c8801b1b2a0a6c23f8f95198e1e8c3ce94831172490aa41c6ab2903502ca3988ed1562292438b8b4328f331b43ef8c70998f066c00d847f08ee0a6c6ca86ab23ea007c22a874f198e22e407081dd03be081c1368101022a51e4a3d947f987251f63198b9ea8f74d744605479a8162a345458a471a6a1c6c9fe88eea8ef0fd433a5475949218c47104cc788aa47d46639462a8e72ecc62b8c5917ca46e472c8eb4a8e3318c6308ec11821517e3a7945d0f4231e448486e8a8bb50a4a05945f0e36336c549945d28df2eb47298c08a87f1c8ca1f546d85f60bcc3ea546ba86251a65dd8c0300762f52a1fc02309fa1134038943ea80b50145225467a8165184a2f5465920a228aa30c6ab28c1518ea0586ab0e9e517ca30cdb30e35517e618945d8c6250a2a1fd43f28b7066c0c98670a87f007ca1f542d834e30145d38bfb285a2ffaa29d45328b30a0ca2bcbfb17fa139c600545582ba04fa78ec74f0f221e641418bf317ea2ff45ff8bf91802140c78e8d3aa8a70a0c6025451990230a461c863518a5513e1418c029b8b0ccc6e2544d968649a45d3901b17f5512e5e78bc717a244ac5e242398e4608e20b1c115022e058c07054498dfa1cd2a23c5f7186d51166398c7118da2ef45f78c6710561bf46b4531da63a2ec2a21c5f717e9510638b93f911a108e611c8097089a007c01184fd00e250fe09f8674a87b113433a543b88ea22d4a0e943b156223b2a1dca491cae50e4a1b4d399562292472b9437287230ac61d8c6d1a72319aa1cd40b286550de62c8c3118ae3084a1ac5031a7550ce38d8e9317a207ac5db54319f522302a17cc6b18ba3df4639542d8fc6453aa15cc6d2372319aa14cc6b18ba319463991b91b623a4aa13d3fd11d542968528c6aa7fb316441b8c56847308e401193fd284b1e743c884faa8470ca448588a2a843084c9ad54139856504c638541fa8162d0c76291371562292472b871718b230c462b912b18413b165a18c6318d2316c61b94091d89507662f8b451702) (ReplayFast.packedGroup 6 0x546e6018c1708ba50a2a8bcbff08ba304aa85cc0317da11a4a1454d783d62f5aa41c31f114550ae00c813e996b30146398bbd17de30641c98457196934963218c4e8957538c46a8b751da9070639181c0847308e4417882d18c108e6631883718d10706692950b0956535c26c84db0046070411c859b0cf213843a784ff291a1e743d1878b10aa50ac03788b10d52545c22a847f2905545e00e95118d86173aa41c4f72816509ca6c8a53299550ae22a8ccf00ea04d40b686771a3e520a9b7c7910f3a13e20e0c7230381464617982ed05a13e2e614862f18713a863f08c149a3f11fc8c841c19a4a542c0e084ab89b61f64a368c9507f219dc0cd8f8a838308e47618d252a16535c11c859b09fe14e4a4681c109b2136c33c845509c21d3c27b8d1f252e1a6c03a942b0e9e4f4433b83f507f2008422a878f26de0404a888477094e00742e78829117a12ac1ad81151f363a82255c35d05a2037c2558116aa234f4422a848905da0b440ef9510a7a3317463586f727a1544627b951120721c7c66d8a932a2b18c4a37536f89ee115423f8475003a0cbc9b782d11052077ca888c5d18d62eec6378b65182d54464758ab114921c7c9b1548189ee5384a2ec71719b6291c5528a7510e231c45ba8c6896db2f941c48bcc8383542c26d8d250472517466781c106e70a643ec41c1a8ba349411c8ccf086e1a7c34c859b09fe1e843c38539291a542c26c84db00461384a6b81c108ee520400e88b90b9a080c33b83f92a29070621b874f2a22122401180210902070445c80e106e60f745b6551188aa0bcc176847f05a2077ca888c5d18d62eec6328bed25aa305aa88d40b28e61c6c5228cdb1a6a2a4ca558e530c862ec2a2ec2390b3613fc3c38d252a16136c26c948d0f421154270874f2a224a5c33b869b02760fe41fa8075197a54540ef945d2596545aa8ccdd11d69545ea699428aa2b47841689397110e544e2e7801caa23542ca4682390b3613fc270819b1a3e51b464a88490039347e0cd93fb1a3e0072a15d40b29b2509c557942aaa1f1e543d084f8a9af066ca6b5035a06a30c2a86cc3b17ae2fbc7ad8ba0aa1708e4a84c7231bd5541ea3682992a0b1f543ec856d10b5540ea7e8c72aa030fe433b54ff832e4a7aa01cc6b17763194637940317d953f66358bbb18ca31bc60b8bd529f71f8441591a49a4b1c8c69254f9a8d253de31894b8a9eb199c3e985cd10b553ce5fc8e3d17e9539ea7294e71d1553c66018e8b17a953be34d8074a9db2f4c7488bd0a57f53aca5c8251257d53ae5f9862f17e9537604b94dca897512c5e944a998da30ac61d8c67225631c2253c4a709521bc2a6fc1dd0121534e325863117214ed65dd8c6f17aa4ed460b4f8b8b9a0072692cd250472537c33394d3033637ac0118f8b00393d9e14b8f67003553a60cb8193018e023aa73d0c907d55396209840d178532d66028bef18ce31cc65a8bbca9c72fec6b38c0ea14326dc6bf88c118062eec63290a117d94e5e17d9396a9bb026424554d989ee5362a6bc09703263b1c33b53d198ba31cc7028c6e9a4b08e42cd84e1089a52346f584ff0042535c69286771162066c3558699199e537400e84870b9a520445c93d0a9030c94a4054dd8d325372a70d36318b953760cd947181321b1a692c2390b3613fc6f5948d0cf21154270874f29be066c692801d27f61b0c3ce878b293613dca134d258d5619e422a874f1a3e1e743c5940b29ba31c4a4b8d2518cd51865da947118ad347e35584550e9e347c62f8c6d27e61bdc3c387a118ce2ef49ad84a30482518268fc2ed05f602640cd86ab0cf2115436386d7114613dc68f54df847211346f5802129ae19daa6ec4f708aa509ea0588d115462a745248d350e2e509aa6cca471ab22344a4b54d782c2064c09f42398e4608e2a2dcbeb177230548ce8bd289070e3c4604239a9ae120c11c844d28b6484c33794d90fa6173400e84fb0126389ca6dc79d0f16216aa6cc2fb192a0242a68c01929a1535e391823929ae120aa49cc5d292631caa6bc44d28b6534ca6a8f8b0cdd53562268b230ce9534e17d87d289071c8c24154d1812629ec31d9380a807500ca67ce59237152a666f94a90cdd533600c85c524251cc68a98730a753300c6358c7318de4ea45ea54cb98da2fbc6338eb517794ec619993b09db331ac76c8c72a3f72ff48fd8ba6a99331e436194c78c624e02a62c85924f935962c78d64a9872ff44178c00a98331446268c4f17c6500c5d854bf9f562302a5ecc0317aa0ccc1f654bb980a09445eb54b997ea09445e34ed99852314c6328ed918dd52de6358c29187231948dc8503296b396469d54b39812301c608912b182952c6199840707d952be6018c6b187231945ea83330bee52b637e8fb923710dce0888373023152ae60991b9182152a676384db01254a9e9538bc099a3308462c8bb31896334462d54a79562528e5248e570e2e50da8c3d187179d528641b8c10a933136428c5477818a03f2a33cc6d1c4320dc6334b6997fe2fec6018b4b1801120e226848316d250ec4618483089a2da4a1d8e2104721384a33947711fa31e2a3bc66f28761aaca2d890f0d865282a33c483089a2da4a1d946391f231e2a1dd47711c92da67108483089a516c297823908aa13843a79463287650f43558b6928ce007436185cd2932))))) (q (q (q (q (ReplayFast.packedGroup 6 0x514cadb844f0e4613ec3c587a30f3a13f4038844d291a37ac0e08aad12061bcc0dd95b91a9f4abc72e94fb1a9d56e61dd95b8955b56dc227872309f61e2c3d1879d09fa01c4226948d1bd6070473e874f155a56ccadcc379254219d2adbc8b5089d47ee5518a9d1492395c69a942d194e47ea72ed2af180a319c6388bbd17ae2fbca948213105e329c1c28e5ca9f709445e98bcf17462e1c5df8213105e0e442348e5d194d2ab6a9294fb04a253945e98bcf17462f0c5568bbea9f72e9c5fe8c0117822fc4a7d8bfe9cfb55bc8d78e7cab6b104c2a555b391920f046934d4f9a9e2f02a52cc57176a304457a8bce926f07ac49b8af49fbf3f7ca528c1aa7e34fc461d55b198e21a346284fe99fd2319a227c723089d4b7696e8d66ab5f359c4928e98ab5b20bc74c55a9873e3a9a9b8d3712b5156ae3188bf4ab5323041d28f929da3084c76855a791aa53945e08e0d17e15696a7295231781568e07c929e9e632a8c7d58f30ab4343a481d88e8aa4b532c72c9524ab3f03ac758559d9cb2329aacdc8990985566602b8bd4ab2b23b4aca9516ab2f409494f837cab2b20dcac3553d8fc221c27c2cf852a7a2ffaac9cea72b230e6c88b558f980209445e9558d97fe09445e8558b818a0112ac4cc050d1a2fe2ac3cbfd08ba3042ac0c1992b0156165f186af17bd560e2318bf0ab030644338553d9c963002a68d4d114cd53cea9e8e9929e55506aa088eaaaff46f413884c0a35f15b48d7557d862e0b428d6c56d235940ee81d8c14aaf749fc8748a34aaf30b1c228557790523a9aaa2d5750d8a551433955758ada55ce361866ea9bf1f5491494df10b555c61f5817d0251559e02a83d904e955661f883ed05be0a3aaa4cbf527e23a2aa91c41d17e151ae6908aca9e97057c7a5543d989e1c1c6264cb782d232da099c06f026602441515121836a04427cad38903dd331e6638bb29efb0ce45f64b23a4fa3e5458f444f9bd6113c04b90db1d8e159c9f044d389a62302227cb23089d03060608044964737ac22695490cdd113e7be8deb089e0704270874f287a1aac63c86c31d8e19d45918b698f4e502c12d91212a4611a46018bfb17fe37c46004b238d5613843a784fd09f62c8c038878f254222e4a95946b28d22a2c7d48d351f0a2da2a91cbe517d22fb46f88bea9fd31a346264f7daace37ac7be86c509f219cc29b8fe89efb113c7be95672a461b0caac90fb089a55be3e982f50fb15566aac8f7caadb0bc43a6556b87120e845c4556997f6329c5f255679efa552494b50fb80324a34940801b21f555961499565012155266f584fd089a01c40399548aacb08840ee556383e60772aa2c09510b65512ab0c09510b5557e6008e8b17a555763f69268aab33d7c6f584fd089a01cc3ec90db26ae4c427bec44f038237acaac95230d5631e436286c31d8e3df433a425ba8ee096a7bec4e127e61d3c27d88bd16461e3c9bd940b047244847be88e8aab7325c9345477844e0ddc1bf83bd28ed556622787af0a721e9c0e0874f09c213f422680710cde19d4a9c90db25421aac63c86c3285654aca9b9535070204547cd555797ca139c5f5555589ce30527becdb11ef94f8e64393e2aaa749a45e555518bee346aa85c6ab27e6542c321940198965004628554f8f4213eaaa3cbf12a83118c5ec50a1a1422ac2227cdeb2a8e113aa9dc1b323b95356141953a889f113caa0884b10925352aa0d541089d54ee6018bfb174e4a9c5e08bfd073e54eaaa6c41307e1552e9ab87d4aa9319d47c0801f2621551e22690daaa33436c2b380952a8a19cc0cc86c5018e5464a115545825e04e4a8c8074aa872e0c8f25541889a1f4a9dbc37f06ee4edc022553f9f563a9aa9ecc091c7a3032a9dc8c119d333a485755398cde18dc33a5533a0c247443d55519a05a023a957cecd255d534e61a8c4f2a2e365a938c37906ee0114116929e9b870f1408b444f889e37aca1e84fb0a6e113433a819518f223e43799271037632d6a69947e8c6f0654a26444f838213843a795230d5618dc36284fb0a7214dc3c387a1089e32d462e8c6b177631cc5f68c652a323a4a65ad5352a620e0490681bb1dd632d45588a492a664d8a227c4e10d56113c62e8c6b18e6319474988371b85113e2708deb0d8a1b0c76384fd0cea01cc03886ab1f024a84a26942b003e08042278905063e228c414922911d254e41be444f889e3886710838106ba3eaaa9ccab107023cc2710c4a31182545ca908a8d1516291c69a8e931c4223a2a9bcc0318ba31ac6398bed0fc63ddc6d88f78aa6b128c4609529151a291c7be552b84660dfa12dc01904b640941bf4637aa4607043a784fb0a7214dc3c387a10c6e138435595311bd613f422680710cea542ca958f81254223040618381022918dea058deb09fa113433a807100e63e049508195003e1b1c04c85cd046e508c1be83af0c6d54cea168e9307262edaa98d50b2a5654be7cd88c0aa5b19145cf4c7d98fa321c5df552b951a2a2c5238d352a4a3df4476464d8506300c5f9864d17f154a6602846917dd3df6a1684691ef9549e29b86e8aa4b30146338c6d17de20dc6534f7d9efa2feaa16d42d17c93df67be8bfea85b2fa47cc8f788c6f18dc141942d1805548e6f5943caa432fec22e8c0e89f3418427c859b0cdd547e6cb91b9189d5476602845d1831) (ReplayFast.packedGroup 6 0x1d3c6748723202f502c11c88e915622abc5248d59292a525a734cc350c662e6a27dcbcf26b62f421acc4f90442113c1ac81c1116213eca54933d283113ee80b90db0d5613843a7942509f63c5c1fd829b003617242e686c30e9a1c8c27b8ec528161e8ca0795db11a24fe4ad89405286513ee80b92130d5629b427d92130e9e1dfc3cc8e689e833c2c5db4e69948228f48d49421150513e627c844f155a54ca674d425044113e6110844f038222c427c8f41219d13e627c81c1089e3c2411087232a9e484c27dd5d92b7113e60e0844f1e1208843c8844f0f3a41849098a3f0f3e28f43c28a4109c20d6452c81eb215e291469a84f90d564dbc03980712be1088611084fb089e0d640e0874f1cd233a4af78221235e13ec67481c1089e57ac7344ce98382113c1108e692a321aac1ac874f267233a4a87858f242619d453d8a5907ee52748a84ce9a672070422782211cd2546439184fb06b21d3c3d5853719d154668fa866d2a4d33a627095330b1e4d34a99866d08060a6414f87d100ea10bc0b48ce92a32533299cce690d560884227835903821d3c78493392a1e01c4039858f242629ec52c949d11822a2c69a95f19b8e4f5a99cce690442113c1ac81c10e9e1aac99c858f265d57bea99858f28c754cc33695270d56100c14c829f00ea05a4af79463299957be53d8a5914820094a4e882f1d4d57aea0f954f8cda0ff299cd21321b61f4c99c8a7b14b220a4ad455338cea0fdc3ec54638332031a734c22109f6113c0e0866f0ce6433c2c7856d053239a4a8783fb053204ec66f82cb29bd39a639183590442113c86782990ce604ec337856d09f60704270874f07f6337c21682cb19d2175c7cb801a99d329ec52c8a3f148228f4a5f81eb19d1088611087232a9e57ac2279533044213ec39183590e9e39a4a3188e49cd31aac2708405086256ec5ea8c6b177631747348c64ab7752fc5468a47281654fcadd91870e3607ac5da8837176d57ae3918359117954ce11084fb089e54cc3918359038213843a784f90cde50643d08547052a0fec21b82cb085a57bca5f95f12bd60824aee55f1a97e2a34523940b2b7650cca6b871aabdf2f546358c73182e3174632883719ed57aea058a8d1526291c52b95eb1c321cdc30f8c34abd7319ca1c8c56844313ec391844f2a660d640e095eb202e436c11083fb1e2e02a49fd94848443113c0e0835909f61c8ca9995eb202e19d43d290db07ee14e442a87a718f2007c361801b04b608849e982fd04e2058c65a55ed847223a2af5d419052a0fec21b842d29261e9c3a795630412088caf355e998d631cc71d8c5ca8a31b0ca2854198cde19cc2c7813500e94d563a782952bba0fec1049355080a10b4af3941917d9579e63e88c115262a2c52b8d35047223acae694492bcb2fa42318c12a83331ac637941918e554ce27d844f06b207043a794a90d56405c9098a7b14b229045368ff5293b0114023838107120df454144fb889e0704a4e8f5f22aa1c8c57484fb0542006c9f0c13b08052ba63c387892a6513ee391844f06b21d3c9f086ab15d21e3c27d53e18cde163c9f04ae995d211349094ae994f629640128a3d15d256a2a4ec723293a1e1c27d55e39c9620b478a55e18b9217343a6549d8e46113c1ac84e109fa13ec22680730f1e484c86d866f040e1aaca4e93fb2bbf5214117801aa93b527453d55dd852a0772aedc2391ced3a3e3f08e8f1e5957663bf878b09f539a60f5911b106e47b473455d784c60bf2a6bd4d7177957560488093011e5312ae9c82d18e1574698f8beaab9f241437455cd9822118c5f355c794ba1f1aae1c41d1e5955ce14a8074a44b53f47d588c1151a2a4c54b8d5914ae24a49128f2d2892318a912cc69182648945db55278542100aa39cbe5181e118ca395151aaee1f5a760cc0f0fc6304a1acd50906b1389e00d822129090d6645a8c790e4613ec71384fd00e6113c45c81c1155a484cae2915106b210ac1fd8ec101220a92760c42b07f6571478b81d92ae652121acc78f0f0e138448495270d860d6451e8a6d147e00947608a8486b3006c117829b290a0d641fd5151889e2ab4ae292131ebe47d48aa9151270138ee71d8e92ab7731745d98c0f27fa56eaa70c01b045a5212713cc790e4613f4039844f117213ec0e08aad242613843a795c30f42571c713940b03be08040ec83fb080a10aca70871b148a336c69a8a93154a19bc35588e92b9a20dc7148c66ab9b31ac6098e53176d389e270844f03822ab445c92130e4613f4ae184fb0f425234ae380711c4e4774482842b0376549c1fd80df0d860d7425c946505ea2172713d5c524261d3ca70866f0d86389c00d9485045a5724ae5c63125ab30cc5d68c09186a4b545ef55c9982e50a42318becab8f47d471355c3889e2ab4ae28723117214bca4692130f4e56e48fa81f510aa5444ae155c582761b1433855c3a90a088487d55c18c6230ca742ce851e5956fe4168beaa90b521400d55bd984618ec61954b797da305c23194b6ab770e947535581a3ea024ca0fc7d32ade216aa0ccf2d1546395c6bf870718ca120c6084aad8e461132227c44f11622ab2a09d58101f93c6604c8f189d8b504c7629419283d56e60488093011e43eaadbc4e717f556ce1288bcca9f756cc72ec23306ed2ab6391844f09f61e743d1878b2b6e)) (q (ReplayFast.packedGroup 6 0x30ac62f889518a951063468c4e9d7731649fc8ebaa867309c3208c50a85b1aac270874f003a1734a1687a30f323b163c68ec4a85b008ca1083bb06ee08dca12c78b1fbd508626c8023230613843a795ed15622abc5248e571ab2532ca1084f728165102a10c4f11fbd501661b863317394fee21583c727e5225e11084db21b61b0c00e83590382128c33a8135155a1aac270874f112e4fec3d187990f1a13dca0594a72bd94fee26d90db0d86007433a81350d5613843a78723291a22d478395ed29f62d1a783c4f715622abc5248d59202e317c7838c5aa02f4fec7bc8bd09e0f31645e695c3181d225e35584e10e9e240c9bd88970f1a0f4418d8f07202d225e9bd948d09ee240c355802309c21d3c46388b501fe1bcc10181bb112e1e2c68593f3080a4fec5228cdb1a6a2a94a4a8c6d1c9631c29fdcf7920362eda9f9c3fb05d212f29f1cd7b1869225e9bd84e10e9e1ea480b84ef080a225a9bdc72709e64d4e9a88897912e01d2890c31f09812ab655684a30f3a3f7a556c4a3116208842518aad09b61b143ce87911d3f523c33a4d7b8c5e34e63198b8e9a1730843248b96955b088436286c3003a128c47f84db0cea04d455681c12ade1e143c8879f0f3a1aac270874f1a161b7427f80731a7222d422983fa9a73502c47f831f116a228c4148d3911d1342e47f8791291a1bca5b4c8e9106e33a2251c22109b6128c3374537a6a61baa251c22109b600840e084a30a6e19d486d83591a16239439188b909c2436c33a948f1d3e31e4355874f11fa1b0c6bd8b690f1e563cac6882d2a7d2da63a78b689d3f1aac3a788fb11f21e1c3d095bb289d388669a91749a7b2414a2886c5003a0c7c3559419098610ec1c0864d1d4e524441b95bc8c9b300ca579599177514de11084db0cea128c0108f8102b601c41ac953921b61aac0e084e10e9e1c8c32684f727e634f448484ff0a6e1bcc9fd801d1c421e3caed950b27ca38b49bd8bca9c4335ec3218bf917623a7c6064d3d80423e040ad806f1a161aac01184e10e9e34f43d782010a7235eca7c9121075e0d7269ec74f1a7a241cabf4d3d8d561b0c00e831b27c519360e082210946136c1ac87230cea00847c0815b00de436c68595390d56008c270874f0c9a34f43c387a104023884a8d4d3d8442128c26d867500423e04391807109fd1936355874f283246f432687870f4253541d783c52a6119368de83810e9e50143c4864d180631cc6358c5d177654dc3f183af1ef234f45ea464d870254d41d7864ca833241436184c1063e0072a02c74f0f560c9c9f1c4bb07020edca9a9536a2433e149e98ab1224235fca975175ab2a23a2251c4a318f1236e3ef88958dee20b490844a389460704110802309b2136c1ac889500e619d439184ef11b61e948ba843109c21aac3d788b921b61d3c361801d045235eca3b874d27c655da8bac3fb054a36c617882f50e99236e110889500e6136c2518723291a0d6486d84d9004607046d8878922ea5014427874d05d6236c45154058862236ca02540f9786118c5df517591ca220c8ba874c912b088426d8675026a128c86d81c100ea10dc44a4d7b98d6317463787df1af536c611084db0cea128c39188b906b2436c0e0874f1b6213bc3d5941908624fec00e86ab28ee52dc63e940f292150661108db100e6136c1ac84a321b6008c0e088e507f60a9404c9454a81f23045458d351d4e23b441b95cc9b63088426d8675026a128c39188b906b21aac270874f00ea10dc47288fb09fe1e84add8c6b18ca31745dd8bd5106e07ac4748db1215d503620e8e54a5ff0bac16851a9880a0b42251c22109b60d6433a813521b61aac270874f09461c8c27b91a909de50bc6bd51a98e464fec00e81c100ea0a4445e91f307f535ee6358c5d18de35ec7bc511d885a225a5a3c8ed19d2392cae84897852255f244ac3fb05224fec00e44a38442136c1ac90db0cea1aac0e084e10e9e447444a8883112e46a43be87870f12503420283f725fe10ac48586c3003a0bf41198b4709464de2a06d1a90f0e1df444184d9004607041fd84ff00e655b4152537997da118c60b536f981e374c5f251a9912e220c09a86ab038213843a791a9080a0fdc39195e9117a47cc2779451003a524417e8ac1041238eca0651a983820fec14091a9281613843a7936f18e631ac6328c5d1d261f8c41b8a4519e61f1a9b7c3fb26de13bca17536f80ea0a44a64533d8522575c16851e183d62eea8d4c72709e213cca288075003a0a448f0511d8442136c1ac8675026a436c26c81c126de1e248d4933d23e610cc2158595280a213c45182eb0e99128e2518c85990a0e3c1c98ba88947128c4608a8d1516356469a9379223a30646e98beea23b23045468a47285a118c88e5405803a0ca4830533d87f64cf4556c2e915594cf601182a5267a00729b7c22109b619d486d83590e4604d40e091a926de13bc03a91f307f60a4415e906100394dbe35581c109c21d3c3d59451003a0c7455683fb080a47ccaf48595114620a44748aaf1ab2191c9bc533da0c24ce615e83faa3531c8c45e515185220fea830c5bf0b9a228a674cc131ba62fa2556c29105ea51e403a44f9aa7e23a46358c2918ca30e455886fd1cae37221acd0db235e55bc00e422184422ab43374221844222c4110835909f21014aec86ab09c2) (ReplayFast.packedGroup 6 0x10141638a8d15260bf46ac8a57041244dc3a792251d4243940cf86790dda435a890c23909b63fcc09e8d69052a077400d83fb041210142168909297e54fc5468a931ab2295c890913798ce38646365121a44a3a84872819f0cf219bc2dd86ef21af50f4a0a4d69846e3d24940801d253e42ac0128a6d06fe1bf46b491e49e93328404944db88aa136c4758475287d28f6355801b0032427cad48a3c9d93065c7644f31803242a2764c16b018d39b66e190ce9be351b47904dc38d2e53ba69ed46d19a12c4e58981fe99a3212c9494ae988ea4eaa4cbc477224123263c9942f1f151c8e21190d6862725044cb83128ab715a400e453980e64a92026c3850662084c02644db9f5623045458d7f1a6a52ac475918709b646e45b98b3515de054463344db96ee2ce4579815118d9128e16584528443319469d8c6a827f08842cd837d1be204fa227caa3154a292453c901719a1070600e813b0ced04fe1108ec306fa128c110859b03821c8c2ad844f0042136c33b8161027e01d40c48539197a2ba416082bd291a13fc94b878f0de253e448484bb078a32d229cc59b09b619dc0b092a1004204fc0c4867909c21d3ca4684ff252e14e43c3878f0de24f4448494f71b8632d2441d3ff26dd156e39182210b360df4251867909c21d3c22684ff0f0e4a5c886869b00ea0dcc9e884f711a251d4551437d8ab622c41be455b84423b0c1be448f96822df46328bbb091e317227ccc65177631747368bd486fb156c110859b0e4613fc27c87a31a7a13f40118021291a11342518679038213843a792970cee1a6c950813f012e02540c4941f046e1bc4464890306fa549411c91fb0955156e110859b0e4613fc27c87a31a7a13f4a46844d0ab6128c33c81c109c21d3c94b86770d3604ec03a837310aa173c00e82911106240c9fd91369107215427b940b29b208e4a308a5314ea1cd410482fd05fe51744388c5a89f308842cd872309fa128c94b869b089a19dc01084ff0a72523433c84e109f24a8409f809703121bc44418ec9283d220e44187a71212377c65a48838e9e1e844828f312a3513e6110859b0e4613f425192970d3601d42268677291a156c33c81c109c21d3c09d8373281613e4a4987a709ee2154a6c90cd11a2509c2e78a8d04722a8c00e88c12902292418a933d09221c5c9a88c0e89f31c8c2519297291a13e49658cb489f308842cd872309fe1e8422684fd09464a5c34d807506e619dc09d8023291a156c33c81c109c21d3ca0c91f307f60afc27c8f4911061bc40de943307660ddaa19d5c92b9651caa0cd10d283257a4a10cc17083a2f52a0cd117297e2a345238d59287238345e644f989f208da9bdcbad186630d45ef821328914dc646a910c9e633cc488652ff980656bc60b4f31ab564dc488b4ea1a9fa3cc47504f818dc61302750c8d511a253b47ba841d1d413dd65e88e0d18253d2633b813b1eea3e047a4801ca57f512439c850318493e062f395109eeb226418c95129d3f1f8c6074e21a6a20a647848203064a4d441684df18efe1e2c27f4b7fa6a20ffa251c4a3116237c425182210d56166c0e087231c423c6427e84ff0d52008c3d1878b00de3dd4a7a82a5225a2dfa740c4c1119212ea710c7231be2128c11086670d56166c33c84e10e9e37ac76284ff2ade1e2ca0595ed29b22aba6f8c4a30442166c69ec7910f3a13fa583c1eb23d9225e5f98bab18462f747688c068e4f31545fc92dd181913e617892fe8947088476184a2891f123c5f644a398f2225c35582210cf213843a784f909464f443188c35186e37c461844a38e9e088433c84f9221a166c34d80750db21b5c2518ec5112e1aac0e084f11f161c9cad58b070f064afc9b89117062e10ec2604b078e9e56ac3d682391d4e4b7418a83810986445a27cc2210b361a6c03a86d90daa1b5c2518ec5112e19e40e08319114620a427c87270d8a1aac88688e9155e356425588d5080a5062393c2210b361a6c740807489f3128c76282210dae1b542cd869b00ea0c64451884f05ea225c36c86ab0cf207043a7872709e21e5416884f91a7a44347108a9d160d13e6110859b0d3601d42518ec506321b5c36a88a305ea1c9c168879509e2213c41488970d561d3c9bd843309f13a0633481c11fe52ab677b8aa2912f128c11086672ade3b1463c44a3aa12088611084db094622c43378897155a088426d8359094607047408f810e463a7c3d1878b28bd225627b889518e13e0626d80210e46523433a8f8102b6230c3794e9f812a3a7a78ed40b29453a063558ec528662dfc3d18fde96ff1d3c2708f1d2936008ca108e810f1608dc5bf94589d0322d47404f1d80461e643bf823709e250845bf8f1c9d0313dc14194b92b1a563c5f98e8117f150ce2e688589d8b1b0c362801c9d7752cc60948979d76225c11084db21b62ab41ac84a3038251c476250b385e20dda762c4e10e9e1c8c85987a31d8942ce35584db21b600742e68675026a42cc01180212842231c45a837906ee0384a098237023250b63c58d72a26f4dec01182030f5213bc9a94ebb912e088426d8675026a436c55686ab06b2128c0e084e10e9e50b49bd84f728a21e8c3c6940b286644dc44a8ab129163aeaa28d37b09c21d3c46188c7116a4fcc202935109de13dca1988951d76525464b9016a89f1a345f1489598da))) (q (q (ReplayFast.packedGroup 6 0x48743fe8a6514d2250449e8179083612627e6c1eb073e23045468a470e3613945498a57131201b41cf88c11526295c84c87330e6a2a2c69a8a8d1d4e23ac2d9818516e23fdc82e918e899307e4890940b0f561d3c2648bb5179e315c8a7839f0fba1f9c460813f151634d47e688fb28b25174476845500ae2ff421888e528920ff2a2ec82911f61aac3218c4d0d3217bca3288e509661bbaa2cc39f11822a2c69a8ea711d61aac22a805717fa10c400988e528930fec09d813d199e0a4414a8f4925013f365e78bb5073e315c0f58c1111822a2c69a8a8d1b1e291c5778b3516e6516441e944911da119c7e680d508360d52a24c83d107e230454b8929151634d432888e728ba18c4a24545d82f21acc24c8c4d080a1a6447c88e4a8b33a9c3559451282d51560c4815b0379514634c88f9289717bc3745449966a2dcca2244c983f2502c3a7895526c619447c98837073e23047538d31151a2a4c5458a4714ba262452b8d351a7613248dc4343868600342aa87c50f961f9c7e944c990ae0b8c2d9905b00ae453c0f584c8a88b190c4a54fff90823ffa751ca53151a2abc70c88c1237208241c08ea2a87f11d41fd543d83d64862264cb710e361f944c78a0109923f4c2aa8cee9d4329746ac8b751d4233e2890c1f91179042e70c8d3b041214041bb837f07ba042c29e43e3955e0f8c890538fa71e12f2a19d38f06f1509e2f68074a82b2974a0a866ea8331b1433954158a8e1f12a09ca61156550468268dc4a1cb1a54349893483f343940fc879b1f15440e881815091931c2499841f9a1ca23240fc8c0304a222ec5ea540381ee01129fdc6311869439645d90e4a7b71bfc39953d18c62252a9d5d2310b6629dc72b8d3aa54b2194952822d2a094d563ee933ca1cb07e446490e529f14d4e3238bc507122f7299ec9c915620fac4758eab85023aaa952c1db10c94a86209833307d548961cf83a9170d23ce10888f28e43104c6fd41f98e4207e2911d3512739480e9a891fb8cea1f3c20051bd91da23a4ae8882f2b9946b611c88eaa2db0dfc1bb83b9282544de216912d85860fea254cab1155e395c6ac84a91d773aec651944aa25734d45a34ec98cda137c0484e27a99a337a0fcc8b703f11c962a387ca8ccf120423f801a896f100c17e813b003507e609f874f119212dc0fc86670e4a46b4a0f85670cda28f471391f307f928f6a36819b1e6107e68fa82a11db2159c2b687d503f201d442d813528da549a392ce731d9229ea333c8bb096e23243a78725235a507c333856f1c4e51b40cd9281299a006c012882f147a1e6ca684e27a35a507c2b786670ace518caf547259c4e23243a788c1096e04fc7398ec90e4a56042b68ed914b2023c0488045008e4f6a713c4b7119204fc5458d351c4e39cc764912b150256046338c71054207e42b3882f219e01d44758455225944ae09f88c9096e389c5458d35151a35647398ec92b0244ac2b3856d054207e43ea90cf00ea216ca36912c9d9304f426d8cdf0cee541ca3685670ada01d47648018a25704fc7398a5901260244ac08a41004a216c2b3882f0faa23ac14c8abb08aa433c03a8dc304da19e40b681671c1a46f45424e27951634d476c8e2718ce31c441788eb08aa136c5408e738ade137c3e985cb283d389e76c8a8b1a6a39cc7134ed9a3ea0a840ee856d0faa0be442d4e73951634d45468d59027a136c66f867708aa51b497986790ada23ac00c8e0d08f240ea713ce270ada480c0494e27a83e15bc047809114820094a6f882f05322a1c8678e3d1b8629f2525ca4b11d512de45d84b70f36232411c8e731c4e11544758aaf1ab22974a178c6518de31cc63586fd0fc23a4475087c49d0b06ec3754e738d5657b45588e57285e31946148c6f18d644ac61c4e27896e1e6c46491371ce6389c0fb8e8519be29ec747c6730cde04d42b180749d0b370c76c4e278026136c76c81350276370c03a866f0ac6157c7138a7a9ce744dc6328c6b0dfa23246378c730fc22df425b879b04720f7c3a782a903fa4d547f9813d027629ec8b683fb080a10b47968ef91d1e305c5518a9d060a395c69a87351ce657b44758e851fa545b614082910f8e3cc45308569154a45b43375137896e43963cd942e9d4319e491144fb87020dda26dc13d19be3fcc1fe86771b8605b42c886a8896f1d3c46484b70d5657b45578a5d1ab2136c11c84fb18ca31bc6398c6b0dfa3cb43f08405039113eeaf68ab11afe395c11c8ea728620e041bb8209282213ec1cf8bb50e0e2eda25bc74f1192136c25b8d698276004e7f9801289b708e426d8d692a0512de39284b69d0b263c5b847ad9b861bb225bc8c90f5a04fc3a784b718ca31bc6398c6b29fa35a475090d7002604d403a90e5290a082478b8707080a3a12890cd591e5943962af9120a1af10b478b95dc9d433a84009813d026a44dc53d4ea180e601bc7f99353027a3d247984d6988aa11d4a0144b78f5a08e409f874f09b63a84009813500ea35a486b948529c2082478b94452862579c2028a8d1526356452b88d521ca19e4a6085e90dd212dc37550d78bbe157c86b85a09ad308e426d801323f635a2009c01307f947ee09e8135012244de03a8563224319bc86bcdc318f135a66b482a51b713a863a7823909b61eb442a813f00e601bc890829126a60fec48494bf2a7e) (ReplayFast.packedGroup 6 0x34d48c7882910964cec91488ef248a3b1400d90ab08aa084c9db8a82a31f228c3ea82e9058e0ca2082c1f926c604147c951059b6a3f2c4764105820a31e2816c695220940463218c0c8c53508c45182e90fad041603681f907c21eac2f793410c520e041d28393073e0ea408286c50d86445c4828631196a2f7c5e39381037611ec21d84be953706e48ee4105820a2a2c69a85ef268240b447441058bde4d0408295148c530f840fc87ab0bde4d0403685210e9e18a436286c31f9a2a6c4608a9314ae1bd4a2f8a8b1a6a3a9c6da88ed105211543188c092702241418f90bd098230ec8c7843b178d3f363188b629537217c460848d0dea2a4c52b945f151a291c6958a8b1a6a1ec44768fcd21824042314c1f90e9e230454b8929152626241f087ab00da18a454d874f0bde4d04753902d905227dc88b46298bde4d043a7862928b12a6e246874f0dea23045498a5728be2a345238d2b0bde4d043d8885f205a43048088a9aa05b1d3c46085ef2682217c7e6c48d1526295c8bd86f528be2a345238d2b151634d43d88db511da3f34808d02d26562f5a7e6cd5905ca46ca036c1f907c21eac355901100da51447e692f328922ff2979c801288a0a6421b80351be24eb42004fcd8d5651447e692f328922e9a979c801288a0a6421b921b006a37c4200813b21553f363a792f31f9a2302979c39f11724bca7e6ca9313121d3c7e688b928b13f363a786f51526295ca2f8a8d148e34ac35594511002190c45c828317962fe47e6944510524be29e8d35f199d01b603695c0a71f190c6265341900604fca2e496193ae330a036cf9318ee404435581f907c21eac3a785ef00da23041d49515120a041434b86e8820b17bc48289f725961bc4424884b0366290a036c1f90f5617bc80886f50d560f845468a93152e291c4c4892906fa01b41a2945d12c20414866517b8422210c922502d88aa5474733d1f3265d2a6e54b8929151a291c54d4a958b121c5a082c5ef28ba04124b0c5ef0c520e941d48b5b25962d22314c0a1013a1d3c12e821316aa18a45ad8905075e10ec4fb888710924e3a314c0a1013e45ec24e4105951a0b945458d350e9e2a4c52b92510dea517c36586ab0ca2399c4758d79105218c49e8817913ee4d0435589f703062a343a786f51526295ca2f8a9712522a544b08a8b196619443148105181127de2f789050f5a20142d347ad80ea06e43d64247853201d2082ca4721821d3c37a945f1a563564290808b093a12646618935081a27dc8659003140e253c05980ad001a142c39b823f048e1c6408287dd17ea2e448168dc300ea06dc29b502d853240b465e8a86a8bb200c2b386970b4145ee050809f08aa117424f8b59080a0fec78483fd053204f46e192271455249e54b8929151a3564210892711a90b966ac8a470fee45ec992406d8e9e1bd45498a5728be2a345238d2b1312363c3d8885f28b251745eb94d7073e3f348a7806d0e3621042c384e505ca1afc61d545d8e9e1bd45498a5728ba517e020803f0e6d51765458d350ca21b2c7338d790a4218c45e3918f8dea2a3452389d7218234ac5498a571ab207ac044871b198624d449c84e513ee432c801918f1231399e37a8a8b1a6a2a4c52b925111ce06149228733007e399aa2ccb51073e416aa24c8b90505511666790cea467159c2d04307860e48ca733c5b327a10226212808886fb1d3c2708e6706f9499615f9264a367022c8d943e187c24fea54dd21d1535432e007820d0a161cda4ebc4eb0fee1c5a314c2130e6e0db4314818328890f861f095c0899316bc8b243e1899207e43d5874f0ca220dc80883e1158e2d344eb88e91562395c69d902311722ef2811c8e9155e29746ac8ab114920d9490c8e931c5233e42c282b702ae16b47f3cfe722c9275e45c89d69d4720dc4608d31151a2a4c5458a571a6a34ec8dc8e1b0b6611940c28087128a260c4fc821b16e2073c50349d78d5620dc5de8ea114a634ec30f8bac87c3502c1f088b9072620dc81186ab13ae2d547518b80a04720dc474935b1562090452490ca93af0e4c1d2883728161484328902314a62abc69d91b92892291466d8cf313ad408e5238d59219a3a4c3088b7493af16cc30f89d705be33bc81184cf0a16155450089f693af16cc0208185010e25144eb89f908e62dc428589a1099e0f943e554499c320904865d21921993a8e7508ea287c322e44608a8b1a6a2a4c52b8d3b151a2a5c49488371a620f847534b718b661894268850a87c346e40c284550b66291c695820d0426084410488371c560f842468b7116aa3fde1d7837696e306142d98a5d041a084c108803f16e2021c82e89d7140e11cc1a083e51fee133c67743e188aa297401f83450ca20f8464d809f01422d6c5c0849f1d321f8c20281c916b10f8652e8d59007e4174503834307be0f84714951c868728044c78342a02307e49b14e0f920a1ff60dd8d4a899307e4a05885f0e9e448446684c916ee2ce45798c5918c22f445db914f03d60e7c3ee88c1151a291c6c7871b0b0e13949958c1311f61ff41549011199e2ffc532c43111c91ff61cf87fd14ca29a449e80d52196383c1a8532b83d60e7c4608a8d148e1c6c272914f0b0e2a4c52b898900da2a5c4948a8b1a6a363c7e6884105ca119ca2442e5873e250453287fd00c24cac19b82e4a893)) (q (ReplayFast.packedGroup 6 0x1ac6425954a8c9b24146a445dd97f23a2c5e5429783e60a5c168448f85261f521a1c3cf03761312110c0310f4250ba0e9cbfd1ace30420d1c56723e9042e26d9249003101b609a8676806307e40368c6518ba2eec08587dd006220046358837034623a45588a491baa123a0d1c0310216205c6678d8d100201b40fc87ab0d56088409a8672806301b40fc8c5d0e9e1944639803100da068c6018c7303f2042c43d888f11161f745dd8c5d18ca2df457d87ab0a42217c3a788051e86200c0a181d325be305c3268c5305060d0c0cf86f51c5a1a3499d890b153a2a9c6618d35147628343698db50bb9193660192df182e370c54d4343980610f471984c509822fb41c0845521423dda0e9c14317761aac6018c730dea2df45a08afb0a421d3c0e98c530d5e1ac4359933b12163f2c3e441d38d56300c5be8afb13ee305c979923524062a743498d35198641ba0d1c06d18e607e462e874f0ca200c4036810b10be20147a1880303f21eac6328c5d177631cc0d181430fba1bd45be8b4115f614843a781d318a638b4346933b12162a8c54e8aa71986395c69a8a3b141a45ec6da8cba83a707e46328c5d177631cc0d181350e9e370c0e9918f17aa07ac6398c1725e6508488d8c7483a747cc8fd41a382861f7437a8b7d16822bec3a786ab1cda314c35886b31c5a4cec4858aa31986395c8bd8c9a821701b40d181d3021622e432642218d56300c5dd8c5d0442305c47d88b905061a64a25422198ca31ac41b8e99156226ac57a848e821701b463281d318d620dc0d1813f177607e43d5874f04424d6c474821315622fb472b810b11f610c44728ccf064a4f12085cc6518f217bc45c94510d8a1b0c854810a84431aac0fc81a30f56514463c41d383f21eac0d1813f275a01b411088fb1a7e22e4472803517aa333c34c81a703a5088603681f90f56068c1108bbb18ba305c1a18c031a1a123e45c8bd4868707e43d5806d034604fc9d688cd07be22e45ea848f06864cac0cd847f006a3cc2247c06d034607e43d5813f275a22e45ea83df119a0d0c710932a86872eec88d8c5d03d6305c6328bed26f2123c1098331236226d46c7861506a108863559451280d074e3d68c02834701b40fc8c5d0e9e194463981a3006300c46328c6b106e2df457d902311d23964110403183f231746398c6b0fc62eec632874f03a6305c1a18c0300622f54aad8dd480631aac57d8b4116fa3194635803117da20dc1d78ea114a62abc8dd8e1886871aac57d8b4116fa31945dd8c6b006220dc37a83df1d4231ac6328b7d1682294c5578221107646e42d9917080631f8c37a8eb514a6291c6ac8fed1d26275c5ba84e50d2a00c20e9c1f918ba31cc63587e318ca20dc9718c0303a6375464b8ca283a707e43a7865107be30e46328c5d18d620dc5c18c7325e61bd45be8b4115f61af435f85f70686119464d898f12c20a3484c81d314fe294a4b0c7e30f8e4d2452f8421149225821a1cc6518d620dc62e86f516fa2d04a1491b909d62ac45578e57134a297470c883b21320d0c64d4e21890211fc798856d109254043eb4cbb993617740bc86d28347068c8904c7598e61bd45be8b4115f630e42fb8c750dea32ec5588db5147932ee4d591ed19ce26941aa84e5066e32ea3d6c7ad1c4131d634989d7192e4dc251ecaa302a227e623291b292a326ac0a846299082142439941a380da07e462e8c650dea2eec3d581a30c5231d23e4c6f50f92210c52a917a8f93326c4a289f90f91242e86087f91d391f264c787b11986050c88384170d522a8c54e86731cae271408d90cb051e0fba3d6c47708f23cc2314c5ef147a241460186290d8a1b0c798884b290518a62f79341087624143a787ad13ee0c94414884910963cc40d98e3317da567473141a38f6231cc37a8bbb16fa2d0457d874f0ca2305c97987c90346300c96f90e925ba1fdc5588aaf0d2a395c0338939140a30e431485590b5a210439946298dea17dc5038341067e2464272850712a1068e5dd8c73182e4bcc37a852110be1d3c51e8c530d1a4cec0d18e6700e6159c2f586291052212442588e91e622abc09d8d5922c518a6485862883471a345be8b4115f611544768ab1155e2ad472b8d59147645ec0458067198628440d185a310822e0c5f693df890242a623f8f308347326c2ee81a30da528f62f793411cce42a43618a3c8f931f242f59341280d1f2663987c9280d4cee3fb89d71d3b325c71647c98d564bcc3d88b7d16822bec3a790a91806117420692030d2a1a4c661906f15622abc72b917b1d3a1f22837c45d16fa2d046bc88eb108641bc64d52f3a182325c8e947c9948e271c860893d1986265464d817f07de1f241f65203980610343d886f516fa2d0457d874f0ca22354ad78aa3153a16dc4218a4913ae30e435f85f71936268c5008341067e156448a908f09ca2542854d1f32406337c913866f14f615b41508d3d080204ec85452039b860a6465e921b080229ec33591f4a31f04d490143e1a6a24cba082c09f01421272036d5c100da07e41f087ab020a4bcca448801027e4eb434c88f90bde514447286c50d8634fc8c7884b26763b1400d8a3ea157006485552f3a5e631e29d6c8010ace17ac34e85a0a6574cbc9af93dea5e720043a7869911f217bc45c945111ca4d0436286c31a7e52fc5498a8b14ae) (ReplayFast.packedGroup 6 0x30445e78c6107361f7c268437d83f200c43d2829d0e9e1e9c11e8521270a07cca058297047201448fa930d0fbe304c5e89323151a2a4c5458a4714ae34d46498e990bd24d345ff429d806207e43d387a5270a07cca05829d06f914ce833901120864c8a1bed38f0e9e08f4290829700a2419c808932320861f7c692429d8e9e00c40fc87a7047a1e94290938503e6502c14b82390ca21b2c14e87dd06fa30445e78c61073613465a588c11a5e3a9c546857f0b5229742ed87c5141627fc8b2437d8fba07e401887a50e9e1e9c11e8521270a07cca05930d052d0a768fa8699006207cc11c81f928164e143d285210f4e08f43a788e5052e0a746088bcf18c20e6c3ef88c11d4e2a343559414853b1d3c01881f90f4e08f43d28521270a07cca05829723ea1a64028930d0fbe304c5e89323151a2a4c5238a5719261b9c36d86731e36046408883bd27a50a5e11c8b79167a318c60a8bd318d20e6c751959283e74e148fa81f900621e9c11e87a50f6207cc6328c6f182e0a5c2028315199a0a7218ac82f0dea2f545a08afb180611741998e9915622abc4d58e57134a271c6ce8a9109a252f41f580bd039a0b7448d8983132a086c1848e6e853b04fc9a6869d0ace068c91992130a66137c53d4297806207cc6378c65105e1bd460b938517aa2df45a091f50e9e0a7448782970fba32ac0a1869f04da300c1998e99156229244d28d0521961c5a14bc03118de319441786f5182e4e145ea8b4115f61ec48fa81f90f4e04fc4728ccf0d3e4cac15483151ce6300c14b845d080e0ccc74c942314f62abc72b89a5015a271c6ce8a9109a20fac0e682dd1f910a760188c6f18ca20bc0fc87a50f4e01448fa874f0d320a743ee8cab101a0df46018e9908932ac45598a491cae29e473e437d826a433c36186c51e620a7c200429da3ea1a6463286f5270a2f5401881f90f4a04fc9d68e732aea55147988df118060ccc51d942283e731e40f991f511c207e401887a506fa07cc2028ec30f4e01449c291f50e9e194409f93ad269a250c4178ce5089206dc0b4811902220e041de80e511822a2c69a8cb31dda2fc45e0829d17b1250e5b98b3518222f3cac38bfd07360ccc46084d3151a2a2c06a8d8f138e34d474c894311d93396869882f0dea0b1c1658a8d15262a2c5238a7914ae34d46598d2b22223674548820904ea0ef47768bf117822fd45ec86290a0e118c672937086fb07cc761938523ea07e401887a50e9e318c60a8bd30dea0e6c4608a8d151635fc5238d3506fa49247a888dd195633340db8c010dda1aacad04f51982a4eb49a68d13a84630020f9cec323ea00c40f9890f11ca1f74924930d271d0a76231937084db04d47a892fa83e73b0c9c291f503f200c43d287a70e9e42740f9826d036e0a743ee8d13261a30445e7958717fa0e6c20383331182134c54680c9138e41140b7530d83f200c43d287a700a24e1482190d392aa4c8c88b5043905e1d3c5468a93148e29e452b8e7d90de17446494d13836e01bc03880510e9e433c35586c30d8a1f241c083bd11822a2c69a91bc99271d3c37a882f06fa344a3e4c117241a4a7c23f932e853b09b40db807100a21d3c09f8e732aea55143e4829d07020ef44608a8b1afe34d46498c11179e508c5fe4c93905e216e776954117e10a7608b8119253e0364060829d29bd1f2603890a1265e4a7c649848884db1d3c655813f1ce655d473e856700ea551418a82d105020a64149909f146a49fc1cd904283e707e401887a723ea4e14761909d0f4a01443a781df0152098c13681f300e201bc0db82050232008c06493d909fa216c3ee8c7d18222f3c5fe839b080e1f2263ec6f5105e34145228a471a1229d43998f0310dd216e0db811902ba01bc3ea87d9261a171c42d93092722434c90641f383be32ac65e8e7d235e472c2b3882910b601d46f8946d055207cc1bb809118fa4abc05688c1151a2a4c5458a471b1e29e452b8d3528d644447768b1917fa2f045ec86f51a0a4cb438d84e51e1a24624a1cd7912853b0e76191f4862b203404d831523961f642e3885aa087101c1999042a657333c406869d2a0e4caaa11c45d080e0ccc99e53c58abe158c28f53bf879203740db8f54a75b17a49195385917247d2903cea31e15073e4758a0705c6073c90353718712387a9a0c64b17394cee15081dca493190c62851b3ab8246cc9b1520387362e1a8fac03103f2524c8fa95c0a3f731c460c95ad180947d601881f929264d8c01881f92366524a8ddc6970bd21ba28d9c631231f30dc2738c3aa2e3400c9df8910a2c7141c4a951218d5606e461c84c10bee11542c050278336409a865c5fd159142f619886f503d60e1475a8cbb14a542a61998580a1434bec09a906f85e60ff2811c3331345403e2a386709d3b0c7c42590bc9c67200401a8e3311ca19d486d95332ade110ca154e6799e62912719c8010ace4e6a710c8170882239253ec01d14f934369a88477098132ee5238d8f201e281a63ac01f01bd2a6e1e181fb04e928ee4d285f7187128369a688e493ef101c1cd849692c32fd41998bc692472fe41998bca91174ff4491943690f72b6c5af8c25106e23a481194b48f930ccc26947ad978243a45e146d3864e0f0c482843b0979088642b8c97198100c611080310f423e2a358c0350d62006a359c0232709)))) (q (q (q (ReplayFast.packedGroup 6 0x692a46c6af25b9505e5fe8c67282e4b74608548b97ba18bc5ef548998962f2c5d88c4f17c6520e3ab90bca90351e4a4086a8a8f3167ca3c548182da059c26254798b2e229a72ac4131ca94fb69f68c2ea8eb0a0c3228b8aa8e31d8c5d9546398622f1c6048bad276630d2a2fcbcd17463bc45e14617806222c430b4f6d981e2fec5e68c4b172e11747b6545d85062ff2a0acc350c5a313a5b2c7df16c9481e1868d928c2f50549038bcf282a2ff430b803104a21e8ca2ccc230c5e30caa28c385073a2e22550caa12361512694f801902c5505601888b32829511648181bb07a64c6c04b920ca10b42146e45415806250543d18617224e4aac273943b986e50263178c26a567463c2738c2728124acaa15cc0515fe2d145c08c7118be2ef461d94d727ce0ccc37a85f71f8e22bc4d18a53155e3504522917b0c52422c8928fcb126a23c435f8940a8532a7446b54158c2e481cac794bb2612139cad953e7905e31c29ecc82f18b54f1604b9560a75f301462a8ba118322f5ca8e8f6c9d5b3ab45e64ce599ca2e829d6c59f104d31f662f94d718f94e6e00d93e6a72316342f9538f8ace1a5c33747c980321f22984d5b718013af662d8c5918964fe475e8c308c2f185c633920717fa00c43c8879f18660a0c3198b990f4a25465e78b73166a2bbc5da8bfd1822561ca52839712a1185e30b80310f22317c37a879d185630143cf874f187617dc45a8bd729ae0ccc9845371866656d230bc0310f3a1e4430b92ab984248ce3178c308f4b4aac995461780621e749198617240e53ac37a879f0f3a4dc45d58c070f4a2f149c2c9a715e94dc63cf94e50dea18bc989cbad18122f1c1cb83331ca9185e018879d29d61bd4018879d0f3e1d3c45a931317561e945e28a45153a269c199841303d63a2c30b8352a6274c4c995932d8c5e19245c8532b91fe1e743cf8d7307a606ec08b86f1241a065cacd53138dea1e7c955862f175a2e445e3833308264c361ce8e54a613268c5228d06a5570eec3ce879f1ae606ec08b81190a6e03dc34d80e0a46700c43cf879d246653aa94cc62f17e549262fb8baca4670a0c903c8b5006147d6a69883729e546be3178c34a34f13a4a1c5165906e30d2879cfc701fd437e41b8c24a1a70b1416584c0a19717b421d5067870a2f524e6c66f139a19da822c1fd05a1403e19988af1342272c53094b11d86046c80741cf81aa073a821c9c907d9404634692aa9faf0ce4206923508ae4eba54ac645171116162c28a949f93172c2e384df01253e0e6e193090cdd3d4637f84ec9ddb55245e34ec38dfa3e0a757c56d15a93a8e2b68b1a9cfb2bac5b78c5b17f6303c86f8be49ce706340cb81169c37538c46888d525461fb42068c149afb006400d90f3147d357e19084ba9a4b301461d8bef0bee0ce44d14d138b3e19ba672c6331875250e4a18c64999b06240ad942a9927164433b4ac98cd23fca53dcf430069250e7688bec91df0e7c58547c98036007451f47a7a88231b23d2cc1b178a17dc81146e7981e48d45fd46178c2e1c6a312c4ab2b124fe4a2087e3246a4c5c606435983721bba14bd4e511a509b60948d7d062107e62b7835883e730346b38bf8839f033c564417582ea06a2018c1f900621e9c3d291f503e63174a448c5718b620bc5988b6f047a1d3c32886cb04da502c62c81cf172e22e45e683a111823a9c5468a931516295c69a8d3b0e0e46e42d9818505c6252c31288ef22b9073e365882f16622dbc11e874f0ca20a5c60788b9179a4c8c1cd8a8d15262a2c7538a571a6a34ec38391b91c3616cc0c28465039e18944a5426d98ae316c417874f11722f343e48b97074223045498a8b14f234d43738c0f11fa250c3ee8cab04da01a443881b92ad20bfc757494391fa1a6409f93ad27351b9e34c8c5718b620bc74c8bfb0dce20346af90ce8f93316c62b88b9179a1a644178051052e303c9918a8b1a6a3a645fd86e7101632ac4068ccd036e433c35586c30d8a4c4c3e483bd17c91b9e34c813f275a4d343738e73235e147a136ccab0d3e09b2487c5f7089109b6666826c83e707cc65a48ef8662073a46ecc151a262f4a373ce732a8a46bc472932f1be2541c00d8e27288a010c36d853c8a672f041d08b8a89a30a6490d44b7956223ba224cfc71fad0df672c8a9083e707e401887a70f4a47d40f9829718f10a7609e8092852f0f3c028869911fa06ec6ef86ed0d861b1490693c9253d07ce1be8031052e31bc0f98c6b0fbe319411c81f90f4a1e9c028829d280e3c2a1bec031052e31bc0f98c6b0fbe305c632823903f21e943d38051270a47d43a78699053a3a6478591b918061aac22a9379077a0df41fd934d0bd246ec46e813f0b424f1429e437d8502026c0548cff04ea297c10491a6853b1d3c2244297806207cc11c93850e9e0df414b8c11179e0e6ca0b8ea6852f0a748fa88e100620df4487829d0e9e07e43d3823d0f4a14849c281f328160a5c02891f5096e304c3ef8532896f08f402882390e9e148414b906726460e6c5468a93151634c45238a7914ae34d4104803f22223a64268920700a22ffc9a68a910a0204fc11c88550e9e324c2e892990bbe21dca1d92130cea19bc26f82ff07ee12dc76744d18d3a14cc9a687df17fd0df63a7803103f21e9c11e87a50a424e140f9940b052e08e432886cb06fa) (ReplayFast.packedGroup 6 0x522606f8c1701be31cc06f8c03080e30e42fb833313462a7446987dd134a0d1422e933d295d51de06f8c789b5317ac6d45475835e130aa2bc82f089150e63f881ed1a093ffe3ab8ffea09f107482743e38fc20f8a8f8d0f723e150461a2941099ab0cc466a52d38d96069a562c5f925a510d619b8ac484c310d41304ce386d203bc0768ce2889f379c22740cda0ba0332085c13d021502be01f80ae95430e0c55054118666539a9f9c70928714cae9958d4e8627028418952c788ee4fca95dc09528ed43ee00e90fa8f9f1f3c9634ced920a33b2928c901257533261508cc89d3b1d4c928403b868a00ea10ac701042935f600e8d7c8dbf1b7c74e517b8eae45ea41dc6fd107506b648281aca4df0ccc9374ac58bfa2b12719c8fb1c652a6e1908a9a826704d4099540d866655329e4c3b727914ac62f792b0878f12341e34e2191f63882264c5790991321e1a28c86a617026498551ef831247ba303c2cf0c0d4ae6199868d21b23a2a942c3cf250920c604f80a1093d085641882150e694ade3ff803481bf22c406f52118fbe48428fdd489189944d61a79023134d037e45980de9bf737ec3b1875b177137ee613875d17553356069838719a92376417846911d62abc4e38d591562104c6fd86950d2623720e9c40d03a5408622e840d13be2a8c5588497246a23ac17f87dd204143ce1e688ca91bb4074934893512c6263446e41d39d3256bc557867903a541361ea88ca9a4b1174a0643c7a7da0e345c3415d97b249045c540df81be319c0ae8617209a449c4818c5f0dea301495d8c7111961d441c083bb078e0f446928bd728562ef44d38feea09b037c61d85f718ce317c37a8c0502ba185c82691fb21e62aba826cc3b226a2d3e47f88cb25722d3a7ebc8b517a5353e48183b587a6232a06fc15d076a240c30b80df0776232a06fc15d076a240c06f861711960f1c1e883d31a9d0ed61da8c5717f6303c06f93d92a4223acad78aaf0cf2271ca0880fe91bb26dc19c8eef134a0fac858909b04323eda1dac0df28ae23741da945895cb18bc61148dd81be057430b9475076a318c60887ed081a48d45518a9d1356271457288dd116a03fca5283332b0e01441f692b720992b963f69235155224a45f38fd715ca046c5da83d500a2232c33992b78dc24adc2a25475876a2bbc59a8b7318222e64ac380ff281b1034199904e91bb232c45a83bf29490ed606f86f5076a225e2739446876b22d407f94e5066626945519495052e1f743f688dc81bf057447f80df07020ed41dd92bb078e0f441e99453255e395444b93559af62fd272acd7b1865225e37a8d7b18362f1c72a8bac876b037c44b83c11d96037c44b83c1076a30cc989c63317310ed606f8897076a53941af931315d62cc45b78c0f160a2f341999521209d4c4e06f8897076a53941e083bf02ba185c37a8b4f1af64c4a44bc15d01be0e0430b889717fa2fec5f886f51d960f341ea92b917824abc5d3940d17e53b2e5fa89518c662e2a44bc0df0702225c62b8c1117ce30cc22b83390bee3b2c66c8b99079a0f544a84ecb881a26d44db8d59140e3b2c9aa88d2912f037c1c0889715d62cc45b78c0f17ca115ca2983cd07aa2f345d98ed128bb26dc0a854539862506e3198b96912f057406f86170dea225c604840d28360f341ea92b926274c4c60d541b8c2e2e445a786491835225e37a86170bee506c1e683d5255e281c4da92b90c5e225a95cc8ff0bde352c374810d2571506e30b8d7b169f23fc2f786f10dd2059c6e181bd012e02545a788a7114a201442e40df82ba23fc06f5417a61a2eb2a00c5f71aa14fb61c183871719493e48688caa3eb500462a50ad8c5a30ca487cc3b2836243a0aec15d116a514c30b90aca2070ccc80850ad9fbe23169f581a580a24a5c94d854482bb06941c0815d118a42b462a8ae7165a2dac6258bf9181a30bc37a845d0bee440c5e5892322cf26940a85103876a0f345f18d51172942b69f683cd27d5413e1cc91029fd342b40a841a5834a313462586f502ba303462a8bf916d62cb45738c2f0bee22d45e589231f8e26945578aa329e646fc87493e50116474c42186bf249d354619c8a07136a3dfa0d2c15d034a23167f49416834b22d40ae81a5180a317c61d941b18322f5c37a88918bee1c9e87481f39f8e2aba0d2c8b502ba069430b88cb0d1a569c7ef8a9d1a6a271407f94f323ea19cc94b866f1f8220a4913811b0ada0cccaa6851f050214ec44887d483a7271c827415d916a05741c083d107760f4ca3a8c5518962fe45e58bb117c64c7458584691aa23e920aec90101bf185c46540c38186057406f41a5834a240433c8651118a074c62a8b2d16d6312c5fc8c0d0e4e07cc37a840d08ba56bc2db8aa3153a210c4e29167116a248a8b3c3ed134a05fc2fb894a918b19e4a0b489b8eae48620e9c1a5120214e433c8617116a231494b8fc103a60a0c7ef8051212215042f2889b0a3e09fc2eec0230409074e7b686f503a60ccc8b341d3978e2f5ca468bc2834b074c45a86790c2e232c1c085dd28ba0f540d245dd8c2e232c33c85dd27db4fb41418fc0a7db0f549f5519f980e19245c645dd98aa312c61789230bba1bd42fb90d8a2cf3f8cad38aa3134a17dc8b38c0883a722d430b88cb07a20f4ca3a93ec834b2ff46338c4d1822561c5cc81d3233e)) (q (ReplayFast.packedGroup 6 0x2ac455789ab1ab2271c862948c8c2f1c9c60b42af98f2072e06f81cb055e185c5fe86f52821185e36186c50c2e3f646198b0515c93f6658288b3165f1bd49554b0592060d143c882510f330f4477e4617916222ac36186c50d56185c5778b732502304463382d32b0e4b7496f88ed0d261a545578d59138e4314950893d132a426a30bc6f50c2e22cc95546178d56185cad08ab1155e26ac6ac89c711661c0437f86f511560d1462f9521181e2dbc5988aeb18b62cbc2098089218a1a4ca46461791fe1e7446588b307021bd44558c5f181e2dbc5988aeb1a4a408458289b7089302bc71c42af81be072c36186c50d560abc6198bfd0bee3f1c5578617089222c46334449986617dc1a28449196e4c4a224cbfd08260ccc4d18a9d1f8e2abc5b98aef166a318c934844911aa022480e88ed0b1220cc7e54617a1d23042157c0df03961b0c36282af17ea510c51a861711622fd494c8c05068a1e449c7461791624a64602938f17e230141a288ff1b9e1e743ee88cb19462a8c4d292af07822542157c8b10666037c0e586c30d8a1aac1a2861712060abc61d85f71346281c5228aaf0c5e30ac3c88c7127ce23c4a9483bb1166232c99a874f0f4650e4a154791996e1e747ec42af868a1b1436186ab0c2e240c157879120e2441493a930d18621e64a5c530d8bee18bca2b8c26a4eb3dcc12851058f2209443cc87a31a1541c64818251112f0f4446547918666225c4d18a07153a2abc745808924d2330434987ed167a2bdc5bc9104855f0d1430b8cb7055e41c431792750f221e7461052759af63f662f780151f67014c9044cb79206353c0dd83d325721e7c6b9920d0232045c07b929f01c20c7c23d8cb6855f104c19982af0f3e1e746bd8b91175a4c3460d42af88260ccc157938117223ecc60d8015282d3ece6e7801520fe1f747d98bac855f0ccc2fb862f1346281c54e8aaf1d1602249348cc10cf21a4c3ee82af16be2b6c5909104855f240c2f791dd055e41fa30bc3330c2e2d8c56f8b25181230ec96e845d080e1a4c34a90e915622abc4d589a51ab2271c2fe85fb0c1a43141f583531272071c48c4fb387022a6230bc5f706660d1430b89a3140e2a74557862f052e55ec3ee8fb31fb2373e47f879d0bde373a7d9d0e9180d3bb660789ef172d04ce18e81328397037c0e58fb31dd9438e3168c4c9f671bd445894111f6649d435590e3186e30ec4178e772a91438e37a83450506438c459941a9e5324041e883271ec61b1c0cd8f289f671bd47d9941191662fea983c8b12b113ece37a834505063ecc871d00f1fbd3ece1a288b31ed93b4e4528ed3113d072e0e58eeda15a31320e5c0df0d560d140e5930721c630dc41788e9155e35647768fb2a1c74c1c87188b1180a4e3e4599308a67b37545dc50e3a60e1aac45885f7267a438ca2b8c50a67b4f9c48753079f8649d61a2927527d54ae61e9907ea4eb0f4c4808283064e1e7c7b186c7033651d2871c5f7257141268e78378a01f01443d18fa10d8e06640c78f709fb307ccad04ad78c1a0d3a4e0c019003a006c53346b187322e220e5c0df03961ac4448c8b118091ac606f81cb0d5622c430bcc19112230ea25cc2c71145072e7e186ab0666072c2fb89a525722ac40e9d0e91819072e46693f125ba3022099c79f113d037e06f861718ca51dc09981cb03a631bc60186510dea317437e88b718e6104c63587010dfe12341998c390bee2d045be8afb068a51a4417803b11ba51fc08184b90fba49a45518a9d135634d48df90bf11d611b48618945122a270406783ad069d12e625c86510bee2df457d88dd17da3f6491381bb076e01443758f551bbe178c07c80c1253e4c1caa544b99b860c840fe92851fb10abe25c88a68397037c3588c5d116e037c6018333187217dc6328c730826268c45789a5153a269c4e582af15ae234c3ee81ca9d570c840fe928495af0d149d442af81be300c1998c390bee22bc4e589a3134e2a744d286b118ba319456b87ff03972ac4601841306662d045be8afb068a194446994f1011246fc99e86931f96430c23682b9055e25940e54ad781be300c1998c390bee269455889a3153a31945a08b7d15f631ac20988d3011246e48df87eb0fd23f2a358c13328ee037c61c86b111fa1a6456b947c8ffb29844d046b18e12524c0e9cc39120a18bc61487fd196904ce06f8c650266438c09980df03a6412218acaaf1d31074ea3b813301be305c61c85f718ca074c358831495c306c4376431598de300c203834500760c52358cc6f0d32300c63287df08ba403a0e9c69911f218bca258c288267037c63294890dfa31ac37a8c5d0e021bfc6018c73182e51dc61c85f70c2e18bc65a8c29026631bc35881d30286035434a808b21462a8c50b89ab0c3249d484546b18dea317419982a90fea0c2c87b8dc315462a944d58a7915c22eec02886b10ba21bac2a281b70d6713d403a46b190f21cbc43a41d398de31cc203833316822df457d882f25c63a643f98ab113565232099c0df18ca522437e8c6b0dea317438086ff18e6300c60b840706662d045be8afb0ffe04cca1189ab03a61a4c34a948c83a71174ad78eab282104ce3ff80df180651dc22e83330552370c35981d3271e19cc7c1882900ea1ac409987d49ebb17bc7ae548d926a24e44888979019e0d3c1a9839703e1) (ReplayFast.packedGroup 6 0x2cc45b78cc4a91f167c4115489a6420feaa3fc3871cc951f604b80950276023c0e082a50b222dfaa3bc31d28eb089c13e54578d1a569aa20c92527d14c5e3469316a0df41bc200542b88fe3342a0dc8a7113a0bbc1944b839842308c86f8bab17062f72a0bcc5f185613a4a0e53f98fc62f429f8ca9d1a6a2da29f4c8d511a61e9c3f193f8a62f3dd498b93e9181d374662f8c2b18da1d546838dd11c314fa64688e0d1eea1f8c5e64b6996d2573447653e58662413a2fac5430a8216542fa4ed1981e2f947688bb2a7b70da47589582a78719045ee538fa04a4df26fdcdfb18c62ed43ba8c22a55b19dc9568672a63b31b45eb8c1918e24ecc5de4efd877e3bf2978cc1125e23182989cc6117a231a475b8bb6a52b11fc94a530da99e34ea978cc63176a47ee3ef8ef0a31f2efc5f48bdb17d64ecc5d24e1f8706387a8afc47f090243ea703c2cb040d242e177827c90cb11fc240902506f506fe1fd81a3859e114a06fc2cf19d500d607f8865185e00d48af88b1187630cc4598c3101be30d43f18e0718364ae49f440df90ca30bc01a915f116230ec42f8c33116630c437a8b25091a22fc06f81a317be0cc40df8bad03d61d5c4858385042632ec4c28a53155e095c922917b1e6e2104189515f90ca22cc6188c331162463a871c28511a9219645a8865006a4c3445990e30c5a00548fd50e3917e037c01a930d10ca3f7c23a83bb06f20ddc95c91cf0026100c7f98f191d11219645f80df006a4c34459885f1162068c87181bf01fe12342fb862d165a312c62a8be317624c7437a833103d61d5c1c28a07134226144da8a5319b621920dfc8b112020c9c3cf83d11e52520403690cf0ce601cc0378805085a04ec69e88a7098a40942f892f1037d21968bd90c104ae0d9c31484710625068e01a88bf01be11d41dd837706f20f8403880731006068c9eb886527861e7c794915ea61b22c4459862d23e94b263d181a5a01e069201ac8b5006920ae62b8c0f1766317c62c875d061a20ac77c52ab867a2462675c827275a33aa93ac07100de208a92fcff30549117e22f83050939459e28393da83cf24b449a804f03ce097a890d3d30229441609a840288930cc41c184491105430e19889a4806b22cc4588034a17724a424e4eb79d6e3752743c33108c60e0c6714035806a3a1c7f1cbcf179a4b245eb4e87806a47d47438fe2a15b15bc0e04e87a3ea1a347438c57181e4ffc9ec8fbb9cee3832743d0ad0c5a463a650c5392759031e2da8ff32522031a556c8ed11d2115441485d691070cc4231838322cd00d645f80df116203fc7dd809911061aac2e68aad27e230cc6178c09186230ec7068a9d1a6a19146e988ed1e162e445ef8455186a0f041bb85d7006a08dc3ee900f1c0e306a556c8b101fe220c7dd85c50d5622fc06f8aad14f600d409a87dd0cea3dac1fe84551fca42ec9f24aada186438c7439121083a18b46278f0b124a38a2441cfbb116203fc45f80df252e220c0368aad27e230cc6178c09186230ec61a8e0d22ca1f8c5518a9d19ee381c5248d350a8e306c6ea8645237219dc6508bad1722115409e9105150d2ab64588fbb117e037c03688832186438c55691218c5a3032556c0ff1d0e44845568fdea24319e4a20866f106e151c67b4aad81fe22c445f80df252e383454e8d350c66547c22a84db0c5a2ab47a48b95220b0f5492e406d8ada01b453d48839f76026404b88b101fe22fc06f8489002604d453d8882a0e30cc49544fbb916222fc06f90710d8e3c642da81950332066c7b584031fe619d4229807102d2031c7dd5071916203fc45f80df1fb24414810847f20e2004c12d8fe5155b44849f88c33181230c461a8bad1c1a1f8c3ab8aaca243438c8908e87981e4ffc9fc8c591d0e3c2a890c62d181a313c5d8841d0fc61d5c92f5105917e037c4588fd901fe4084838888391063f92861c62d18a9220e44193f1186630245ef8e0d22ca118c12948838bee220c198862d17c541c669e88051e86433c7b590a09107502c4d18a07153a2abc9f288830fc61e9c7ba502194fa18b49c04fd9812a04ec33986770b223dac29c86a9080205ac0858fbb9f7615cc01182a49f7715bc150808e960b463c6184727aaae2fba347c8770fde176a30bd555181d037e06f8c7889f30ce47dd42af84fe09ec175823a81bf03fc066c651068a037c35581cb18722bec5be8c65180617dc19982af0d8a1b0c79880310c2e033437a86fd18ba31ac45b8c73082613e4637882f11ba09444748bed06360edc5588aaf044e09dc4d58d5903be1a3ca7844f9920a0c7c3ff884b113d03360188333187217dc6328b4116fa2bec35583451f8e28ec4d188af14a62abc52f8aa3148a18bc6148727116e31745828c6f18f620bc6ce8a91287218a447882090a0e430c22a846917da37cc1bf84f917760394275909901992c1647e86c50d863cc418f85ef1df6229c4148d8d11c24482393c6c50d863cc42fb86ab18e61c9ca2b8c6e8e4f104c2fb8fc70c5e30a419989a3134e2abc52982d316822df457d8905063e17bc77d88a71052212c3ee88f118d6235c3e384690d261a54143828b127a3f2c4c185090c52184c39d83530486086a30bc1cb01be300c61c85f718ca1aac30b86f50dfe1c0462e88b7182e1174203833316822df457d8c7325be4b7487485890d2a))) (q (q (ReplayFast.packedGroup 6 0x178c3d18a25027a0fe459795b90b86088c33795631b85289633986771bd6170c29d482b806a22c4a0c88b30a3613dca058855015e22d400984db150e2b9411c8a250132547cadc8b2f0a02170c33786791b865074468829510552cbe2f188b32a22113433592e90a75289607f88b3116208e445a8ae5283213dca0590fb165e289433c8dc30a025074468829110570f045518aa507f60ddc72b8a79080a082439d92f11055289645884db0026506445984f7281622d407f8b2f0cf2370c335941d11a20a441e08aa307f649c4524840509be20ac2709461144a4cf2597c23909ee536433783fb0a8e1014415952f19ee4c4a572c4f728ce3ada543c3bf04b64aec92e951f2b71146e45988b5116200d428d8a83150e45dca9a82fb0f9f209c1678b1b0f9e41ba543ca830026136c09a932f2982068c2518ed92b712a0e0398697219d157602883d502c5146e01a80af116222cc45a94190aba146c22a915f0bc655d42b686971b862c6ca83882919e21f74a2f87a30a860144a0e451b806a22c4a0c80af116622d400981351e36146c54195750ada1a5c6e1932f03460dca541d0fb053e4a4c1fd922926f5157601a88b1283202bc45988b518ce4f9c2ae915f0bc655d42b686971b862c6ca838cf10fba3adc3d1854300a233922aec8b118ce4f9c01a9419015e22cc45a80131e36146c75b87dd254a0dfca5a83768a371e8c1df825b11960de4aba86e5216a473a057c8b1116622d401a9127015e1aac36186c521f62cbc25484f71d7512a623f9293053e48a46dc837f06ee0f046d140af916222cc89388b501fe02bc42a940b09ee2a0411c84a92a061154231841d1946004c26d94ab154604ec72b855d077e146c1bb850104121cec572455d847213dc6fd882b257e4acc611451b916622c41df825b24ba56e42b4855d09fe137a057c035116222cc89388b5150602bc28d851d150e489a057d4df26560bcc8bb953509fe0a7c41382cd059e2b74a43921b015d4cae26d94712972290478485d7150e48a499554dfa9be0bcc8bb953509fe0a7c41382cd059e2b7490d9564a9bf136ca3894b914820a842eb8dc3150e48a4ab14a83806a22c44599127116a5064520869b1b860a64543915f1506136c0d184a32982537a543cdc305321a6c34b8679150e15b454181a30fb131f63a78c7d0fba541c27b4fb392061e646a78fb2aa9717a436e9351062e428403a5549815201d486b911d2b72547c87d5545950218ccaa1ca59174131f60298c7d283b2a043198a5898fb319c638941d09c231f2137c79d1ee609bca6a88a5114e0bd40dfd093037d539e01994e7091155063ce8f7304de535442588a485e71a5c2b395c50066122417987daa427484c0fc9580aa7f1bf43e355378eba393aa57cc5f18e230645de8b6518d945de24486c5027645dca578f82aa6b51b4a8384891b861b1486755338c662e82a98c4f704723adca2fc8eb155e2acc6ac8a7911a651eca97841d28be2f4aa97d55518213ade6338c5f18e230645eb8eb71779248660c8bd7124254961988fb8aa3f178c288855b2a2152166048633171951c636294a6a6f7136c04c94c101224caea428abb220b441425150bd948618cc9c04de59bca51c46105085a81642f48428e55234e29146848dc926f54b5641b8e54a10b30c42fb8c3118ae2f345f28331210942f65e28c2317ba309461090bd175538ee99586c529952e0ea398b8309d24b5471d936aa8e351c462b551b880a3c3e78788ecaa332e0c5b492bf156154561bf91cf0805544e6088ba91786304c85e8bdaa57f292472b91a7286d3a866118c1b21be309461092bf1d42294a74fcf992bca118c74f550fa0ee1074a81550b8bee42125c1cb83180d542636186c5270218bc4e05505985619245d055039822302460392b5181d54065218649138153f64149076a9f70ca415e94f9858e0fea896c5e71ec21ba46e18607225953d6855927f0f92550c94054f3859a0812a78cdc31d1d53be2fb8a07136a38e41b580eb171945460d19150a9db025404c82f52452100c1fd8279026a128aa73c2ed114953963ff8d3ca9b3337c14d82911d1e0242a6ad27f251a4e048f28a432482427aa68c7e12bc50c5e18b8d0ca99f240c6a783d303764834a66c7a904e6130aa65c3d303764832756c29921461f62597d4ab237a2a045588aaf0bee29246ac8ead066226945978c1118ae329463154c9877e35146ca8378a6d718bc612526d934e39ba75dd5ed15622abc72b8d591d753a8e6bd8a809b0f0f4c9b54b05a24e19e434b8dc326a22a0c23c847721f62a1e22a95071d461f74542c82914952a0e6e184d11e1252e2540cb051865299e198926c94b32e645ce84e7172d290666f866f2aea433ca5c801b199237c41658ed8815f29645408a8314ce00944ec803914822a1c5428a2b0eb620bc28185f708c6220c0578d86a98315bc9138dc30c0e0dcaa5bd5cd2ba2118ca5b54b9ab7215bc913869709fe2c6c56e8fc90a39185e30b8c10a96f139c60744a9847212a447554b58782473aa59c179093152bea8382990c0e1002490c239124152ae3938be6a9530cc41c190e2a94f42b409d84db2a4e023a856c095012e42b2a0cc13b09023fcc6e19418905713dc4158c5aa947025c7ec549d80e201bc4135441a88223a2a4dcaf316722ddc662549795d6) (ReplayFast.packedGroup 6 0x4d44907874c918b146c4588cdf007219bc339813b1242531451295d50ae622d4aef80731166081c3c688c5015d28ae75e9334944b5364747842d07f5248628d8cdf0072489c867842d1e12011c0248b1f01221d2ca6d8fde9117128caef451b8a36026404b88b300723f7c3c585151bba170444588b109b624840118deb250d248694b8f489117146c01c8fdf0f16072c337487b97a2304c63495e5176e0c3455048559ebe4f44650482ba07e30922adc099012e156c33747a597962f4c5e2906924211e465e6833117c91ac666f8851244e175c049451b916600e445888b509b63f647ef878b0a3632847b583d707f6531428e829b23b1146e01c8fdf0f16004c09a88b1116a3f6426d851b298a1474a6c851300920fec25192ce87af136ca539155003a006c02483d68a3b1d2c3a282f910b1146e26d8039294e489c7ef878b07ae0124253c5d710a6006a1ebd3a116450bce42c918285871d1c11781db27c24c9a137c74d1646076c9f0422d8e9648a43a240af8f1a146467e80ae8397171c2e1874482671d1c2e5874a815f1464023874a814f0f1c3584039917e03fc01c81ca80db1e8c1ea9282807322cc45a88b1006a00e448180a700da1b0c36280af0f2243ecaa58fb3118e4b1c9a886970de606ecaa240af916622d445880af08ee43ec9c08cb71af502be1ef88b3116a22c40578015196e505ca808cd1058501b601c80a7006a240c1ef88b3116a22c4036879924a246ec099847908ee43ec2f184a70dd21bc44658dc3037631f2099d3510026136c13783fb027604d442a881d2a9101b601c80a707be22cc45a88b1006a04cc6b99417045a38ec161806d1cda20141378d3d08f242f2161cde505e64212137ca8307c108b64598039014e22c40998d73006a511475141338072029c45980ff116200d400a94ab066204cc22a8479045a502c54085f7134a20aa116cb05148104ce01a8039116222cc00a80a7002604ec057d4cf1d45029e01a890308ea0eec6cd8377015e029c36186c52b2d029e1dd8475006a240c49080a7037646ec9a884be815f0bc41758403098606ec8e740a7877611d401a8903116622d400989211e36353c0dd87a5299a046201cc8b3116a22c401a80af11fe00e436186c5014e04cc3ce85ef11964824a73822d07ae04348208ac91b8508b63ce94e72a8209ba099c0a7006a00e435580af07be22cc45a88b1026654246f294172a32334469e84550fba3d0c7878405214104ce053803500721b1436186ab015e23fc45988b511621e7c3e7805529aa0c7411682c329ce4f5401985ed04f204cc166882485870c743cf88b3116a22c4a76851d212604ca116ccd11a7a0a7c22a87dd1e863394a8d92fa814f00d401c86c3015e23fc053879d0bde232c9b09208814f00d401c86c30d8a08b435580af0ca25424a15847f116222cc89388b501fe379444582c3257e2ac447480a707820bce96a93e2814f0ddc10480a6858721ec611422d8952146a01cc0af07be22cc45a80ff116200d4179822d00720b0c6f2941728e6544c20e8b82858700e401a88b3015e08b445882f311fe22d407f879f0f9e01548938a2508aa2b9433c869b1b8628ac1918a6d1052227c16681a3058609e4200813b27a92b963e788ff0ce651543764a258f9e1e7c47f88b3116a22c4009813b026a515428e94d513b3179c378451d863a53b444f8f2b22a2209201cc035116602bc11682f3116a03fc51280390a3a11544ec8b2f0cf22b92597c5e7013223fc33792e90b8e4e2a572cde5145629b454392bf15463834a508f74950f437c6114a6daa1e41dc3f1841d182528aea3d93fd20ed276645891268a3b00d405788b3045a00e4512809929f627641bc88b1116a0bcc89380130a3a03fa4ecc8ff118e44b228ecde5239e0f041bb8209145508b63ce8b4e807322c407f88b305e600d4a0c8a25007211fc26d8013015e23fc28e89d928aa473c37886ed06fe17b4335822d09fe137c02349d9944a22cc45880ff05e600d4a0c803908fe0f041bb82091166379445888b501fe22fc4ec8a2b9d42029e6f2940b257e2a8c91991a7148a34245158c11014e3182515cd9f0e6a140c8b249d9a8164cd463394d71ba100e600e928d0f924a7c93f801b204a006494090ab083a29b44ec803914560dfc3ab81eb072e1f8c22a8e0902a1289601a9419015e23fc459879f09521f3c5a7851b0bce289409e9455239e1bbc6a286971b86088c27f83231f922292512c6730cee370c1918de092434124009451ba53e5322179c0af07be22cc45a88b1006a01b454182f31cda0a644028373197a34f43ea844d0a3e20a4958851b0f9e505ca7a813b294e19cc20084550cf2492a3e7c8ff0f3e413228dc06d29aa04eca538f830ce6115414c88050cf2339420087d5080a53f2179c8b3006a50aca0c801d253e409428f84fd06f64ac41e09500815f22cc45a80ff116200d405786ab0d861b1487d82f30a3612a4490451b89ee2b94af68aaf1ab25254651952f28f512a61df929485e722cc36288b10d8643ec45a84a9053e146c179953500661f3a28dc3fb080604d4334866d0346484a057c8b1116622d407f851b015e2486a5583312956502c54085f712422694a5b882b956246b2057c51b10aa02bc45888b3116a00d4a0c882b08aa11fc8af951f2a6200d445888b322be)) (q (ReplayFast.packedGroup 6 0x7c04a847910b209ba179c4d120d20bcc81c45f383ae07643a38ae507f50bce42a882d10f646c460a410b85e6008c03688b1021600e445a88b309ee4ab409d801b2bbe0a6c0ef888b0e9e1e343c588c3118e081c03982cb0be60fec96392e908aa19e4a5788d115462a745248d35105723ac81c92191055222e01192ad0276006c14d95df116622d44588b0507f6222c1658903112e081a445c023183e15cc33786770d3604ec44542f380da22c4085803916461dfc40e878d116a0a7410195d513c653c4039911d085a531409d922305e5278e4f18b22963f23445528a79154629244389039202e13a458f42f3853a57543c6877f116a080c458881d0cee19cc26e8dc305e60a448c883fe93c7278c01c88b50f161e346b9810b00da230c463931b18fa324c78d912128a9324e009906f031a531263ecc7d1926004a64fc4d12ba221c46638cf92bc913ce2798bee93c700e43c5806d116222d460f85f3080a042c3bf84f70f1a1d3c45f88c301fe231c974931b0cf2370c16089e318fa100c649c3771cba04ec8124c7d95ca11fc0c6927c9647042c03688b10072147445a829d009229b426e85130cf21a5c6e181c1012a2c1459188b3103a31f4481911d26a24d9c1014c7d80da22c46e182910d360fec01c8747105222d445f8405094603fc5c184a506fe0ddc1e0930497070bbca76827707aa0152591c291116a22fc1758233045222cc27b881d0406379c168911d080a03fc4f1c4a513c623545518a492072405c2748c27163f20b46124a8391ce2d1a4f1d27909e7306423194ae894b379c27b83d709a25744a318ef90bee331c8c7862f0662309471a8baa87af4c7499a410b80da00e408583d70f1622c42528e6d11864c6c0c6801b2bbe0b348aa44d189a213cc5e644d189a213ce4758aaf28b6356477f44d1981e2f945c18bb2894b529c25343d782160a8403688b1007222fc73688b500de03fc1eb8455160a120423c813b0ce6100433c840519960b2c41481dd044a278a1ebd4a707ae0b34aef410b8072042c3c5877f0f1a1d3c03688b1150639b445a85f300de129426880e109e62c7c429938d1b0e5402268ccdf09a200643039154963f13cc4148853213e4a3493f801d215635f48d2802489e72c7c2b78b1a894b22c4a38818d11861bc2085c06d116200e45418e6d094a51c423c810a894b2c1426d83d7008e20242b7801d10a62c6a085c03900da22c454188b51cda01bc2528299117e02548569471011e4b640858455032e0634268867901c6101466580ff105213cc3a585191ee2278e83b933518e249e45de8c1929ae0cc41c1920689e708d47b89077224d12962528b0507ae068c99744a5890251c214ec13d13c6337a036c03909e61e14036829d004637d45918097109a04cc6ee874504624dd42448901114a12944654c1f80e23da25c1d19d11d50a7601c84f30f0a2c8c42681cb0e8a19dc28b829c96a7511c2fb903d28c51e9622788952b621e9ca278ebd0dee20b447595250f492cbe2b68b8289e701b445884f31646115401c88b525362cbc45984f7183e1e343c5889516a6151c75e844f2b621e9c37b882d0b2d2d4e01c878d11662d4c3a0873f0b9d307e94b929b007204cc0e582250cde19e4490844f89ee113a5c1c8511a012d4e45a866f0cee14e41fc9242969f171c2e18e4489e72c8c04c806d00722d3c23a84f30b8e072c462c5c3230513ce591803911622cbc33786770a7204d409e807501262314279851709bd2cbe01c88b3165d2d3e01c806d164622c445a8099012e12244598b2f118a04f466f85391ed6347a597cf5f0ada328433749e39926278a591c06d00722c8c23c8b2f16092c8e5918b2fa84a00e2591c8b100da00e458288b529452c161168d9519e21d1a572c2fb10b121eeadf918e90ab21ec5f446a9905a1f7c37b85978f8a504c475455b85ee1d32036c06d1162136c01c87850ab6025c04c884d0266072c6ee87450a2e16f4049822503b63c5c20181350b2e24049a88d131139165e3c294fb1dca22d40d1455b80721e142ad8597120222c426d80390f0a21540238a6d0a7251f4116801d0a260c7c4278ed28ab700e43c2855b0b2f37d46b4801a8ab722c426d80390f0a21540238a6d0ab613740e08677109e04d43a386a905d6167c2cb88a0808f011c024874a94db19bc339813b045a1374024485589b60f5c4238f43163e04d46a1455b916214e401c87850e961d144279229054a04ec45a8f6b07fd146e3208c2080db00e428d88b109b6156c29c806d012e02644598855118a29b4099878d0f160cac5128e8116a60f4c564c8c3097929b60118deb11623c5c11293510b2e2894490c515250d231601c95d5252e1ac628b8c9e80db156c01c851b1162136c35888b3118a008c036878d0f161464512826f07f60bd442c406d804600e445885391166147416185190e8621641778f9705ea0fec215820700da4faa462c6b1007222c426d855b116613dc33c95d5116a23143c6878b089f225475e844f11a1231628e85131fbd1ac62ad80390a3622c43588ca1284a0f5a358c8b10efe0f5c40383e08ab7146c01c8cdf118a1ac42ad95d5124219ba520cc4f186a31b43d38e50944b225475e84f7080a10ac9f4844f953a113c69a84e91836307c6138e3f1849248604c85c70396157c2e18e450f1a) (ReplayFast.packedGroup 6 0x4f5c09a810b0d8a225a0dfcc1908c62fba085cb0507ae4c9a023c039002601b4023809509a1011e3c288b5018e22c4582810b008e00640e08db882171e140638b05003a1b1c42781c105de23fc45981bf113d031e2e485cd0e8901b6458806d00261aac01c88b5018e22cc085874f0f1a1e2c463829b0276066c960952703c10a6e01c801300da22d406388b302161e2c3c6874f01fe1aac00d95df0536037c70383fb0cce0bca085c10b012a04ec0cd952710b20b0a085cb050036577c14d80df220a17ca063c039116a01b4009810b0e9e1e343bf84f309b6037c29c813b018e023c2b790db19421f4c09f873d15b914e600c801d0a71136e26d84f38072042c3bf878d0e9e22d4036801309e6156c06fd15510a60a7c3ed866d01be41ba2adc6c51d8a006429cd27f213e49f494690ab004a20a46be91a489e7004c362803902161e2c3bf878d0e9e22d403686ab298a14e43a081e1118e11fc1bb41e189e60784a4a947b05e62f4c5e88bbf17862e8c2318b6485e713cc0f0949528f60bcc5a34539821600e43bf881d027e01b40098db10a7236e476484028a732b942ad410b821601b400986c70a72042c01c88b5002604ec44bc19b018e011c2b790db1ed60ff2063c1990336031a43dc8d111aa1fb4a3d45398216136e0098f19007201b400994c509a304ec0cd84a5a4be100a085c03900da004c362822d160a0cbc1eb88b302150f5e429829f0fb636e42b78048865f1b147628019008d042e01c806d00261b1458294c5038236e4085832f1cba48b4a95432f80261aac0f084f31e3e5252177c2ef05d61d1a0f0d12b1539070617882f50e8d042e00980390d8a01b4a628b05045a22d4114894905ea36e4024851305ea52245c1406d916200e400985cd0b921d143c5878d1fa257842d18099012e22d40368b2f046212240f0406d807222d400985c90b9a3f443a285c50d86026404b806d1ebe2c6c650859d1c4e1ac4767406d8d86026404b881d027e1ac47678e270a723dac152921a802701b401c801303821e1447f884d0bce072c452889d0592042a179c4f7155e3c1c6ac84e91946301a0f0c6510412076c78b8403026a379c20284f709e6234c54e8d35154626dc22982a905e657440f08a8311a62a945308a791546292464f8ef922221a543498cc723b63f9c80b41e191a62a7469a8a831bce1344ae88b1f28c6331c317918f08c6301a0e0c01300da136c1eb803909b61e343c58d730e9e0cbc0368013038222c40f088b309ee22d404b86790d2e370c9a8829507f6115423a94cb094920ae5ce855d8c92309a26dc06d065e00e400988b10382078445984f7116a008c09981cb1a9e08940eb866f0cf2370c6f590d709b611546f384a5aa0a292c81c8daf1492405c2748d3918350cbe009806d0aba0cbc1ebc66f0b764ba2197c013013200e42ae878d065e1e2c3a7806d1162078445980ff116a070445f86791b860a5425281dd1c0e0fec22a83d6894b2074104823103ae46a4252455d807201b400981e1116603fc45a80230382026404b88b1117e04cc0e58209044a08c433784890cf237ac78b84db080a129627b84a509e623445518a9d136e34d454182f289b7178c49041e1807201b400981c1013222c40f0855d0efe207409f86b12baa04f426d867708ea171c462455d8072072c33786770d2e04f4049851709be1d142e083f5116613fa1facd4f1206150c3cc805283c300e400988b500da070445881e10efe207409f86b12baa00e43c5877f0f1a1d3c45888bf01fe136c66f84550cf20f5e1eb903909ee52bc4688aa3153a292469a9017105613a40f58baa87af13dc52583d683c301b44588039002622d40e085a30132025c1ef88bf0ca204cc0e582090cde19dc33c86971b86046c09e82a90126131c28b84df0e8a138441485c107ea1574197823501fe22cc1eb84f7103a13fc10188d105a2150c5518aa907f2012c9b08a4906f2225c072841d03c115763a28829055219e411581010456138410480ff116613fc2a1855d10f6339420e947b1812304c5ed86f706624fb4a7743f58e8a20a4270811b041222d41ef88bf080a0fd407f88b309ee13fc2a1804b10f6014c11a83d7078223541bc8aa3155203940f0c43520ee292444b8a1716a6186423381e0912f303c7ce901683c300ac4c38465112e2cc45b78c5b1766331c4a2839704aa078448c48978056339c44586f716722ddc64e488b94921c741a489a490f713dc115805119ca23545518aa5153a29244d58a611a6a39a414e8cf90dee4d2438e81e520ee2d1c16f8185051a26544c78a030aaa017443d8b1d193521ee2318467162a021a14ec7911dd907062b688511d5e042e6e1866e802701b401c810b0f0a21ec00980231bea006c09d92ac802700e4036810b10f623fc3c2829d008e29b4a78869700264d441928897003a11e46f18f04802701b401c810b0f0a21ec14e804729e2004c44b81c11d8e1374958888a912f1e1404a8291160a0fea445c0130072042c3c2806d10f60a74536867911621d14116874b1052213c09d83fd01fe115424082350f9e339483b841d233d004e01c810b0f0a01b443d829d14da19e402394f1116223fc20282c70c0e227c414884f003a070409d84dd00261d2c22a8481046a1f3c83b8ce490f7211c7368855853220143ea426f8046)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd61e7805116a609f207ac34501fe03d40288ddf18f10d6e2738c44847731bc632870718d5041e54d807481eb041c45c87a30f421e6c07a8db0845317e42fb8c2c820f03d40288107012e22ec1148023251508a61e78107035e3d5407a80f900a20d6c157410781ea0f3c02881071b7222ec45a8229253e14446d7801f01ee22e411d827d064e36c2114cdb901ea0f3c028831b250a09f40fa82271af5041e07a83cf00a2036c06e81071b0e030411485410a224a7c080831b28e908a606084ef087601d4190837481eb0f3c028878f045203d494f85151b72150c06d85c11b32040207ac78f079e01449e080f5032e06bc0478f550a2603742a185410b2a10ec6af8074845308a418d827c9bc714542efc5df0a7d0dd66e8827d09760dd411d4dd18132025418d827d1b2a12ea6dcc3cf00a23d542a18541036a16546d9c43b277601d26bdc23b013202546bd4db1a366524a6d7c0451b0f04046bec1f5044609ea6bdc51f004204026b4cef504563d1a6a2c5c10b9a1bc269cc32905d20bb41fd4a09883a0c3450484969a3f10742318e0d02a2466c5544d138732118ca2e8f7e9a23118c688848299072f6c6078b8d0672320a1c6c38d173d2cce4028b33113d33f616482cf098133e600e939a99ef04a4aac4ceb82e6051484a4cdf9716299c5e04cd98fd21fac49c4cd18c6232446194cc78bb621ba65ec7f322d132de2ed830f133e2842650c33503e20d5264fcf1b0225324e26e8518990730246098cd90dee40ca409c813114131fe3be874498fb04a40e383f0970743dc87291f096a74a140eb823a968f2fa419c8bfe966f2f7c1c48bc6965f2fac1c48bd2964704a41f842bf857e0a92463c22b27711b9e07c86e68ed718c4592466982b231bc4638c5a82b336040ac8bba8ccf199c6378c5b0ed6309a333c6690cce30a258fcc2909d23172334c7650cd12ba61c78c0e95bb07f403a4409871e320a082c1051a1e330c2048496959310246614a9f8f1a0bca541cba7254e451a536c4bd09864d4421d82cf02ca114239ec3c3063608a439e4a2b880e26c24a4c2291291136e3c784da944b47fc46045c38b8619da4f1c05104f124865a8905b1699242e7688bfa91b3014490448c78eda2ee21ecc3d904ed23166438c7f17a9230eab592ef170d225e0fe82768b87170c26e92ac8f4f0f3c78947a598da1bdc62f47718a26137a39ec78f04ed1b9e1d983788d8f0c8c0fd827e8d630c8c13f82cd114119b625f9579098504e609c92ac8cd31dc461046678ece31722f9c4f71ab229742f994951daa33e437345f398e231b48fe8c5e8bb3554c5fc455b9ab2271c29c8ca327622fc229ccc0529623062298cc6b18ba1f8c63944ff84524ee2279c5130a75136e1148748889f2f745e28331083a113a268c3971709129e20e94a8850b107446c833107060a12227c28511b10fde3b48e0487c34e3c914890a87af52945fe432f818e072c33b42f390a647a2161c22b077e0a767a38ef482bb2f040ae8bf0853720b4137d36b1869078642987da81bf0a745e6406d84661d22023c9b71c3d004e00980df0d8a00e40368785008e3ca40cd813b012a4b9c0f088472a4e46120f0c039008e01b406f809500261b1409d819b0f0a3ca497381e1018e22c4355822f058616d42018829116610140ed874b0a324ae4a208ce4845f025425241e18f0a008c11a8747108e12920b1cdf50035037e023803900da1e144808013018e1b1c06380df00360cba06fc84f063e37a479586dd1a1901b6459801300da011c0cd813b01be22c436286ab0b6a0f847f984050ace33ac86d87d30cf220a47f2813f9cf623a2085c59b09fd037e009806d033604ec04a80470072129404a809710b2008c13790ff058502be15e82a480db011c03688b1002600e4057810b0efe037c09f8b2f003504fe01c8013008e01b445880af02161dfc06f878b0e9e04fc53e927d251a007400c89c110521a346be80250bb22a7a09fc8b10efe037c3c695e10b8a17347af8eaf046a1f6c59b8ceb08ea0eec1fb8ac88217031c36340af807222c436180af0f1a1dfc3c580df1ae6409494f950115d2532a057c6c3160a08b425386c307ae0cba036c8b1007201b43bf878b0f1a35cc02380130d5622fc45a80af003e230c07f88c702160264af086c3046228949078101145611540b187a5089e36cc415924922821e9a085d4c52bbe381c96340af807201b43bf881d027e1e2c3c68047002602bc08595d5027a1b1c78c8a252bc24e7411a410b8d621b1a057c03900da1e343bf88b5040620743c5804700261b0ca628477223a02bcaea85191b6236e2057cdc3008e00e400986c3298a01b43bf881d027e0084057874109ba19d409a80750b421b74023803900261b0ca628477120601b43bf84f70f161e346b9874f0d5645b446394cb1056130c17f95e31cd102be23b8db109be19b42b18b7e80db00e400980c7160a53140e08db905de08b402388b500da008caef822f08060fec45986690cda4d4440e8e0707a209f429880ae80db00e400980c7160a53140e08db9045a0124363851307f6004c0238d4f0d56101445994052a0a525454e8f5327c5011e009803900da1e1445880c7008e008c6fa801b0d8a04ec0cd85b52a4e22d47b58c1f1c81011e01c801300da1e1406388b1116a011c423901510aa) (ReplayFast.packedGroup 6 0x472e5c4864917b9470660e91bb8c922e4a8d9d023270946b604b809510b946a6605845d17ed469e5db8bab286a2eb266fccdf17b141b68368bcc81f71924603404581f60112485cc330d6a3102286c50d187d0f5e95789ab12160f5a8d2c2f905d6227a729c7690fbe393c53b8d7f1ca64ecc5ea8bc1234a004c5e451a5a7662d94232846716222d443b487df1c9e29d452e8cff23fa154464d898f234a07a40f1828c940716bc14689951406021c35d84c8a34b1bdc3ef9392a337303c5fd952129c610348fc519183762414262518f9ab227ac46a865f080a046c1ff5185914212d444e5183976e1f8c5d950958b3e181c84a517789764ce49b48376a2db09445d351099dbe11048845169863e4f1a8afcd0717e535ee0dd86f288b7005c22d8d7b06a93abe757874494c727a4531515195122fb221fc43f229b23f44725147858a0ca2296c52d27b944de25f84c505da0caa898c5c90332006214ec22b0f120a72896c3bd274d35b60118d6ca25721244258018a243116c1a8801706aa0cdc20d90ea9b0f0e5c0f587570dea291c6c78dd50e36116c1a8858709ca22b46c3511d803e390c8eb85cb10b144560c6818b06fd441689888d0a0671bd437d821c9487277c55192cd0116290a77fc8eb20ee2abc3418d59188a3bfc61f4ed1812e3b424d9c38513650f663d083d893670cc46ea89b319ad3e9619c90331f4943fe4758925052d43ee3ea85c70fb143de3ea87db0b2615c2872d5251ba5437e0cd8018a1b710748e04abf88fe2afa86bc30d0ed2095a11fc75128721fc411f50cf984e30ac61084e7184542f65248a17134a341c1a4c3490c3142b63208c26a15710041fd8193091142864178ee0a13f1ab473c509587fa44dc0b08074a10f10c41fd40f7866251fa052c8ff2bda22cc45a803911da23a4556845510520de494980f701f20064047856b163601c460f80a49b633c6c6d850858542100283ec84308d623aa824cbe31eee2fe21acc90506b13fe637f8ff8a07b4df404a83e0a05f4bfc639502583161baa810c82d1735405e166820096574e945958b9e8f9b164c98787cc9fd3476c5754fe7833248327eec47907f53f6642888530031098e3a282630e993f5623c80188127312435a8c3a812320b4637408f811e024c04880189fa32c945b18adf18762fd461b808d18591f363e687449f93200c2f6889c9f634d4423c84c09f3f06ec3d34f9d84561e243bb484f909e213400c4f9791fa34fc25f4f838a2a3e227bac13f18e5278e61f8769175d0f664f183d89ed70af41954f6997ea0ce45ef4f539a6a32cc7bb86271d613d2619d833d1232154c7d849c180a2270278fc5f925513c664688f138f721972783c03d007e495c58a42e791d20b9c4764d6f879e35ba782cee117bd3b9648188ca9db32a8c57e4ed5976e0efc5f44ed3981644545d7490b936e269437a890a9da302642444d1389d22e3a67cc05124b12dee3f68f1094fb1a4c3f488d0948732f4661442986a20d340a982bb085128fe10981819b6a21042d9873881d72a2c659821307262a4c52b87610e6a22ac1b5836703021bfc39c9099131218ec07580ed211e24445bd88f2865b0b241964a2f873605424e0c5ef0f42150a3e4c3270f423bea024c8eb1fba464a021c3331fa900961988d12803b118c1c1833116a5006667c801b003a006402193810c66290c01288b52891009600d8019003a010c0248cf9270218b453e862f138236fc012863314861f241c083d307820f341ea927f23ca427c8558331061a28bc3cb878b147e4a0475bc1eb04261bd412b8cbb130928be67c801b003a00649c0863314860f048f283cd213e0cc41ea90ab07a649fc1c08043009218bc4e092891d6e00e49408a2f042646526dfc79d20f933e6a638f308f93006c00e80190092010c3a78dbf25021f24798875f0eb233e23e4cdbf2502006c00e80191da200943a887c89da33b444e0801b003a0064024874f0086150c2f790209da336fc94087550f9322cc3e44dbf8032409400d801d009236fa67cccf91382150c2f7864314f93b3e037829923953b2640492f88c0318043818a0682db05b435345958b2a166c37742758152026c13a4cbf872e0c340f584631ba60cc472f8ab11b26082c52489ab134a106420d912506a21be465f4ebba6323e7a75bcfd11d5f4c543a54ea3a412025c7d081bd8dd21bc40b381bc9073154441c87c49d43240c3cc4d5d9aba2302562c00d01622b1432a85af0aad325e4688c972035382670490869d1f18cc5c44e81880a04fa564c40b159139ee994929e9cdb34d45ab4e6989b24532728c5f7185d00ce20083fb032600ca720c45507f638fa6f4c51926ea02646f44c83981217dc6414e3f9f0e551a71dcbfb180a38a45ff4e359f322fba713cc3f18921f8c6214dfb8bda506a6facbe108c6302a6f4c84d2715379e3418c189bbf0bbc6f44db98e3a090c1b64daf866236ba593d26f2a462c9a6d8cff325220ff2023cdd308c6011c5584daf880e40bc70b4d17aba230545e98e1f17d531563f78d16856307ac3b487ed1c1108fe682887124aa0ac411f8f948cf74a74624867b18a9361e6c78a070a460d5419b8d7b9222106c49a4cf18e0a281a5a9c41d1fd10b0e3c682c29537072c2b947079b32323c23e8cf08bbf144c278853e8a2313bc00e85110bbd)) (q (ReplayFast.packedGroup 6 0x2e4c57e8ba09bcf379c6054dad833e1baa6b6ce8f17bd35465e4825117ed345e47495a1298533360b2815b2109327e0528b9c990706e488c4b5395ee2cf45bc8c71014a2f4c5ce8beb263e4f9460a4b478bf2302a593c6b517be28de2318c08939b20bc73142f385e6202a4cdc0ff17a92526a94950c83c342fc1818f148037006c9ab81e089e713c4279480b803221446ee40c588ea421c5448431258e12f425f8f4b1ed60af403a8d9b24ba031404782a523de202c9e881f8924722a4468860b0e2d1b5e2cf84bf097a059c1648074865f4e7c9de40a5814a50ea189d0f91561069633e909e814b0cbc36b80a5065e318c08181a517d6248c07f42578eae084c4c289b514a62abc12b917f22f60604189492386620d142908b7915ee22cc4588c5b18e21bd42fc8683140e26949548985155e28b455187f70ff22bf4044955f080a24e4498804f12462ee4750917318a1248e10983850eae448a0d2c0ff27ee0cbc05288b3034a30dc5dc83d3116231c462d8c6316f22cf457b89030376248c984847522ee0ddc261842d26d1248e34186b50bfe07ac3ab86f506663f1c8fc88af1346294c4f48d41148a45ec314865f211643044eb8895824633120d2c0a51d424fda052c32f18c6305488988cd112a0f547b9892317d622cc07f8c5b0072107437a8c45034a17e457e8c5115462a744d28d3506664c2405286b5186d248e45980ff12460cbc6318c5b0dea444c4a48c45112a08f460a8b3d15ee107419883831c1a52a428e8aa3155203240f681e5134a24a485a8605033e266c16c4949865e00e2491c32f0dae1a0c889455b8716156a487d45d2361236e1c5833111b522565dc9113182a0cbc6318b79167a2bdc4598c5b0eae22d45e9841d072e07ac9798039188a17e457e8683154614744d58ce723da0cdc87683548daf00e462245c384a203fa197cc37065e0f3463888f527e90f3636b8c15186e1cb4a2380ff068a10741e689ab136e22cc62d889505862facae885c31a2e0e0c8ea86211e1d22564d5841d068a2de459e8bb92b1e0e5c0f5801306aa358462286150c26222c35a919915fa1f8c233895915391b5e1978c3712064fd21e6cc1515462f4c651841d0fba2bf4622801311663004a118b42865f30dc19783c10dad0cbe5bc8b3d15ee2fac44a8c15263e22cc62d890f07020f541e68bb917a60cc4197490fa2262fac44a88b318b64c7c60a8b79167a2bdc45a88cb17a61e3419883831772236e0f58264912b30dc1e986d7a1065022312c33103d6268c93645f3866207ac82a45c3a1862faa2adc41d06623a0a28ecdad06990f1e8018a06865f07ac889826582a210747a6420583362c120d2c62d186d0576427874882730f1c5c48bbf07322f6a053c039014e06940ae8829129204e20aec039014e069416188b51ee6057400988b10ab61f3c10241398f1a37743a38745044a144c04781390d8a403a0d2c039034a25240098039014e099400c8fdf0f1a0f5482686c303960cbc33789cd289a1b940894265814e0f5401c878d012e3f7c3e781b10d8a22d428e85c30322327a0d2c15d014e00e400988b1105206943e788b5109e09942adc85b155e3564312890e84cb0f5407c8d56834b00e4161815d014e0f5401c878d0026069482682059c7e22c427b80ff10b62abc2f9855b0a8e046c33b86d70ce90696458924e82bb00e43c680a71a9e22c40ae81a51162029c0ae80390f1a353c01c88b100260b0c44a8ebd09ee081437b8c6905362902102cb472492236c80885f720be2fe46288c4f07c6329a0aec0390f1a353c1ea801312020c9ca408f290cde19cc8f58de1199a00640c98d6e814f057400a88b500721e3400988b104ca015405383bf045628dc6fb8d6d058a0812053c0a717862f045c3906d178e50045df40a79c7e35449578923014e2d4c0698c831f322c9a5a9cb0916922b0c5cd8b8f172e2e440a88b530dee1f8c27485f71115320e20e80d313de490459389ab186a13345fa492397b64fb46414265916222d40ae80390f1a004c49188ff0bde232c16182651052213c42d86c51aa22abc3748d590cf2569a6a8cd51174109963a382651149248e7b693af0c4a2a8c54e8d3529a61bdc3f190ff1246191461749238bee26943228922a1ff2e2c5ca8b8722062e420aec8b50072004c45890ff058613dc92f815d1aa31e946029057187630646a88bee82bb4abc92c815d01a640dc1cc8b26a4bf2e745d0902117164b8c5c65259978641a4972524b8c8a408287fd0ff12064faa87fc3d100721e3446541398042025c09c415d9c7e43fc0ae490f8f4a30144878bd682bb05745fa48db983630c46178c3511b630da924d24917d12d1e5a3924906722fe46008bfb11b62fca924cbe517d62f8c46d8bdc9907320c5f84c978eea13a464b52438662347e1cb8d1ea45b0e5c652841d05622a8a64bc7ed192d486e19282c1204d185e30b8c18a4330bec00c51398fea107c89c44d1a4322e342688b86a43348641ce8399175148665e183a317451a2e341868aa42704b4201404d9726310460e8bc917c201345d743c7878e4fb45e152119832515c60652078aa24d2a8fcc33313cd47c63248b849b470de41bb8da3003e08da8f4c6a11a7d3b5e76b8018a3cb115c7d251d98bf231028ebc5f9187d38862fc8bae8d4b01cc03786a51c41) (ReplayFast.packedGroup 6 0x6442782ed28ee136c29a88a0a3af227c7b0885c8d5f4b4c1d486cb0d5e1a345a1879f08261f7409f92dd10523b044809200a35f19047e1515fa1fe448e6da862d075143fe5a191230f0a43fa891cb43119a502c8368da50072389c8eb8683116a3bc406991230f22268c50986191a16138400a85ef00a64242891d06d16860eec83f8d0a9107220c45a8ef0a0db22fc46680391c4e1a0c8368c0f2246451620e9330a0db41b45a15123a7fa143409f51198f6a1972889c8b50026029c881c28302b1436e482884f228a436a87fcd4f21f33694876c6330751436e4278019063e227a678c33b19e143268f580189b6b36d4625509f9e6631643fc949a9e671fac3f194968d5f1abc9ff8db58fc6313a098cf33075204c477943a9986a1f8c618413182623ccc1d48db509ee460c778839f0a6241b695c8fc320bf48cc3f191ae9f8730943f18c209e6736d41d484f7177a3ccc5eb839f0a624ae48934fc1916a14c279cc47b08fa0062799cc3b02623bce31885309d9718ec2984db59d962ef46da8c189d97460c7658c0f074a0e5c9984ecba3061f8c6098db5874a0e5c6da43a99d9636941d491829de34fe45e64ecb977a2e841d4c39d075236d607f85309b4b2e6c3f18b969ae3241421d84bf097a06e468bc32500e9337e3c385e5113933166628191003d3316ac581910281322e90a8c4297f30c8c8c44a6f9b6a21045374bf79e8e0dda5f9c389066245fa5f8c331071210947998d5c974f211c578c77716664162569c789064e480445089051e0128be2318a2e95071aec923435991c20d6251ac1bb120a35ba448c41d15f9162e5fa81590c62300a2adc6ab0de114762f789051bbe213c6ee41cf84563bcc1db8f4682b350440ac8bd9094e300451a8fc117f20b0c5d381cf0f1622c445a8c05178248b45f8828587763b920e7ca3502b22f641618ba7094e30042c58bf3116203fc64b8c0482b3073c51a878b17e61e345d3877f17f6129c600858b116a2f0464b8158839f3b2c07f889106620d141af84a71802162c51a872d15a62d6458c88b317f64a8c2ad8bf12b4a0e0c652922d050a14745518aa5019e073c0f289b714f2510c445870b20ca3ce44bf821d1505156e6a78fc2894f22cc8368af1094e2e2c6458bfb17e222c4602858b0ab62e9c3e78fc2894f322c5788bf1116a2f0406988b1180a162c2534af1946a1e1448088cb07a63b2a4a8c19701f91c1e0eb81fe8b17162c36593068b1722d45fc8679146a2f0438387850efe1e343c58c0117f62e9c6b9935512a2240c2c581bb07a6045c3798af1033216fc364495197e248b4448470797f22fd494c8bf50e0e2fc46a789508e0f22c46028bf517ee0d7c3834caf8d7a35c2645c70717e92fde2468bc1146a2b4c5ac8b1917b238fc9578383121e0994827820903be2e2c3a3882911d646745d383d5191528d64598a3495072f645698b5916322fc471f890e946b337c5ec905f17162ff43248bf3150622d451a4a83877622c483f8cc4946b417c5c58bc101a619145fc864917e6337c5ec803917fa2fdc5fd8ad316b22c645f88a83174e4a9c3ab8d8714a629d4557917b0e5228d46008d17105e0c3477886bb10ee1fbc6574a3597822fc41cc88b1146a301486d8da52b4d2a0e77e88ff1505337e82f8b8b00722ff45fb85f917f61bd41af909f0c922fcc45a8bc1255e268c4d380f719be4a9c75095a51121427e3228bf8a0db22d45e0505f97fa00e482f8bf117ee17e45fd86f517ea2b4c5ac8b19116203fc38388831809417ea7592b926122242105c1e50416148a82ac1bb0772130a807c5b705b62502662d30918090d6619385ef0f421f244538801101e205c6c68def06b206e42e690272432130253ec08b14fa24d44fc918111d532c61728e9d198910663f8841903da35846584ee788ce3b9a65dc83508ca23aa383c8b1180a3f0c5ec87070cf21a0c5fb8039058628d45418bf10776240c578908326a92bc648180390b16420c0dd86c31ae6046437993912a7128d65ec88b1180a1a0c5fb8039058619e47e188ff0f0a28d41e088ca946b1e1447f805326aa36fc2f790410a2a1ba46ef818f14691c1e4a888b1180a22cc5fd80ff116a3f0c5ec83c10e0e2fc4ad28e0d154629244d58a8311fe1f3c4658ba7254e1d3c3ce83971ac2457a541c8b1180a22cc5fd80ff18024c249168bfd05862e9a383c9030e0e4c243178bfd21062fca383d2b9253110a63c187071de50ace19b80cf06a1082e45488ad1975056660288b917820cc44588c03073e08f445b8159254e2fec5698b5916322c5c5788a8d1526291c6c78989224a0d4407b8153019e082c658901b207e1bec8a490eb0566079a105cc0511722f0411e88b7254e22c4601839f06622c5c5468d8f06a2033c0ac8af102a62fec5239125152626245698b59163210a43f88c551506452410590eb0e352bc645b88b9254e2bc45e04f99930608727b6cbe50eca2faa7a6d2691e5343249504f15935627ba11fc065047d243e1c1890e94130e5c5044daf870636ba747c8bf00ad39a60118e6890730e6486d47518dfa20e2117c137045d04f63a8943882630d1407f408f8262023a09bc137011d036606c808e81b7036c04740e1827a023a056c0ad011d008601080e0828300840a0401f803e050207ec01f01f9040600f81009d07))) (q (q (ReplayFast.packedGroup 6 0x22c46368b7715e62ce41e88ed5003a40da4d8cc45105a310a0c3c8b1136103a60748186936308e43bf8c690f1a004c0ac88b5136131a611c877f0f1a39647368c6d188631a462c8bb7184a22d45e88683192d39b6ae982390efe13dc3c6874f207220b45dc8c451cda336c55292149cdb50f47eb4e598f1608e25b9cc11166a2dcc5778be72b9a236a71ec41314cd38ee42387d49c6b139438d4df7905a47f2180c78f1bed01261cb830108ca20fc0244dbd950625048c088669b6b428472c8d9c9b4b1e3c6cc4d9390661ae47534d7d83824af44504d638c8a327a66ac4e7245a2ed24d8c25113613186344893897ff101420983fb02b12fee17d94fe970f1fb491a4b4383660062582c6831acd2aae2038cd4954351445c38391177d28660698b92936303fc45e45c38b8605624d4cf291d15220e7278aab1dc1129e6108bab180e49845e2406d894e3b04466806d02ba14c48768da520da1f8c5bb8b39281626a401c8e270bf2220c466815d0a6201b48768da520da1f8c82f8fc316861e7471a83c1119623fca0a4889a3ce3a8a432c0511afa17bc7ae854509b2036ca0181148e93119ca59459b80e217b42cd8d26894f23340ae85311686129c6da87490f3a46ba3a4c8cd02ba14c45a189010c8a232c1e98da4894f23340ae85311686129c00a8748894f23340ae853121fe1f8c03680391c4e1a0c5a192b9094e3f0a3a4c8cd02ba14c40368b4312021f746d280530c923f0c3ce85ef1b9e494444e8fa110b91abe48283270a6918e63f58f0b2372294469d45358bde462226dc6891e75129e630875509d24ae41e985f90f9e35cc51380c90c32286466d88b527e50bb61988d6314cd01b64668b4302ba14c43c282ed09b63b040368da51a9e444a036c8cd00da38d40ae853109b63b0445a8ef10662129c55889ab05da029c09891831d52457a26dc4a7119a057429882ed014e460c0368e3509b6467477844a785da23340368e35094e20a40ae8531194e0ed6009815885db23340368e351686129c42781711052057429882ed1c4e14d476088b51de20ed46d2863915462ac447488eb0d7211bc044909e8c7326ac50b88cd02ba14c445a8ef100da38d41c3833122be034c34185f91cca18d638a8618876b23340ae853116861e1471385351d8224041da4601955e3b8229ac8cd00da38d4253882908c623ac5578d5909b6224477844db919a05747e044a7919a05742988b43094e23fc6da89011d8201b471a88b522264c5c7138e6d1539129e89188cd02ba14c45a187850fba227c17f889d0bde3f0c25386491b49129e466815d0a622d0c45a8ef100da38d43c28d4f1d823a7c3a3841d04122a821d4c1b3120a22242f68fb0845b11e47a7406d919a01b41d48ecb045a2d0c3c283bb1202232a116c3a9119a01b41168eca85db1fdc3f48c58845b136c116806d168622d43c2853525a2006430084a705da0a0a300c53516861e14116806d0a42136c30092d10032008c3ee84810f0a4b44a7d84a5113e06446de46018f0a4baa29acb430f0a08b43a28b430f0a136c1d4806d0a42145c6f488ff0a69136e26d822d875208b403685358c6a36d2116cb43045a213c03682c305db14846b990f901f20f040d88116845b2334765806d96863f0c0368205909a3e0a036cfc30a6a0ea41768b430f0e01b42898745045a20a410288b50c0236d41418e3d02b22abc2408d5906f20eec98b46019b7e3e240294205919a14c40aec631075101b65a18fc30f0e08140ae884f00da00620aec2ed02ba014c6d283a9119a1804778863923de2d0c6df84a70d5e36d231ccb430f0e390c240822e8c03233445a853102ba47b46d2415d96861e1c721853502ba036c1d9837929d218020aecb430a6a05741d488cd0c720de41e08ef28c730ea417688cd08aa3ce490c95a51b6a365c1418aaf1ab238ea300c84f1b2a1d220aec15d10ca0de20aec7871c8605741bf8233045e00620aec37109020572102cfc30a6a0ea446682ed0262460c5a187870fba18e458285ef1f1214c410283b307723bc490c848506fe02b411987430032228417f8329057a0b1c300813707fd1806760841d0c021f8c4d88bfe8c033b0420e8c5916622bac5b78bfb2a42466c3f481510666464c4d58d9313ba43443009078a43323345a18f890a6217bc17687870fba48cc2409218a467213c97b8018a43311547608ef1083a233409891830362066c37586792b4e357483b8a9d0eda271462c8bfb0f6e4a82102c8cd16862c147c485310bde14d4176813123061e1c3ee837906f63ce43a182311b2a228410281b109020bfc37581130cf2036c8cd95a50eda35727c4c8ff0782420a582c53507522d0c3c38db51f1222d41e08ef106f21abc582848102b13e264668ef28c733f0c6d2863905da014c6d28b430fba23342f78f8923da14c46e788ff003242440c793cb09f93e265a182ed00a636941d488cd1f1247be31f8530a3db18fc1d44f898bde23fc8f64535875223341768b430f0e1f7429a85150a263e246d280530c7e14c431c8dcf0bde23fc89891eda12237ac37446398c720ea27c4c0f902c6500a29ac2ed0a6a03e40298da507522d0c31c8dbf196918e631c8db48a6b2d0c4278f8885db0ea45a188cd0fba0bb41df8531077a18fc6d244dba3922d0a176c22b26521e1c77a8d57032e) (ReplayFast.packedGroup 6 0x130c71081b30d5e006402a947690fb179c7b088a51ec6181c43e4ed39ab249a41e689c70666281c02b87bb254138f66c7833308260d4c6ac861311a92c8e1cf8f9307122f8c5ed8a352ad52af648290548c1f44ac3ea446ba286356442f92690fda40742098f2d11aa271c235803b0c1e052ca068ed3038e2af44c8460f805a356493487ed082623542c4901d1e5a36bc4e38333123a24f4582896912f6265450381f11da602f40e3957088d7356420988d524d2162480e8daf138e363c19983530056055448e893d12d2265430680cf140e183c235846d21362c8a307d2a11b8a183c84d4b0b9ab2104c46a868924d216246d789c706662c2c71e4eed86124a82769c41306660fb4a0682df061138f65828a069c4312f49e68a6c9c071a0c61f4c9d8dea30c25dccb4115f632725a3c89d113e1d1c3a285e70bde0bbc9298234912b0f3457d8b411b5e271c9508dc50512047c44a4b0b8cae18140e3940c960b0ae49c4808295430d145508ba5070e2e12307c08102510f366ac8b05079a43c484043cd960a0f346ac955d161624046ac8b052aba183c585c8cd2b623a2a307c3330826363c30780391ab255745a38709160a104c46683df24d24fa43ee8af1908e2bc43ea4b05879a240c30780391b1e35642098333160a2c2caae88cb168f1e143c68c9f0a962ee2585c3cd0c1e00e46c78b0511660d1477287850f1a56ca582c41306660e041e883d3069e2d1c0699072879b183c01c89ef1b1e356420988cd06660d141ef921120ea557460a878511fe232c1c0834f1616034c5d483cd1719183e4f78d59119a183c6f38e8a8c1f35643078b04968f104c199834f16164002307c60f2286363c6ac8b471a9e22cc3c28c3f2aba31125a3c41306662e4c71e854b17c20b0c5d7460f8c1e450c85b4b05919a19ec745460f9ab2104c466860f15de2cd462093cf23b2235c3f187f70ff236bc4e38d8f08260ccc7e385230df21c3c68c955921164b0a307c9ef08260ccc27386f5140e2d1c2fc8c450c1e0054710460f9b1e291c0f587570c1e0d4a4f7c9c71ab2328c22e87dd25420a045828e030e1201b42468d8f1ab2104c19990f113de2bf47698e3b00713b4e6c78d59082623347698c3d0f9e3a0a701cb0510be356470689c708ba37140a58ca30b120ccc8628daf1b1e380c690893d14d21fec3d888b300d9380e582848d1b1e3564209833321e2380c77988b31dd93bce3e790809c070e5c83d4b059ab238344e3845d1b8a052c651858925420ccc8628daf1b1e104c701802b016224f449a899512c62c1430681290102426c5034e03869e0d4c1cb8399005a071c64f893d194a380a6d7cd591d16363c346868316d62d9c7e68b7d007236bc06480d316922cfc6c78d59068a0f345a68b0b15ea0e041c28b5b16aa289ca168284879b1e343e78d4f079a1fb414b4daf807201ec03c807700ba027c02c805b08260ccc1a783531de62d24459949703d62d343c682c31a9e2d546d78b5a9de700e41ce8e3d169a3bc61618b5481071c3c0414ed58d123572765c31f120a06ec8c884c30c0e4e5a760c07300de1a9a2c3ccc30afa161c8bc861884030d7445d82009d7b0ef48e74eb9881a3572071d15500310086071802128060de2754c77d00613a8e95b94e5003211e42da94a69d3f1e240184e6d8b5a16cc32e4e698df6396619f89a29c0725ec0f84dcf9cba568c1bc4dbf9e72465a579c02315e518e63f486388527212c3ea829327ad29060c384f71d7a0d945204b2791d22c9c4754a55a2f6210c2328a5492171fdc70189d68a1b143448586b506b631221fbc65f0fda234454e8d351546285c47488ed05ce20cc0be8c9b14020fdc2bc84e50aad0fde1fb861901624192674c9252429322e34186b525b92c9e5938df498d317a427a8544976f3ae45d64b779afa1f5259cc1b31f6114763c5810d0bde4ae445983f500a6147428985451bd654ea579c7d50fb2171c2b8459b8d0613f635a813e896f0fec240847f00310f5e1288158821b1e7447f85ef096e0434039859d2835043625b859b0f3a23fc46585ef07ae4104374810d036206dc7d08dbf003213646e7881f09f90f5e25b879d11fe232c2cd83c121e617bc45888b31bd639a426c80391b7e05b408686f107ae02646a2938a896f166c3ce88ff119617bc45892b12122043437986f10b9222cc25b8af31bbe4e2c00c88470d8a1a9c037909328352bce3ce88ff0bde232c2cd9091021a1bcc25b88b325621bc42e483c121e622c401c816d07af1aac11486c9012a16d49c5882907ad12de039859f28350f5e71f83d7096d26c604c80950d91166e2f788ff0f3a014c6df854509b2166c45984fc84a7118c12995c2830f061c14dcc9f0c6630da0c3caf3105a22c4636818705362edc61a80ff116640e491690370c5a353c627429b905a22c46368239186a0b0c45984f7014e322c4d88a9d0d6a18b469a829b189e3a846744af3916a20b481088b118da41a40698af30d06310c0098159116613dc053926f073a2eda579d069105a22c46368af3167240dc91688b320712ce68348af3105a492c6279021116231b40c38903119622cc1dd84f720722fa446881eb154626ac07b4af3a042034c416924b189e22c46368239030e2edc6348af31dca40da579c0d316ee2bcc59c801d05862fa2634c82d176e)) (q (ReplayFast.packedGroup 6 0x27453b89871dee416c12c8b5b07020e141048b5502663ce41bb420383ae2de45a883ad11662df41cf8773162e080c549820914f20f1c3a34203814202741cf8af883af075c32b83ad047a211c10182c1040e2dbc3ff872b25fa40540e087d3192a076c2c7852d261e22846be8ea3064a0a8a103c2c104062d4432b8b81075a08f43bb81c10412076c11a820704aa2d6c20e858c84ab195c5c083ad0eee082410389851b5e2d644c48a9308ea4e7412a8b7d00260eec4808d9b0d233d2c662458d931227841cb88308583080c0eb8b51075a08f403d807900ee017402c805b0b1a0b04a4b458d908e1ffc3959015192a14b48c28d7c85830b041d6877720b20eb432b8b81080a1ddc104820713122a4c4c28d5904aa2df40098afd16cd09561cf84108407211c5a8865717020eb403d807900ee017402c805b0f76525c10182550b1a081a12ac4050142027c4c289891b5e27845ac8db7199611542178b5b072e1252101c05b00ba01dc03c807b00b20eb43dd9497108e2d4432b8b810406082410389851b5e2d642008cfb0faa3d0c09a87cc840f07ac050809d04aa09641cb839f073a1dbc5ad8b7d16924ae45af4203875a1dda0ebcb51047a01ec03c807700ba016402d81df15761dfca4b8203040e381c0eb82cd0d2238ec5bc46918cae2e041d680a101461fb43b4869116fa1d1c099882910a621cc00c8a7714ea3bdc1e68b5b1fba2d623bfc23d15761dfc5bc87bb8ffe38ea3bfcb5103be1a444598b7c8d230e7c3b98691162d195e32b904a8d2334a482846578cae19b64588b7c8caf195c1cf88b916a1195e32b8b790ed21c2411e88c11526262445c89208caf0eb411e88b116fa1db423588fb16b60e941d680a1013a2304549898904ba1636104877688d7211c40087d50fa6227c44e8b3305d216ec2c68329003234fc03a88e502c233745d343ad80b6017403b807900f601641d6949708d614ae7e68b7c88d71d3c050809d014603fc3c2878b116207ac5bc8b5f17021fb4274901b149a293c52389fd131629d4295825910e614046aa43c7905244421d6c78116be1dfc3238b7c83f32ca47708b24829706cc371912b28c902f61e29190810315bc0fc83731b8501f6190807480633564018823d01120202018c07d1ab2104c01888d51b1e0d147d5889511dd02066ac803124d2104c46a85891c7a0ae40168daf138e0ccc48e8b0512d2281c05e846d08ba2c746308081001631f205ecd590826235471e89c7254237140e38657010101f66ac83cd006249a420988d50b1238f415c802d08d636bc4e383331682305c22e92a11b8a071c0a5893d126a29a41e382b90e1e1eec3fd4031879a11ac03e8b41006238f40168daf138e3564209926911aa0ae42c480bd075a4a840e384cd03d629ac3dd8e3d005a3564934841311aa162415c8daf126a0ccc1e344cd9ab249a420988d50b1238f415c802d1b5e24e41e68b4106662c145858081140d0eb671e802d1ab249a420988d50b120ae46d7803100fa02f448e89c3079a040c2468d8f066611a402b8b05075a0d3c3068a06817b0f342358c6f138e363c20988cd06660d141ef81430d22052c8688c5307da0e0448281bb08aa19b203ec031091a38f40ef83cd138e363c6ac841306662354266807d0d221a240a590d1112a0fb47c98455064e2c8c55e8c3d1d3e4a14640407d9ab249a420988d50b1238f415c802d1b5e271c199891d127224f44b48979132a2b5c0d3823d160a281c03e8c610102002c0e383eb07e211b409440819c7a356493482b9082623542c48daf005a24f44ca893912f224744b489c7066607c47149559017a04a4040817d1dd901f6002807d000e2cb40f88d2d1c5233da56bce3d005a3564934841311aa162415c8daf123a25a449a84cd0062271c1998905037622545828a071f2635bc22a92a11b8a071c05e8657025201f480144cd9ab249a420988d50b1238f4016846b1b5e0ccc01d8089160a511c503403188d60f34018934118dd00c62668d59082600c446a868d0c962e52266cd59079a00c48788c5280630f3456b8b9f1d060f3456b8b9f099a00c4466834507be2eec7108bed070e382a710c905076e3882705cad7079a2e7c6c784131c152b5e26680311b1e356420988cd07be235444a8ad711df43444774ad7920a0d141c0956b1c423e4a477c3331b5e38f40168d59082623549348589160a281c6c78ad6912b38f46ac92690572104c46a8589005a11ac6d78d8f066623bc1cf834f21a229ac3068ed2899b38f4016846b1b5e363c6ac841306661d3c44a926911aa162415c8e2f11de3a3c1cf90d1118229ac6bf84cc9c5f0f343258b09170a318474f8b9298c338f46ac92690572104c46a8589005a36bc5858c60912b1d3c71e802d079a36bc4e38d59148e104c1998b41173e22546238e8317761e543d0878918ba30a463281ed03ca3fe437a8a071c62181468c8991127255643448e2e9d07363c9b848959d523a7c8f08c5c806324142f38f3b1d060f345a085a3012e38f4016846b1b5e3564209926911aa1f742c482b90062311c3448fcb112a31ac535912b03d6228c1938bba9d070f346ac92691d0600c63ee8ea900623d7c0364f3b8bce24146ac841324d223543ee8679113a3ca62e686e89d07356420988cd0c963a0a779c1bb10fa4642710c3271e72) (ReplayFast.packedGroup 6 0x54c0a486190cc6191c265855716ea13b2103c05912ca17e44f58a150b0d075e3188bde827320dc98684cf0b2d037e1508299026e04b42b28074819b025404b84b72155028e40088b111f622e45ea813901be239405186a118f1028e40088b111722f54051813901be081c3e9912b019a23ec40088b111722f540eb80a30272037c10387d3225620a43ec8c6511ca1bd4803824d064a1a9490d814b1a9509362fc8edf00ea314c0b086ad049a2fb4198858108aa11a41fe8c02849b3dbca964207814622c4632880111f622e45ea81d70272037c47286790dea151c10390070bf2093476f807518a60584356865d145a27a44d291f906624544601424d91f6200445888b917aa04e406f88e5064a1a940a585ef28ca1304895819b1a95081e47d8801116222e45ea80a30272037c472869f14f60a4c00c80cd845a0332051c8fb1002028c42387d3040e23942c8824d1ebe333c34c85f10b4d093640088470fa623ec10388e50b2222c40518ad30faa30a4987874d0c92076c1788b9f046a3dbc798856b0b76500c2d3936520b1081e051884710021f4c3ea84311a7e110482c85650ac214643a641d7919a4cd209cc8b11f15037e69f8801116217ac45b8c5d0146319406f8bbb0f42478a051c8470145037e4588d3f0862300c0eb90070bf20ccc06f81eb0eae04e44d18daa8273037c4588431080a04e461c41d78d3a38ca09cc8b1180607ac19985f71346269c12640a391f6028a06fc8fb116237f437a86f718ca31ac051c7871002480423540a1953e1e3445988b101fe22d4161807701463a8440580df0272028441487450e8e144c11281d727d5080e9878b1a83af06bc97a87a681433a840eb8013259202820ebcea1012e0f443c6823d117e3e9c4748aaf27d601440d78e730bea027c85a87a70a263c6c06083fd0386496c7f281590286133209cc0770f32028a050c15901422ac455789b7079a252206fc0a300ee0f4483f40a38f1a01dc1e88ee51fbd0286653958511d1027e25a827d04fe089499040778f1a01dc3a288290e96082416188b1116a40545a980ff1166027c03d8aaf1ab2028c0508f7300a2150c944890d0dc21b6c913407791620b0c45a80ff11661e3403b8139013e1ddc10481d7002633941148d6d290a0cc409c841d24ce26d46ac8d8f140e234c8ea80de813f04e45a9809f10521d1c10481d70026028455189b7290a499c6b641d782b238fc76681d718322fbc5d08aab1875075e02c83cd136a49cc7838bdb159e413c5c4409f96a6339403d8aaf1ab20f341da809c80ef0b0c54f878d00ee027c3a3820903ae1f3c7ef41d7916222d407f8b5301462a8c4db948b24ce30243178c06814722c445a80ff1166028400981591c7e449c1e6955d136a303c8d88be4814302746248c1917de30ec19883832329027e45888b501fe22cc414884710a22d4c28c807b155e35644e3809f0026056471f83cd1fca14e4762811b1a85027e893809d90f6379c6528e0280f72c9c009885a80ef0f543c680510a26145403b884700f31d0c81e407780a20f543c68a9f101639cc7b988b5116222cc3a3822525ea3dc408a81ab036236c44868f8d1e8611343ea8cf9197246d202ec0a929e61f5202dc7ed189501667e68b7d040602745a68fcd16fa01641e58b51077e2d5419883d516920e040eb8b5b083a028478a89de80b33f345be809f00722d9c02c8b6b03ae2d6c45880ff170210740514059840e3f345be807700f2016c03d805900ba027c7fd88f511fe2e045bc88b309ce525a103cfcd16fa01dc03c805b00f6016402e809f1ff602745a688b3292e232c3cf88b116f2139c5c041d787622e0404e8b4d1f9a2df40eb801516f1075e7e68b7d00ee01e402d807b00b2017404f8ffb09ce2cfa04fcfcd16fa03fc04e8b4d1f9a2df47788b63013e2d6c04e8b4d1f9a2df43c686331692353c103409f96c60ec45c08fcd16fa027c2318383274627744ed89ef1a6a2d6489781d687633f34336435986b21aba047c08f00e90eb61bb8ebd06fd0b060dd83b70f363e7c0288f551d5603e4634807502d205ac6e880190bc63e8474242a3876208ac9c1878f1e8d028e04f80a30d5a19f451c88d484b31e546d3409d8a56080c04e80fe81431074418409d84b22de459f807700f2016c03d805900ba02747fd875d0142028c0f587ed1aea3a5c43c425980ee01e402d807b00b2017404e8ffb047a09645ad88b301fe22d4a4b803903d61d5c5b385f90d060a8c5af92b916920e7449089851b1e41fc07b83bb16a90a8e03b807900b601ec02c805d013a3fec37a875703d608f429084e90c92341c6b98b49149a19041e98a1b16d618640648a2684b303fc03b807900b601ec02c805d013a3fec11e8345072e107441889df130e22cca4b87571241095686981fe813b14ac04e820391622e0204ec20316c62d4404e82078c5a2daa04ec05b00f6017403c805900ee0274a4d820704aa2d6c11e80a1014609645bc818710ea29dc5249141167d09663c28d4f0a3a2d243248b5e84ab10741cb91a11061081e03d807900ee017402c88b31e65027604e8203916a14aa0ebc01316cd027632b8b81014201ec03c807700ba0164051805b03ae2de410194970fda1da443c865717022d440eb8b7900b6017403b807900f60164101949703d61da43f683ad0142)))) (q (q (q (ReplayFast.packedGroup 6 0x315250ec0591485116e02c800508b527f602c800520f127e600280591b0d27be02c8005224103ae002805901d52786002805921d5007600280590039009602c80050049270e02c8005197d26c6002805919d5262e02c8f94820b0014082495980b22e0a4a8c05919b1252e02c8ce29293001402c948c928b016479141e780b2079a4a0c0591d0d237602c88dc8893001402c8448927b001402c8d0e9277001402c8d24927300148b8493580b24582490c00500b228f248fc059000a252a48ec00500b227e248dc059000a380248cc00500b234620a8c059000a054248ac0052291244600280592301023602c8005011923d6002805912b123be00280591f8918160028604806f001402c8036912b00145764889800a0164894487380b2423a418c05914a11fee002905c8f9b00148014799800a41923cbc059000a3ffa3bfc059000a3f2a2e9c0050ba51dae00280591f7d1d36002891a8023001400846a5800a245234fc059000a3f8233ec005123119b600289108caf001402c8c9a8beb001402c89448be3016400289408bd7001402c891e8b77001402c893a810f001402c80868b6f016448e458d80b224f2033c05900cd161e02c89388acb0164661454980b224d229cc00500b237fa295c7cf2572043228cc7631b91133602c800515be2f1c5d68c091876490c5ef44b580b200145e28c2b15b62eac603924317b9110602c8005179a2f943c88aeb181e2ecc68f8c5e878f2f3c5da8b7318cd0e4e4768ba908c62e921abc06d27e22342195c8a3272e0ca2179c37b12a20dda174cf7d18050b263d0853a8403300c6328c5d17da1bd427c415d8f1e0bca0a9c07501ba080205cc059000a271c19c8ca71eee11a4758915722fe16dc7df8087017202d44ca8a071dde0fcc156908c8103036c100407f85d23daa020cc77008203d40dd80811172057403985e900fe24140a98e850d5626c419583c5076a2a2c1648d35085635dc25d415380fe241445c815d0aea02040eb804101ea0d1424688bf0cf20ed45468a8b059235644f58d3507be44340a98631054f2eb43b98c3682a7234402c80051aba18c456f8c2d186e4cdc91f814902a6195203fc8b902ba01cc04081bb008203d41e2807f226e0ed421582c880ff0f1404088b902ba17a4220807f072635ec2c8859f03764f2c3788073078e461429d8d4522621b2408982a7108e3dec0119310854f0d5c15391ad0a261d0c0ee80da878f0f1445c815d0bd235ec0dd86f10d5616442cf80410e9e1e1c1e387d32256221c0cd84c288830f141c988b902ba17a40dd86f10d5635ec2c8859f008210ac25f84790032173466f889d0e9e1f4c1e3c63118663fd461a415d887602040dd804101ea0f141e385ef23ba01fc35388bb01ba05721e3c3b5151a356445d8631185a30dc61d83b1a46e30c2164c6311fa102060dd83c70592383c36581d7008203d41da8a8b1a6a32cc04084411dd208b67b4917e810306ec1e383b101ea01040eb86cb0592383c45c822d0032178c37583b5151a356445d8081219905761ae811324ca4f4c20040819b8619e400c88d10fba05742b68f670102038433b422d887605c41168441876a2a2c54695ab00b200146598d35138e19441e283391d62455c23492730882329a1d8c3c703ae01040dd82c91c1e1b2c07a8059000a0f1421d83b105a60ed45458cb31a6a2a344e386512b560ce4758927308d2329c8bf844181ca35e48b781131276021c7a980dd12d226544d1807503a20aa484683f787d60fcc0a490b0879711dc79043c7878a1b0c3628019072606ec35581d7008203d41da8a8b1a6a3ddc1e3842b0b150f1e1d895aa876b18c45d68b17186d0ec623b83fb05d212ea1c9c1bb0bde3b2c8ee42c98bd21a5c375429380b2001434185f90fda44144688a9d1a6a279472583f6808301041c981d683f31314164913680ff06ec48292cb097e53740cd86c8808303d47c9403f8376477201ecf6f0013213c9bb4005800a1dac5a04005964a00143168b2c800b2c940028b3500122c843c5807f143a32cc01f803d008217dc31586330d6a2c2459488b51a9e004c5888b1d1632499c58a82c31f12094203fc005166a0024590878b164a07e458e807f1a9e18cc58441f983f22c544588b4501fe269c54e8e0d049b0cc41c1841d0a9107e62468a9d000a2cd40048b2100fe22c445a82c3168a2c4408688b319462cf43f68b3080ff2cb43168b24801318bc59240078f1a4132002cb251f7a010401f8293165217fc01e86b50c56288c52b8d83143e27ac6ac807f0012001c0028ab903f22cb44588b450cfa197432f824d1e2223543fc87f702922c0a126c293165217fc01e80410d6a18ac5108ab11446295c0fc8b2d1cd622c45a2803f1b06287c4f58d5915720ec20fcc04105262ca42ff803d0d6a18ac5108ab103f20ed4126872d105220bc59e88ff11662cc43aa875716422c342f787cf0f32232c44488a4876b0a4c59485ff007e00f4020876b16821ad43158a2314ae367c85c43b180b219f478888d50cba197c15d857d029229aa149cfbd0e5a00e2126c6311682093459e879d052509361d88b310c622d04273824c876318c45a08797052718bc590424d91622d12103c33b2555054e02c86b90d7623045468d59242a2bf415d86830bf227ac50a8945193627c4500820700c6) (ReplayFast.packedGroup 6 0x11d49b49054809b032c21793511f4630f4481848d080a22d45e48221168231240038baf116630fc42f83cb009a12b42508fc91f1e1e1462085a5063e08dc9a28be08b4b07ac1988385069a2a646c787f904ad128648188871195013640185ed0aaa240c0038baf116630fc5e481eb28ca2d14453912b0f3a06cc74684c307a601321e5d351100611e423b84a122562ce2065c8b517922d046248fa3187a001c5d788b3187e032c5a48be107a20f2c3ee888f08aa26cc2d28c40911f2d0462488b517922d241e880cb1f4630f447f822107963d0c0dc8997000e483c26082ff111e2d343bb8c4087972d0462488b517922d241e8822116a60f2c5a84b539682312445a8bc916920f447d18c3d019623fc110912b108e11e40d98c4109820bfc5a64b51800e22d40658b4118922f245a483d11f4630f447f8b3905fe2d346208785168d2d3645a8bc9000e2ebc5a48be1070a0cc47d18c3d019615544598eb7187d2ce6a3285e70bda2ce400c4b499f4630f4065855511fe001c5d788b3187e22d45e48221168231243488c0b24c21f745a4848108fe44ac00c85e710aa0caa5a4c8ff1e120fec1fe8299053e34e45a2823706fe06448958d6b00312d163c28847113d032e45a8bc9168231247d18c3d000e2ebc4598c3f188a48b4605890301961a461dd8d9b08ea1a449ce40cb9f4630f40038baf168231244598c3f116a2f24622922d181608842738c410fda278c0f58be1070a382406584551e1228648e0878b1d5e2ffc1fe85150a26070409b80189433240c0dd928e81972d0462488b51792001c5d788b3187e07ac62287ed13c62f841c28e09084610947d18c3d245a302c48184e718822b8c61680cb1726353c0dd83d30f1612fc6b984792995032e0f58f5b136a291c38c86f90195236e3f6830d2345088607f8b411166389c6218c491f4630f40038baf187e08846228555287a336c55288db1946302a46dc8b3187e2d046248007175e3e8c61e8221188a1554a1e8a451a1219ec6208eb51c322f8410483bb268919ee00385a58a3a1e1460e8d4f237515560038baf116630fc3b78757183a14746204221916630fc5a08c4907be001c5d78ae313c620b48a08221148a336c5238cf3154a29d467f8df71d223cb4a9e90f50af6109418185a50a9226344ff828d001e1552065c39d11561bec06543d1981622cc61f8007175e2b8c5f08df511b50d6e4198656800f22fc80380070cf62d14620878d06b60f44772435b86b6302c50c8b4518823124459841d058602846fa81871dfd28665a28c41116a2f24003867b0f9e3124161801517c228646054b45800e19ec62488b3187e2b8c2738c450f3e23fc3e788b517262f2406980151196302c1df801d17c10d6e45a8bc8800f001c7d18c3c800f22c41ad8b930f9e31144598c3f1892139c3f68c41000e0b0c48180a11bea061c525435b81fe22cc61f8ae301a619243228c1d187a3a844588c0b189200745f08efd058623fc1ad8c4096272aec5894a1995c6286400e4b41917e401a59fc5f51302086a59ec1b125ea044259aca510a912cce69f914c966345a400c4b15902a23924f9c289050e29a24cfc06713e51b4693287da8a17142c2ab436184260d822d6c3c92775149642887da8a17280432b449398361d8c619436196ae396c71c430f8ec22eaa09ccbd1239a2f4a001c759055a1bf44178139061e392c0018a5f14ba395c53a915a861f1d645588ab31cae29e48ad42ad8dfa20bc9d588e915622abc72b8a5d0e6616b476141398eb220bc09c830f1c96000c5308a5d154a29d44688cd310dd000e3ac8b15092606142fa89810bd6281432b882f1d8654fc0018aa3154a395c6bf8a791c3223044388361039a091410d400391a623440ab82ad0af6194c2b280030aa90c3e3ac8aaf1566356452e8a7911a23b0c437857b0da2176a09cc4930eb22c544178a0b142204e42f8899f11d23a9c9ad95e308ce2abc1228d5914ba0c3c46982ad2a7d124e3ac8b150dfa20bc4758a4b261a36242cb8ab1155e2acc2bd85ad1cae356452e8a791c32234ca9f887110de1b441568493048a149465b41398dfa27d42f881850d7e4c3409c850a962b1bf44178b31156637e440d82df162a54f2598c82f14f2295c43882d71c312cb64178a93151629e469a881b10e102460c38090964f2c9c00c4b29a3e641ba593c48109492c966358bd107122fa2591ce77164301b44684091812231aa58ec2e913452c663f587e90a912c56ae38a7496233ea45dd906717d92c365588aaf134a35644f58ff90e02234446a865d0cfa1094211857d0b0d2c2e33e85f4961332746194b05898601fc2014b038526315a57cc38302a226dc2244aed8cda152256bc5f10a910f1e1e38c5695a72b7c61d801d178d2b266f890aa819707ac5238d591b1e45f41a88587019619f255ccbb509ce2eca286d3510979081e2868a80800b0014103405980b22ee2555c059160929ae02c8a6a953f01647da4a2f800a0164517463980b218e253ec00500b245ba53dc00500b236f2534c059000a481a528c059000a403a12bc00504ad2756002805913a9293602c80051961236e02c800511b5243e0028059121d099602c800504c9290e0028059248528f6002805914f9280e0028059140508fe02c823e947301640028f48944701645644a1f80b2)) (q (ReplayFast.packedGroup 6 0xaec28d864115b6308c2c686f513a2269427c8331084d175e04986ad11d220a42fc868d0bae17645168aa324711766049851b0bf2190461186f5134a0cc407f45d78c822a1a2e9c09303a6001c35685f9022a00d4346872d116a174c42f85d715462a7469a89e50cba151c2ec806d27863cdc7bb81a511da0b9c47a85b10f7e17d44d28dc11471176648087850142211c80a87770fa6200c7e78ddf046a340488145d792021e144688b210fba02844238777113a4694780823503b61f5a2e9c6ad0d1a0abc856864115b6308414980a117550abe0c38b22825304a44b28656822b024c01a81151f46074e0098159007222d44329112822b04543208bdd16ae301a08ac68d155e356446a8641180e107407f403583a600d4049811511620aba1b0c5530009095e37a841d08462f6c5d48331070a07ac5038256855f00e400386ad119a1a3445988b529563f8c19882af0206029455c83850a3e139c417821306c239e4575813f11d238943fa87f3084a2ad42378471153e174c802451f95de2c0a157c8cd0c8a550a01ac8b303a61e2c08a80930d1a00d4157851f116a440c00985d70a2a144c2ec88e9155a20a43a390f7053e08d22ecc0931166045415788b52206004c0038aaf27d635640528b7b0c5a30c22ebceaf0e8a1d2c0ed882910a248a47408fdc855f22c40e9c1150126233434688b50c5a133208ac093119a1a343d188b301fe0d142eb8013000e17e415785d903a60f540288f73014224348f58b2107962a7400c8d3513ca062473991731fe612946d8811508a5176615780930bae004c00386ad11660054050851f81261a344668a40855f024c45988cd055e00541abc62d15010abe04985d70026001c35680ff068a22cc3d1868d03a60f5402883570bf20abc0118aad05424a24557851f1da2463a157c2af264253cc0548ac88baf056404980ff079a2abc01a8f770c5a2f7a0e9c0930d1a19fc7068645152a2a746ec8b90812722cc0e988cd23ea024c00381d318a2312c3f68ae7185e00d490a8293153a2ec469a91cd0142313a049c1d30026314462587ed006a024c8248aaf1ab222d42ec41d383a600e494e80351fbe03fc9f592b90bae30344148fba8baf074c62688b318961bd407f8c2f00724a740038e51006a3f7c57392b9181a4b7420e91991c1a439409f815908aa119c2328aa317c6418c4208ce7134a0f042eb85f5066e0de4a0184c70cf9074e01a8c2f1fbe074c003929d27de22d495c8bcb181a10748cc813f08aa118c4148be307823e0c6e741d3806a3f7c00988b502b22f2c1e68aaf03a622c695c93ea80ef22c403b47a5a3e22eaa32cc34107ca1a9447886bb0cad18562a9854d050e2bb22eec67d1321147667989a30cb237da13dcea10a3901de7f28077224e14ac67242038dea353203bc0770026080c45a94ba840726cc01c40938026278c2e14077a24e01dc0498ea11fc9024e61d9533012601dc63888b3000e30ec62f82031b6a319a101d1270f16353c7f2409380ee024c4818fe481270824893807707a622d45eb8bbd0126415c4598c5f2106319c80c86f504262fbc1bb934508aa42a40ac40778126001c61d8c71224e22cc62f8aff1832080c5588aaf1492395c3198ba100ee319c6da8a910412140413d8bbd116a535c5eb90af0c2a27e213dc7a3116a01441ea827b04ca177494440778126306461d8203156218cc5d0898720ae22cc45a8bd715c60b0c03b8bef0f4a4392571d127116a2f5c3c58c1920ae31c44598c5f15fe2ef4a6b89c3072e2fbc86b83c104122fda101cc19000e449c4598dd321d23b844768bef180a20a480c818708aa2ab43c588b51c464b4428982031bba307c09bc13707f92a6654182e70cad278e1618038936722cc053488f911e06a24a5c835041e3892053c0a1014d22fe4888548911f16ec4b948878bb6019c508437d86fa23a22d2cc85076900d601a85a51f4d21960508282806b3e9c00988b5006a0284881467b931e195a2f2c0cf01aa2bb22d2c8b3222515563a68f9889732a345458ff91966252a250cc15071e2faa1e8c5d5128906ae8358ee0822b01447aa8115035604021e5c5150bca150a0c4c1890322045a132c27b058a09f2114c753186108861de8f5483c318c4616404d8f422192003c00711663e8c61e804d13c61554622404d809a05640038baf116630fc45f8ae3200e31240f08c0b235222d45e481eb06660e5c13241e181fe07846228fa3187a088433d8c40844301340ac88bf03c2401c62484130666001c5d788b3187e07ac2468c450dea16945f083bb20fe30746838a450452268a0f0c85f116a01340038d50819720d40f0404d9f4630f40038baf116630fc5a08c49044222d45e480cb009a302c1e8922d188a23fc2aa92610fba0f2c240847f225600642f384b906550f2e0268c0b1f4630f45a08c49116630fc45a8bc9000e2ebc9168c450aaa49843ee88ff07a2032c60f822107962d14250807505323fcc6658af3198a212c8c644a1968231240268c0b0442001c5d788b3187e3e8c61e88b5179248b462288ff0aaa49843ee80cb07a20f2c5a2810d183a057ca938abf046e0ddc1e091ba87970b1ca7d845302be2afa026c0cb080a001c5d788b3187e22d45e481eb168231247d18c3d120610b40268c4513c61fb47048381073a0e145c98be1268a) (ReplayFast.packedGroup 6 0x3fc74588d510f6056420289031a9e28641a1823708f209cca6540159166017468588b3002e029c003868301fe0174466810d02ce03ec90a8a9d0c92005461390cf01420b0c0c38c2517ba39e437b83310a39005645980a7000e00d4324868301fe017447f80150f3e301c4658399077e113a07dc8b3014e001c34185f901fe01743f680fb1546285c4d586490c32309c38a80151072301a07dc8b30fda029c00380ff00ba22442ae801501f5059e08688b3002e029c00386830bf203fc02e8d130c32285c5518891242a2e343f68015173904364598017014e001c2fc80ff00ba074c06984e9021a4854551888b0dee1bd45cd80a11731043602e81d309d203fc06780d301aa00ac4598017014e001c34185f900da1fb43fc87f701422e742a48b99002a24543aa8b8d217a059a00bc0ff1166017401a827b050a001c2fc8683002e28b4551808919823a2c90a8b210fba1fb43fb882b11fe081c55091cb06620a6c5618b850a9207ac4b180d1019e45e448a854723a20432068c0d106a10a6e06980d11cca07ac14d40d1934e26bc4d18a1b0e1a186200bca49142e26ac0ad87a503d60abc069839d0c32005c1aa82b301a2108c4f042af83d6056c5c78d130ede406c30c8d0709c60cb2142c27b01fe017400981590666104c1428aa3149226ac1578ac3171e2e14689876f03d6406c68384e306a60cb63fc87f70df61792157c27b050a2a8c4d580ff00260564209833300ba152c14dc64917550a160098159007203fc45980352aba49a4ac787dd00da23fc3c28af084f722cc02e8d0a846f03fc74588d502b210140098690840f001c341805d1d16383457e8159080a1a448cf418f89d21dbc7bc416795462242086c0891a16472c19889a5134626844578ab1148a295c4de917f0f4a379472a8d2b0f2e398a02ec8b3006a01740ac81670a5623fc3ce88cb01fe09ec08683bf1f0e029c0039485233205b45c840a7814e00e20b3c0ff119a01740b38159079a0f5c55783570072081cad0416d9b7624ea0b3c03500ba3a842e1405d806a2334009816700ba3a840b680ff031e3a84481828509961e2c11b418f800e1a0c14d818f154623443f69452831f1a0c2fc8a171356056ca29818f0d6a2e445d68bdf03d603da0c7c293175a18cc5c2416d806a01747508903119a059c45a8013000e1a0c2fc8d4f014a1e2c7f1820715022ae4213851f046e4284273872715621e445758385042626dc1b580ed16190176466803502ce22d400980070d0617e40b687a3053621ec5518a9d135634d44f280ff031e0f540288357040e46f41578aad0cba12a42a38dc700ba1f4c196827e86af0b0c050818700f5063e0039485119a10740c78a8117220b0c5338bde831f1ad43198dd314b20b0c5c4416d806a23340b388b50026001c34185210d96063c7f1861706ae02940b6418f806a23340b388b50026001c341818f037a05b62688bd302da30520dec013000e1a0c2fc88cd10f62a7469a89e5037a1ad48978ee1055e197432f84551052151c08d87d307fa52740d141bd85622f1a0c7c035119a059c45a8013000e1a0c052887b153a34d40c781bd01fe0ac66188bad245a30220dec3c10f16233401a81670026001c34186b5225e3b84157845510524a4c6e780971015063e34185f910f62a8c50b815b153a34d446684cd08821ad4149839282db383420e8aa3135605b43198839186207ac5d6416d993e2e141588b9682cf004c29585ef11fe22d413d816d0dd21bc40de8ec128aa059c0c6918a82db14ac47f879d11960eec45a80130d9216d40c78c1f02da41021ddc5ef012e06f47b191e71f4109ee3ce85ef04f649441fa85c91f6508de1dd84750d220de41bb842f198a549c55f8236884f00d448180ff0026001c34185f9084e132e1dd84750d220de41bb842d085e331420182f11d11109ea05806d119a41c4a5543579c1a2a7469a8aa514f22ae41868cd51412315c9ec846708ca1d74a9b87290be221dc3f98ff082b700bc01586188127267c276403582b600d4049868d116a03fc1ab81590026001c35684270cfe1ab42fc868d119a383420e8aa3153a04fc50b8d3513ca23b41738a830cba197c8b984550b62046c60f85f10cae3fcc4f68965140201d408a81430c32049c32084cb0af20cdc27690530aad109e0ac8013000e17e41af848d12021a442028afd027e2a7469a89e511da0b9c32e865f02fa16c44ea435781fe056c42f803501261a341e690f1155e2a741ab89e501fe0ccc45988b505063cd44d182c313c6502c00387b10d5a197432f88f505ce1354092926b0dea1c042fa8aeb0cf90d5e45a85f90506278c7d1415b812600d40ad8159119a22d4459828305860d5a0adc093006a056c54e89e5119a22d445980ff084e0d7c34683df0026001c6b185f90d5a197432f854709f20abc47688e905ce05f44148833163627542468c1e89f3004c8b9800682b7358c07f90f102b2004c00388b30d1a235420288b510f62dec1dd8d9b08ea4e745ff8f1b198a056c25d807f0c8a146c7aa8b96884f1a345578d5913d60f3446a8159080a004c0038d630bf21ab432f887b02364e720e9cbc501a62e3a01ac8b3006904560588147024d00d601a8093022a074c00385d32786024c35685f9091a1a342eb8ab1155e35644f588d111aa197432f857d0292))) (q (q (ReplayFast.packedGroup 6 0x1cd63ac87348927124c7bb4013802642920dec013037922060098b2490ff004c462487b80262c42334c0130cd12196009940690c7004c58e42e980260ba202cc01300b1080600982009097004c870483b802640ba415c0131ee9199e0098666902b004c59543d980260f6211dc0130475200e0098b1e8a63004c29847d780264f7a3e7c01314751ebe00993788f57004ca1047a98026321a3d2c01329251e8e00994bc8f3f004c9d4479d802632d23cbc0132acd1e4600993b68f1b004ca34478b802649da135c01304d51e16009911a80af004c02b4777802636021eec01307b91d9e00989088e63004c5dd47278026314a38ac01315f51c360098c168db7004c63543db80260f6a348c01317d919fe0098c6e8cf7004c4834663802622f2322c01318e5188e0098c288c2f004c61c45d980262e7a2ebc01318c9174e0098c5c8b87004c3d745b180261eaa2d5c01318f515e60098c788abb1974331817f161d15368ff94be807300e43a2454b8f42236229fc11f0a910e36009935d17da0e3460b44b9951a1cb419884b91612281a29bc0131f1514ae2f4853e8a3f004c9da8c6a8a3b1cac45d8b12811f023c3ea451b8bd629c227cc339211113a63e389f30f89124e0188aae889f277c558814f093a35e4541888e857f048c1f741d983b20afa1c1c67b051902d62498bac808f0cc41c18dd3008e439472f8ab1155e188c0e889ab13d6197c32e80b502f6135433e8967022a113c09344e395a6302226fc097012a2c9a268cf3f00e9132e3948a98896b0ccc09189a5208512a6015802d06a905660ac8c02894f154c2a68aec890b37c43ec87d52156171c25b444f88360d3a1dfc873066e0efa220c21b039a003c70e40b99af20ce405c800b0ed5109e19b867c8847121411743f795b20fda1fac2e313a90f5e237923a87ab244465343d382f212721e6c467123d0f1e44f86db11410f0620e890f06621cc21dfc603140d0eee1dc8dce872721fc4408905102a363469f86a30372130437782fb0336173400c43858336122a1b5c9051e8a2cca12cc32704b10d5e1989156867717bc3c9889c81bf1d8441d86fd14de3ad48dc8f0b030a2752047c7d3053e0a6406f80190ac24c2c047407d91fa34fc7cb84bd037201f2196c8fd11ca1bbc0dc8caa85ef11dc7ea42f1864e0f0c25e42d58fee1592161c5e91af50ac685f85f112b10abe37a8a6f14990a6e1939190850b03b4439426da4aa0cec1b34173a4aa08720a3c63114f904a6203833313be27744d589c7069e0faca5882e102fe02c40a38128829b101c199839b15622abc55b89ab1afe271c4948e15069e23041f594b109322b4424b824f029a0b540b980b104d9078643b88710572160c2b24007800e0784623427b909e4bf212bc1f70f064b6a129c847114108de0cc9024846b0a7c00c40778ebe39c2025c6f5105e1da45588ab31492261c72b8a790e36097c548887709c2012c7814013802601da09ec4eb09ca291c4fc813d0bc9081e4d2869e83a7207c2d341bda012250a049c5f914fd00060068001012505de24b8177093d041e2f385ed120a1b4c21d8d49031a06e46ca810683471eec4238d7c805300a4016825e8313218c2d588d30be2107c2a4418783760ecc2158475097e24148bb4167864a3ec2086c54d0d02197207fc3cf1ec903ee1d785ed0bce3ce46b840a78bde33b48ee40a1864e0d0a04ecf41176901ee08a90e3066e049a02ec463121d00e60e58c92802722d40094035861644e2010c6b50525005e674912e802b01cc6fd401380ba233401a88b301fe005400b8d73004223fc05080390f0a232c1c083c100262d1c3a38745013a1f7410482f705e237a45ff84dd11a61f6c5519093135626dc0d183fb1c82056495783671675004e01a8015004223fc01c878511960f0402e88b3002e35cc05080ff1052211c03d806d155e35641e6921502b2004c003409d8e8e1d1411a80231bd100e601a805d1166005400b8d730042028447f885f01fe233401c80070d0602741e088cb014a03ec053912b0132179c0858f43036e04640b586f282171f5495e88a2814f02943648019014e06dc4258f4328da42cc3ea40fb9bca01b459084a71546395c78e84e9286d029e08c85370de23b040b59426814b06c407c8116814323fc6a781bb07a6045c05080a51ce606642618899259502961e981bb11fe2cc4a6540a183760f4c08b8a2711fe025c2f394cb25961bcc2e285c9021605ac26f925b2805027634185f91bca23341e384b508821bd42748257217a3b62010c021002a029402e80171ae600d407f88b307ae06f4a65890303760f4c73981891609008604e8015014a017400b8d73006a22cc1e085c3037a4d1423a8a19144e08c42178020813b0054052801701fe22cc02e88cd006a00e43d48ab9219e001c6a78683013a325c54e8c571a6a42841584017806a005407f88b300ba233405387cf000e02942fc8683002e1fb490a8aa30142433c27487670c5e2c2485e40a1806a22cc0538007002a1f3c05280170fda485454e8d350f1a353c1ab4017802a00d43e780a51166029c00380ff002e03ec62b80a105861e340c38c5917ca353c1298c0e81f703ec90a4017802a00d43e780a51166029c003806d0142315c00b80fb953a34d48508c30802f22cc05380070d06005401a87cf014a) (ReplayFast.packedGroup 6 0x2ce400c888520c21bba0b3c1430aba15e4521890500da0aac3ee877d21b606cc598816700e92cc652185790aba01b43be87dd21b606cc48283d50d061b6c3f185f90d2217b445d933110f60cc421280d5069e269c37889e513461aac7894b258aba15e4482806d0db61c543ee882900261df486d889f113a05c419285ed122201d40a18b1894870f5439886830db61f8c34887150e1a290c99844a7894e45e21eac3d50c2d2bee3ca8905064e06cc6d38fb087ab157403686db0af21ad41ea86b50d0617e434888bb13360cc431985d90c0219743dc858108aa28d43d7460193d618021eac68300da17e436d86910f661ed445d865d1336430c51642ab964a1914298871305560ba40ac86910af21b6c3ee8aab16621df486d83d50f662bec6534b1f955e00c499843d582e21c5445789a513962ac458f846907e60fac0a483d516312cc655581590d2211a436d82e9295a175a595cad10e612c9e1c385d889bb13748734b25855615e4389890505d2056434886db0fba2c942e9884b08d22c9c2b788e5080a2aac45789cb07d63bbc3db811b0b021aac3394b2788d217e44d28ab1115e272c3f387e50e2a2c7c1f983eb0292048c1ea8548964b23349994b1f934a2ac43db8ca68e27286c2ae93328a0b1c142f2445793922ac458f42ab964621fc4cd869102b21c3422b86db055614c432287090062277455782b98c8a1c34348871502a246e44d583c0855705643868b231336101c43f869108ae0ba436d88cd055622dc99a884b0fca1f9c28282b903ca0a2c6918e6e8a0b266c0ac8aab0d890ae60ac899b080e115c38a80d50bca152481885fb12c6272427c90b10f450aae46681590e1a2c8c4cd840710fe1a4422b82e90db61c542fc82ab0bae1bf40498863096a1b144d28fa514a6269c06a89c90432085c73783eb05721edc99a87e50e2617942a487330a0a17c2155cb25047a17e40ac870d1646266c203887f0d22115c17486db0e2a1cb45938fc7204626947d28aaf134e272473783eb05720aac3f28b1e964f22dc4254b259646266c45b87310bf2056438684070d22174c4258624964722ec45c8530963f0fb41f58123023e1edc144854911e21ae42f84b1da08e19ca578c455098212f40dd83da953719dc33985911535058e00c816303822bc2589cae30e4d2c468a2870c961f1e548eb889f05f63d62586c32310252c1639885d70d22084c0098e25160722ec43d4afb955e00c44644af9850245621c1c2df07052bce48e91b895e303842014aed953e0562568c74f0efa2b42575c5470cdd2b9e4f29118815f11d41fd9345258e12f478b80ae95c718b430b4adb880241bc0ec4ad19d6a175a564c09503b20332562d4830d2102c62fc89a5145a2ac432e86550f6a02c4093817d11e12b0e1ee8376957304ec1fe4a6591f62992556c39d0bb12aae2fb8616954319043114a9f86662a5645c899a87e30fc41f5811f0efd1ef61f887bd0cc929c617492c48c6f19bc31b80068157266c348887f015529664cd87a90f0a47243984a3987d60fcc5118a38948310141f74661907a20fc3da86611477048c08f8ad69473048c32b42bf8f6e0afc488491993d624642a9865c923327ac5038655067e2462513cc37186a1f8461d4a1b8db619fc3ef85d2943330d43ef8c308abb1b6c3f0867e867b27ac6788a7f067a129c2ae496d8d0617e46ac89eb247114ce1a283a10a6600c45d044098bf2436457e438b88121a441c587308d930f3c2628169022509ee6ca827a8d8b0ccc89a46c384622fda2c1c8710b0621da09ec1b70d2e1baa030c0510a7a25b42f485e304ea4d3425b402f805e04f202fc06100bd1576456855c83471df40d141a188ea2862074c1a101d1023e931808e80071f84001432f89fe0cba353c06f1d59194632886c88ceb1944353401f8ca2007a0a0c651028115c63288570800f19d400346738ce6001a070c0e1000d15a62b480068cd719ac003412f825e001a09ac135000d04ee09d80068ac7158c003469d8d3a001a34dc6c5000d1a6636180068d2f1a6c003456f8d32001a2b6c697000d159e2b680068abf157c003423f8ade001a0f3c567000d017e02f823e805300a40f3494b88c62be21abc38906ad068e3ff81a283c300b40f044b188de252a04fc4b1013d28661dc917693df00bc4f74a09905a394a35bc68315890a16077828481d31adc07449fd920a3bca01ec787007927ce0388c8288330e6c20c49e387723b5a4f0ce7d0ba527466c58714821b17e408645e580561792066cfdd019901361d9804c865f231c19749b3805a27f24d7c8fd2211267e01789e0931700b44c54991a8de185a4acc47b19e90eee79c83ba87971e1c1e541cf8f1e073a4a1c02d155524561d79432921f213466f46d78c0e1b5a279c78109e50d6647e8358921b1e6c7554909878636ca2efc7810bbd0c5e03983168943128433f42a7854e185a483c1d70d21020e15c808292073db43484901966e185a47fd1170e1914ce299815891eb433432248d996da174a465cc89133514b626c852c918b3e4c39848bd89e225b245ac74d2409226602880a5113122ce42791c8913308ac0288898860301443c78300916320a43e9466f8cde001a338c671000d22663c78d57060251dc73d46778cee001a180c22b060209948d58ef491172f5c322839b1831)) (q (ReplayFast.packedGroup 6 0x22e44cd847b063e2af42ec80d3120a10142188d3f02b217b412e84fb0d8902a645b8b3b0af200cc36d87dd0162175c41b80330fba15e448282591e721b6c32280b10bae1bf40ed8019063e2af445385ef01f61b5436e8623133602a49e481590e6200c452985190c2d09662f385cd1139076e4828097012a46b419d89e3102902c686d8f6f0f3902a62bc890500661f7423a8a650a6202a40ed8ab9273a0fec09a825900ea0c941488b3900321734058425988ea076c1fd8ab9120a17b415580190d32157c33741db88ea4d440ed8403239e17b4482837906fe12b4257825d054a1bba0b3c90504b102a63ee8a65006614c42bc8167120a02a42148795064e25648eb425d863e0be445140a9a6a224142ec861701520c7c6d3879304b902a69a885ed120a0b5c37781b3096602a216bd35108ea241415284ad1b36368c0cc877d21b50a962f68da7114641843be885c83b74d442f6842d08ea241415582a503b60bcc1bf84af01fa066437742ab863e0bd445141678af200cc3ee8a650a6211d42ec939d07f6059c192831f054a3c5c8e7837e82cf11d448284c1037206cc00f816684bb18f4311416788ea241426081b3037202a40b3889f0f2609720b3c09924520bd41bf83ff0282562a054c905167200642e08f28806702a445d803281a315b434b8d1701a102c62e3866e80bb0bdc25f403380ba15e41558033015222dc322855d120a2c9434886db0fba266c19882d7016215b434b935100ea0c94068874f0efa1e542eb873104262bc44dc40d1920a3d8445382f71f0102c6348899b006601742bc82ab015222dc32286db0aba1f74058845501a2059c2ec8a67135a295c0e283a921b6175c37e8aab05d90ea63ca8b2a838b04ec34d867282cf24140dd80f702ce006434d8ab90dde17b49a841678376241418f89171a1903de2f386990ddd03460198691016211c42378455133601742bc82ab015222dc322855d120a1b6c38a87dd080a109458c85f10b4603440dd899701cf2ae400c40d1920a034400c8afb03660f6c25f40d1863e12f41ed91eb161d02c63ee8579055601740548033116e19142ae82d70d22266c1988b250db61fac38a80b102ce101421288eb1c4a2c6455889b71cae40c41b480e501a2176407b80e7038a19b2068c9050d221b6c0dd80a10e622c1456890db02761a6c06842d793362414348887b070e1e5419385d91ec20bdc51a4167866222dc32287e90fd61f74058834f02ce2aac198913c82cf1c0c28240b187be1c544d689a714c234d465988f106ce0da435580e50162268c37e85d70efa436c09d81b301a311e40ce40b1915217f42fd866f0a8e1f2c7e981cd0bb902a602e8033055615e43ee8531143615bc532405d8db600cc34885790fba1c343d78b23133621fc198805d0a62174c4258a1b0ade1f7c3f287e711f2239420280a9016240a2054c3310d961c542a4856512e2266406887cd134a281c4d189df136a269c1b380a906d1034619881e51cde02c64d38aab134501763488b2310fe1ebc36d87092666266c198870d0e2a1fac3f487ab02a2017400e89ab2062454c06a89488067059c0199333143500ce1d4870d0556059c32285f90db61a442bc86cb0e2a217c45b88b90ba6212c3d7899b10fe1f943f38331140e268c4da89dd134e499c70f90290aca25c44cc8033080a02a6533817505ad00ce3d786911172266c38685f90662281c4da8e1f13ce27a44d189a7148a21fc45b85d311f20f7c38a87dd11ca19e476f831101a21cc4058853503be02a43118d0700661d3c44f40b18e2a1a4438685d3133621fc2fc8331140e26d44d189a713ce27a406887310fca1f9c814854912b6258c933820914260f6431188030f2e1864081862f019e02c435d80f281a31f943f38331205215244b185f903d64cfc06882b3094d0c4615e831921550b5e312849505ae0c421d4c2ab02ce19142fc86910af21f7421888fd116e22e447285d31096286c4cd86791dbe0cc419289a31426269c1d481bb0bb2034c31a80f687530cc44cb84c1167211544148581067b1ad430b41ad91fa10c44728edf064a06b44538f6107521b8c107c9970031059e2fc82ab07be1a442bc86db0e2a1f74036855d0fd61a0c1ea8731148624140b38b1912c614ac10781b90366436c2eb8213067a294c70c8d830ec6140431185ef114e14ec19286b2841f1b6c34882ab07be17e4036855d0fd61a0c1ea873102ce1c5458c89630a56290c2bc87dd0b2a436c0b8820f13d6185c35a865f0cba049c3dc8fec84bb1924311420f930a14dc52185790aba1b6c34882ab07be17e403687eb0d060f5439881670e2a2c644b1852b0fba2c942ca90db02e21cb44a88a29126224143f187e10a4217bc5818779114e0bfc44285d9009e383c12e86170d56083c53486010cb9221631986168b2b1b6c34883df0bf21a0c398852b120a1c542eb859504260cf49a88a53132e38643b186230676351442e452b8e2a1df456885d7067a294a0b3ca430aba15e41ea806d119a0aac3ee814302ce221403a852b0b2a2cee3c985368b2b17b448288a7113a0c7c8d680190b9a172c2ca853b0c464b2c59bc6490bb114ae2f68905036606ec02988150f2613d419d88a70a560c7c2e58018910b050c4828073064a19d444281bb102a2cc62f78e94910b24146868fb123ae) (ReplayFast.packedGroup 6 0x228c2f681d9a69a07620b2c0e9006615e429880130fba012447c88e50ba6175c05486db0212200c0c688b9044e1f74084862311f2059447281d9269a10e43eb85ed06ee0ef469341d993361bf40ac83332a16185a0c6c8f90ba6175c38687310b6200549a6844702b224dc4cd410991f217bc9cb818d0a6a228c17c8108831b23e42f79397063a0bac084c5ef11f222e41bf837707ba042437941658eae1d543988623063a14d2074c0a902ca14c407482c903fa1cc43be88bb13361e1416280730fba15e4019818d012a076404b81df046e191402482fd09ba0b2c25b82e70cdd0b2e3be86450e1a0b2c1e342fd82ca14c4074877d0fba15e401980a9031a02540ec82370c8a1c341658c7e85cf1a2c0ac42c981d21f742bc803301520594298877d031a02540ec82370c8a1c3416482cb9052025c3849331096e0b9a0c6c84f23924b4400c85e7228e2282074c1650a621df405480330fba1cac07482cb00e60632074c1650a621f7432280a911761eac4cd877d0e561c3404b8ec705fa31fc52c852d01d222840ac82ff08ba00c44ee849685fb059405488290fba14c43be872b012e3b1c45d899b0c8a1c3407482e782b209e6018831481d3025c0b282370c8a01242da866f01d2185a11bc1650a621df43228049015200cc2bc87dd04f222ec395844b183e0b2c04b809509020b9c11b8e43094a185c074813a846f14b43a1823706fd0b9e3be91c918fe53ec29688a085971df44278c7f25a23774367427982ca14c401982cb04f2213c164d1c925fa22ec3834279806602a40b28531059602540ec88bb04f103a634180e884f3025c22584530fae484a0c6c77d109e472463f92d11bba526428b93728317006442790d482cb2aac02487dd0af223e447280330e5a02a40b28437059611141638159116e266c2e9884b03161cc43c585350f1209dc13c83bd00a9062e8d9870c82cb1f74024857911f202a447280d70db600cc20288cd031617bc2f6862300ea4d34223816502d205644cd8333031a0b24398878505cd0b261b88ef517f647220c6c99b066617bc31188cd031a0b241bd82fd06e30ef440a42fd8702266c311873105cf44fc99a42c986e2044c59b418d86fe0de411583dd1ae604420c5c7dd009215e447c80330316228c453884f0e7e4454377819b24f5062e3ee8579015223e402488e501ae00cc164831d0032062c0cd81991931062e377818b031a3262164c7dd0af202a447c941b052b1e1c29b40d78132179c42688a3113a0b1c3c48328809315e43ee80d7009223e414a890f0a6d0a562bc80d70092175c36d856f01521c3433c8edf0d42004c19e86fd0bf20aa447c88cd0bce168c38a87dd07e20afc0ac88b7269a22e499a899b0fca0cdc19a829511e21154232846707fa01641c1811b0aa633bc5318654852b1bf42fc82a90e2a2ac45578a1713d60a5432e82bd0aa6228c2f285cb0c3227e4270880305921cc215fc5f908ba23c455789eb021a246214ac5f90e2a27ac48c865502b2046c20040498af2035c2f380a900661f7429880490443026404b884d0efa4d3c63f88c71142145c1ec8328809315e405480d70a62004c14a86e50a6e1b6c2eb86fd002619143f487eb015214c42bc80d70bce168c33c870d00661b2c38a879310760a4450b82bf1176266c3d5882b20ee11542338db10092119448f822100d718cc2ec40498b46026438687150fba1cc402494fb123e17c445085f71632172c06a806b0a750afe33c85a30bf2269445d86450e1a56bc4cd87ab1c1a0cdc19a882b20ee2a9435d846514c20e0c02c85530f950a5632285e7013219e43ee883b0c2e18bc31187931ec20a541f484fc852b19e416b8bf929f611541f4907685232a8c5588af281d31b6c054870d006603a4322422f9cb224e20c8c07300de19d206bc0d7116e191438486170cf202a438680330af21b6c074856d05ae06447069330832300cc054870d0db6191407481910d7a1afc2fb8aa3153a285c117815910761ecc81188c8845f17dc38a87dd0fae3fcc09d801905a60a442f884b716320b2c8f9899b01aa186431784e11c22188a0c8c64525ba05643eb8ff3027600641488319096e10144158829002608cc17e40e98bee1c5435a92dd02b21f5c074840508422c640c88aaf13d6273c32f419185ce29ea074c6b509fa23545738a9c81af185c2fb867901521c342bc86db0e2a14c42e9884b0ade3b7c3f287e70d6a0fc40c8815908ba24641998341067e2abc47887b7107e20f43308a2d1462285c4e580d707de0afc29f40d78bee102c5118587133e195c4ab861901d2035a0c8c6db0fce1f94054870d00661c543eb843711723fcc1fd899b02360a541488337066a195400c8a2d045e064450b89ab098e0de42f283810c6a116a1f8c9a5145a197c32e811b0f6a160422a845d1fe605621f4c70916210f666f682c50e550f564ec8f3887530ee43ce42d78ada1a5c03a42ab8a86172c90442a58d5e0154a3b91d684bb06cc42740a98c2e02a42bc879d120a06ec6a580b18c5e188a054c57900661b6c38a87dd015214c42e9884b0fca1f9c45c899b0c2e17dc0ed84050862056419991f9115e26944f489cb0162097400c8f6f258217641c080d30d89097635585a30d320fc422b83e90f79076e48288e51dbe1b6436a8ced064a173479c84c08163))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ce0b883310fba115417b81590062104c93493b11e9a2abc7878aa31bf235e485f89ab0db616ec32b90a312d2263c0a183090c2e0d4c35a901e816f0c84167834280df0b2c0fb887b10fe0e04037813313360e1c2ec82c50c4622dc36587dd0c8a19ec3468e2d153a34d405b90a3036a0be44768f7708aa056421784be85f31aac35685671eaa05ac33742c5858a01ba173c4550dae19ba162c5210d963f7a099c64300df0e0443f887b03ee01bc1c48bcb118606ec0998881214609c49a942738ace19ba138c0510f36178c7aa8fa11e5d04ce0fb806f071221fc5e588b717ae230c0dd82cb165e1ec493a8133058a230c43d887f121a4d4a037c2cb03ee21ec43f83810cfe266c39383870bb206ec037881921461914440809104e2175c0998273058b01d4a4785e10dd509ce37e87dd00e60c841648a4b0b2e19e43418aea84e30b2c851809111022064322887f03ee266c1c385d903760cc433f87dd10f60e043c1827300e60c8444b82c9041223ac5258ab1155e26dc6ac836f1e5a10940fb899b0e2a1a4c138861684e7428c44088190c8a0b2c43f81f713360e1c2ec81bb0cfe01d4a4785e102661baa138c5f7066203b41b188eb15622abc8188d5919e219b4133d01d0a9103fe35a80fe82671aac34c80ff8d063c9a037c72710fe07dc4cd83870bb206ec165867f012e1f7443d838100e201bc07f88b71046185c90682ff00a209cc13386230266175c417875b10e229cc69a90a104b503fe0fb899b070e176443d887f04e223f422180fe84e30e0443f81f700e2266c1c385d903760b240378143059619fc38a87dd10f608f424688230c8a09c43a7879b23be188c2eb882f11d62ac45578ab31cae356453c901d10e221bc2ea894504321ce4281861684e30e0443f81f700e2266c1c385d903760b240a18715013221ec11e848d0c2e09c41ba85d70c461d6c417850311d62ac45578ab31cae356453c8739203a21c4437821907a109c606388510c2e21fc0fb899b070e17640dd809710f60e049068051058a2abc8978270858b214443f81f713360e1c2ec81bb10f635644688679058a1baa165c7dd03ee21ec43f8381064e1e54407881f10220b2c173899b0e4e0e1c4fe85d885cf21ec43f832703ee0e04461838913fa2f2a165c87b10fe0c9c0fb8ae311860e245eb887f036a07dc1c08bc705962abc6ac8e2c8597365c6a9845517824d4425d42c988aa11a425d935102b10b162de832e84e300e456a82d70cdd09a63f9856484b70b5c125c56704931a64337423783ce19ba113c9051a7e110c2188d8d23d217b4a6e939721be0daa111c6ab1f09045e08b8fe70dd908362b387d283ef2404318869083bb23f476f86f2838704d400341659f72392a078c75d0eb21cc2074c39f118902de36d867f0c8a2194793400180021c4a059c6b5057d01262b7866e80670e8c1ce870d087e266a006c0850dfa16cc2d78d3b1b061f2c7e981cd081a117410d83a30492125a000c6170af200cc05480e902ca22dc322800d0d561b6c3f487eb0e12175c3868715002608dc7858aaf1ab218bc0458951000228a4311885f0e621dec69d850113821e72000c6170bae18bc31187930bde1c24386835f0e2a07dc02485010c660002024c23d1e162ac431786230e1a2abc6ac808b135617dc68e87e90fd61c241af87150a86014c08180010a0e22ec4cd87ab0f0a0cd42f2833713660d52000cf0b155e35640458b1912b62ac4510862f0bee34743158001016e119c078400d81d21b6c2bc8033015201240b288b70e1a0d7c00981dd0e62185c32287e90fd6175c37e8715046e003428c8622801b191439881f702b2185c3f487eb0e12175c37e87150a4217bc3c9800d0a02141c284853b052213842788a170f9e02cc8dc8aaf1ab2022c4a88957038619f419b9330838717dc0e1800b066a063434191008167056432287e90fd61c542328467123a17c454e8b191a6a02cc77081c30319003638a85d70c8a1fac3f48617046e17dc37e8d830422083411182910f9e0004233800d044d088e38a86450fd61fa411b8d83041a17dc35e82231a3a02dc1138000846f295c72b8ab3237e0a42113c46708ca17dc32287eb0dfa1c540598b19129e17c4336841d237e1af42a78aaf027e18444a940b388ce191434a8421011613f44158aa50d7a298433783830e4900362fb87e90fd6003405b80b304460a442f88a1713da2c6427686950c31088e8df86bd062500063f487eb23724c345588aaf156e285c72b8d591252360c04582490496083458c9193092e253c46780b3000218620fbc6170bae1bf438a840d08ba3a645588aaf156e395c6ac89290f9e022c1a0833f163219b48b385071b060924125849683bb191438681dd044e05620eec61711761eac2cd8673027619bc0ee818d0ad21f5c12d41dd844607dc0ee83f90759089e3848b1f1d310636070867282cb012405485790fba14c447c88e502ca02640c685cd03b214da0c6c5e711f21ba20b2c531117203a43ee8579015214c447c804911ca059442e818d03b317bc451889d058e1e84194418d81d200cc2bc853102ca217400c80130fba012447c86db0ba623942eb80a90c46200c3aa818d044e07642f68edd113a1204138826906ed089e3ee857901d214c402488f911ca174c2eb86230eaa059442e80130db6) (ReplayFast.packedGroup 6 0xb2c037839f0c8a19fc1bc899b0e2a06940fb887b047a21fc1c0821711b21fb4468861710ca2a7435a86bd0d7e06ec7cf8d351eaa039491f80c90cae17d44c0896511a22a8c4db89ab142e2a7419885f7255218643cc90330e2224fc7db8353029204aa10bc2cb073e0de4037805d034a07dc43d887f0702085c0a18864842f1c24322867f0a42266c38a83810bae20bc3908159042e21941b190a10c2d085e1988ab1155e395c6ac901d011232f446a85490b0e0d2c4fa89f107462dc445487cd042e1cea1d1ca17134a3d4430c42cb80de0e7c322867f034a21ec1bc805103ee21fc1c086170af206ec7cf920d032e0664165867915c21bac2f483a311b21e943f6878f013e357c03a82fd155e1a0c7bb817f02b10e8e1bc81a500de0e7c322867f13361c5402e81f710f621fc1c081430bae17dc34188dd06c60562165c379034a15e443d8051070221fc0dd920d00de0e7c322867f133601740fb82cb0fda174c0a185d7278a20bc39088e902b22abc4b68362859715e40378617073e191433f837903ee266c198805d034a21ec43f838111a239e454e8829105e34d42eb8f770286056446c82cb063505960fb806f13360cc4440884b02c90e7e0d2887b06f221fc02e8579059b23f416691e91af617a469f401b841a079c98880070cde065400d438985320dcc17b866b16fd0e1e18d915510a2039e17b80e686f718142bb867c86f301bc29b43758d2a15921b8d23f11d22254475436f844a4cea1b5c00b024d0c86190842d053241121b1c1bb065e0bdc1ad842d1abd0d6e0dd82d706aa079c9a8817f00e90d56ab7801906871a6c337432f8ace1a9c12d4329810a1b0218dd15524c61f4c2b3823f03ce0bdc00c8315a6a204da17cc83506b50836428820c835f06bc3e942e780a239cc90641438376050a166c8fd068623941908ede84ef1f4c42a81af83ce01d20afc13b2256023a05bc8fd0ade239202ec1a510f621fc1c0805d02be0c9c0d79353016d040638b871f0df60adc4c540b7816e1c9c43f887b034a057c1c0805d064e06bc55040b790fe21ec0d2815f0702017419391910c0e241405b8a350376245c98186f300ea066c2f3888d0d92365413b8101264106be02887a116ba0b3413f41a583ee230c593899a82bf06bc037862305ce01740d7887b10fe198c0dd815f03490b9e320872682bf20340af42cf81de03b402c42cb8d6a17fc3d886450cfe234473c92a9220a2a74414883510661be42a38d3516363ba42ba850a859310d435241af90f60144037805d10fe0e042bc82c5035e1e92162c1bb11fa237c08b41a58376069440e42578662281c4d189a11a3629d45578a4514c221c47258ca70e32215c3e38df71036079450141b58c5a1c9a0d7c05103763e7c9068e73033206bc3038d5f275906be3c786ed0dd6027c2f48d5f104d069647e80b7104216640ee406f80de07da0bfc135210a05bc06c823f000d057e76f88fd03ba27cc2cc8074828701447aa87a704ae030428988bc80bb07dc02e806f8712255202ec06f03ee21ec43f838113360cc41c385d900ba0c9c407881f10221ffc32281b5059222042ec87150fba050c17b81590062104c93493b11e9a2abc7878aa302fe0a2c14488eb1af2195c3e087fb1349050e0da83270fba12ec51a840502672194787405d83ee266c1c385d9066201bc3ee887b10fe0e0433f88b70c8a04cc393867b00ba06bc0da801921460c6c4408091034a057c54e8d351e6e392c0a186ab14da1b5c2c9866e82bf1914469879f080a0bdc25e405d916e04cc33d8645133601bc3ee887f0702057c5578d590062234c0ac840500b9057e45b81330cf61c9c322867f03ee266c198806f0fba21ec43f83811e6e057c18d801902861b5c25f82c508d2056421793512146164c44080911c96069435582e6858b1c9c6fc88ed0db61aac35682c52145050e3ee845505ee37e447688eb1af2056436d86ad106a16ec32b841324d24ec47a690a312d2263c5518309028626ac84b415f8e4e13142618607059e115417b88ed08a21aac356815f0ce504ce45b86450cfe07dc4cd83870bb201bc3ee887b10fe0e040dd813300320c6c17c8aaf062a12ec22a82ca862b0e0443f87dd133622dc32281f7070e17640dd806f0266006443d831b05f22abc33f831502b211a41654315916e1f743228607070221fc4cd81f7070e17640dd806f0266006443d831b05f22abc33f842f26a2428c2cc831511010be66ac803111a60564202847709750b2e4758829105e13fc2eb413383ee266c1c385d910fe06ec45b86450cfe0cc403787dd10f608f40b88133059610144698aa3153a26dc69a82f9100e428c9a8815f02b211a47a688ed217e40346bc86ab0bea06744c080e515b20dba17cc8b70fba1914165840511a62a7469a82cf0c0e07dc4cd83870bb221fc0dd867f1102208c725859924550b2e43f887b03ee01bc4cd83870bb219fc45b8645026606ec3ee83811abe0b2c85180751102523c2cc8315155e356417c879e862b48ac72542cb90fe07dc4cd806f0cfe22dc32281330fba0bf455786170596329c77083139572056217ec99b1ab200c40ac82f9a42a2ae2165c14302e21c5441a88330cae0b2c5578d590062407446881590aca1a1c55c42cb8c2e0b2c2348ce102b10b2e476912f0d561a5c162c12f0ce5)) (q (ReplayFast.packedGroup 6 0xb763188c8d07362f1a12bc82f2b821d9441a8833105e20a408e85f915060be404389830c622b7c5e39591191a2a345458a471b1e148c6598257175a07ac15987991c6a1a9212bc23d1b4a08749338bde83e71a6400c41e583ca0f4436588b904ae1c34048884b0c2e266c0ac8e990bee07ca12bc257213a1d949b14257a6c623fc9fd909d0a421f7c12b839b12a90ab619f83411169095e41688c11d4e2d2c6978a8d151616a42bf85db14ba34d45058df705ba27fc264423b89ca20fc58542398bca0d420f2c3d10d9622e40f28239143230da11cc8b90d960f440f28631000107961ef852103ca502c2d582390e2a1c3436d867f0122174c30b85d71336282415685f704762ac45578ab314920bf453c8e2b141e331a11dc6db0bee19fc04882570bae0ab438a8ee1159a32ec32b80870bea28044c182fd14a608ec59f844119ce297a17eca47140e3de427283a2847316ac11c8631181230d461b8c3118662f1c156959126460bf46c48ea7165a17e41e641e587be079438686db0cfe174c425861713362824398843f156237e41f887ae887f17dc4d283310d220c0403543f186021e7217eca8d15262a2c5238a5d0a4629e469a885705f907963188c35186e30c481a8bc70eca07921f3ca0b07cd0fbe37c86fb02b234d46598ee7197617d4167898120663eda08ec56f07e20fbc34d86991d9e047400c8439026a41ba21ac13500e90fbe429885108160fba213cabf0031102e34d801887f3221c43b43f18ade0fbc767804887df214c42883ed803204ec33943e98d9629f21f3ca1f0bb624f443c422d91722f1a0d7c22d071e06ba116cee717bd06be318822c823b32ac0d741059446041408e83ec809315bc02481e7047e4d3403a818d026a42120f6c51b10890796ac888c11c8e2a345498a8b03da079452e8a791a6a0bf21eec185123d0f6600285f487a350bc29b42fd9c9637e44169231030a0bf21d3cc7501863eb2168cc0f18b2316c1688be487470cd4213439f88b22c021c3c6f90aa90de60f3815f000d0b2e35a8c0917ea40d4203845d2046196c1654353978e1ad43d6434b91fe0e9c9014301877a0c020d5c481033904e60d58bc6822304e45e340e581ca06c40884313a81e4c0217ec38319fd0bd61a083e519de154c2a88b0a85e7117460042e7969e149216ec2dd182630248e68c1485bb0b7461a8c37245e2fd216ec6b5225e43a4a8b91cd180109262b4824885a3118c6fc42bf8716321438642bd84620bca14ac8ad07ce197a0e6c7b100021c543e286150f8d06b62fc87b100021c544d089a50b022984516846d0f8e13a4342853882831a445388158819b1aaca2540b388ba23c415f8aaf050e2974a9f401f85a2175c14a80cd0f6222dc425801f02b23b7c40b82a90ade19e447c88a7113a0c94414870d0e2a02cc30b40cd8bde14da00fc2d10bae15bc2fc8edf102e1a8c350867911f21ec4000934d116e22e42e9884b13360af402e8691066226945038a2d14be26d400f8829015a227c0d68310815b1d3c3c485f30e61007e3d880010f8a1f1c2a885530502033420083fb0236050400f84550cbe02b41b386bb039a0b7402c42bd9dbe205c47c86a1269a175c29b87870bde243c45382bd096d0b4676f8817055223e429b85ef17f21cc41688aed116e174c3ab88370dfa1ec4000871507be22e44cd8335066e37545228d0919e645ec69d87c52a7e0a3426785dc85a314dc76f881711f217bc5fc87310dfa15bc2fc87b10002268c52288b71172174c6ea899a8067175c019862305ce2cda0efc6230ba61d543d880010dfa200c68d40338bae0b9c2ec87b10002077c0198d8d072606e4053403386b21cc447c843f11ca299445b8033133610140ac91c70ba5077e2eb82e706b2014c39885ef11f220dc3d880010dfa1c542b78edf23d233b43518325102e46b42fc88a7116e1d3c2e982fd10ba0b4c17d82f505a2077c6828a451a6a342467989a31a7642643e2953f0ea2133c32c908702b10bf62e985f9106e1ec400086fd0e2a168c2e5853d09c237ac7bc8d1b098e05045228d351a1233cc8bd8eb5213254fc348865915120562173c8f9106e1bf41738d3f01421cc41898623007e17bc76f82fd064a205c3a788a6862723e437e82e71a7e028439881bb106e1d8c17e88e50de6203c44985e70ba622e46df8ac513350bf60dd856f135e17e41dc83c50d2239844cd42e783761a8448b42cb92c20fb45fa40fd88ea08c41bb837f077203f2113c5e71f1e34041508ccd085e171480586ee842f008c7c78d0100e215c20fbc56d05ae10ec1928805029613120d2c6831e3d039e572885905ea456204fc42b070d01be8aa80e680bb15e4037887f013e21ec02e86af0a6d05a611f87d282cb089c51a4149806232b204fc06f034a21ec1bc839f02d21e9430b878f0292212c00088810c8a19fc02881f713360cc443f8381155603fc8088165134a4aa439386ab154619e40dd82e70dda1e7c906809f157105a60378149000222041cf86450cfe069443d837900a207dc43f83810f3605a47938e4b0d1a2abc3938d59037631a43cf920d26a211e417e41698f362434028899b0e2a185c43280ff0bee06ec63481431eaa483403a85d71ce605a446e83128293052433c82cb0d5601bc0d2887b06f221fc30b88650d6a3e7c9e986728293) (ReplayFast.packedGroup 6 0x2a2c69a8b6906261ad435c8adf17be30cc2fc84630971047601487a10bde23e42b7810529ce1ba434c8019063a36a4452934d1eb1018645c942f005205d408e81d100c218c40f2c991186107463c385ef11f215bc1028ddf00321a6c57086ef28aa19ca030ca8d1516271c69a80611dd505d6a1780290f0e17bc47c82051bbe00640a7c8f90f3a06c474d86f311c616d208ec029285e04562f788f90f0e377c10280190f0e17bc3ce8051138206c42a285131bd61bca082c56f038902e646080798c6208a4ae040619a6a0b2c1894029916e00a202fc8c11d4e2a345498a8b0d721aec53f8a571a6a0cd470c923d167d013e2f484f505f900be0c283f4805307941e886cb005200bc386861702b217dc0308e991562013c1c08079022a0d7c33f8e99156629e45588e5714922abc2e987150a4208f405c85ab0bae1bd46ce916700be18a45038fc7067e0d04336874d12ea282c4c181ef04363414182868e81731e3c6b440798702174c38682e900ba0e341c589a5020a014437a8cab0bae1e3c05587d50fb211342a090fb00f102ae04d827d04fe07ec82c404f805e19fc386802902b2018474c8ab71252185c2fb85d307a21484365804f022a02ac1cf8407152902ae1af867f0e1a3a645588e57155e185c2fb85d30e2a08f41f885ab0bae1bd46ce9167055a281a027c70d02b23a6455b8929156629e455889b7130e117438a82e90d2238944d293db1efe074437a86f901da1e644978971009e02ac2aa8769061a393c387825e81570c1422f814f02e9018601786170cfe00a41e88829105e20cc41a85d700c22ac405586170bee174c08e89b705d21a444d293db0df602e2030c67f105e175c41483d100c202ae0558a94820b0e349df838a80c319fc41a88330e1a3b9c2f8896f02b2117441788290bee174c365821d020a01844ed8869093a053c31981a8843b175c1e8811d9b4a0452030c67f106a20cc3868ee70be2056417c90e900c208f408ac8b90f19041634882e902b232cc73489a327b602e637c82ce80c31a44174896f12ee056422e85f70e2a1b2c0308a4513b618cc3108eb109f226d437d8799138e0414032806309d61fbc0d4871f1c2e07ba030c69105d20fbc4d1402f80520f4401788ff26c6018484e863117ea30cc22e8d89073608b2030c631186e2fd43b28e99156235fc4c88c8d0c96120c1c08b9111322f7a017c02f26c5012e0ba849c808f074410e402f91fe00bc3189358805f20a401483d10c6230dc0238c8d1a6e00ba023c3a5071e2eb46d28bde805f2fd422e883510521b2c6468a8d15162a5c6bf8cb3125200bc1f4864b0172113c5ef830d1b4a2eb2017cbf508ba06bc0bc8da5176d00a60f283d10a421b2c01787150e1a19fc2e986170bee00a445c899b022a2ac45578ab3156e29244db8e5714f224a402385ab0bae1bd46d08d9d22ce18a4280820912821a4403083e70a461f3c19b86a512fe086c18681eb009501864cd85d30e1a0e041cc87850bb21cc4028806104ea138422687170fba1f62023c02f0c2e00a445c8115156226ac4cd85f70ba61c341ef81e507a21b2c08e86b506921e7410f8669087e0c04455870b0d220d443098046843f1c3430b85f7155e148c1a4879d02061ad43968ab1136e261c33f852104ae02141c3835f06021cc418681eb21ae097c10f804f1266260a1c3c5f70e1a1c543d786911c3e46c44e190e501da0e1a1a4c70d07321ea43c283490bb1095e55b8929156629e455889b70c2e19fc38687150a42095c23384610c661a442ec83010e620c34441814f0799095e29087150e1a19fc5598a79156e24a41f38617156226dc55785f704ae1e721f3c465060a053c43883cd8fe20b7212bc5230e5a1c3432b808704ae260c0f58731043a0c049338690822b266c2e9867f0e1a0794770811d0b5604521dfc0190d5609ca08acee1023a175c38a87b102290b762c183f8822b2b3477088e9197632bc08a8a530c3e368208ac657140217d437a85f7148e148c50383bf074613944a987170afa1562014c02f0c2e17dc2e9867f0e1a1c541ef81e507a21b2c414882f106620d42eb811d0d6a0b7455889ab1172266c67380ab005219a43bb843f1b4a22ac37c870b0d22397c159855481571ea43c28da50e6100a630b85f71562266c6738ab7125226dc4c38a490cfe20bc2eb883510521c3429080ab08ce118431986911b4a1cc418681eb224a053c86b802912fa087a055c99b156629e455789eb156226ac50b86170d6a19fc41785d7106a20cc2fb870d0e2a148417c811504ae106c06a81eb0f3a02ac1a4c3010e61045641a883305f217c44b283e709d61a0486e81150c310b7635a85d70bee174c33f870d0a422a0c8978dd31532021c2f884550f5e260c49688b91b4a266c3348731061a07ac1cb8257130a3fac86b804f0412040c56142578e2a291c6c7852305661e6471a8058805f23fc9b188b904ae42740f283d10a420b745468a931516295c69a8631178e564456f8a470eca23a44758cbb0416119c231834918662c246988a6f167e07ac01790ae8693291c6c78419142a1d94396811d0bf2364c32b85eb0bea27ec287834911561e6481482b3019e159438886810c310d262fc8a15148e281c1d184e512a61c6c329834885fb079c2d04257a13a07941e888b926c60b745458d3504ad))) (q (q (ReplayFast.packedGroup 6 0xa43398b33025e32aa059c58f0ae101863fe87c6809300048b586da8087082497e40298d3a08da00fc7af11d500562bc8029002a1c3400f88b70ba6012403088b913360564203833308ba175c37a880111f2185c3e785f713922ac402183eb0e620a040868175035d01860148015003e200447c8d3d00c223949a685ed0c2e18bc0a781290c450186014801f1002051a024c8b9133622dc3868847017229640ac845d0666033200fc0150e1a012401481150bae004c030801f02b20cf4059401f8052012400a811500c21b6c00f88f90c2e1e7431786230bde1ba4379814f036e19446c680990b9a076447240618026000438680d700c2056208ac01500521b6c082c01f11f2185c3ce862f0c4617bc3c386f3036206dc4278d8d113902ce2fc86db0dfa11740008715016616044788685067e0d045578a5d0399035e36d8013003e000445c899b0666175c37e845d0c2e1f3c2fb89c914be1604a5887c50d56046c2a3867080c3175c466933500c2188c95a8616802b23fc01480150c8e049431888b71172200447c8115005200543188647024a035c08288b90f62217c5468a8b152e363c4e38d3512522a0c084923d0e52195c4c783530b16117408e4105916e22e440088f9020a04565e39591022904165468a8b138e34d408240d78052005440080d7028f3b7c47182990909035e4008d3d11f2035a094d12b03b104960148015116e22e402488f901723e7423587870b162f146108c0714562eaa08ec333080e14a470a4109ab0e2ff45e7891b11d60b6c4fb4105900223e42c5845d21d23a643558829218e15bc33988e50236290206bc8e5269a10e42f68d270de606c489581d9285d005645b8014815b18c44b0401591fe22e400a805fab22255200ac01500f202b400a88b90bf201241af88c1151634d406b81050c6230d4619812522ca08f402f410598624ff477040d7978e461c77040ad91fe02b401488b9002a035c2a6879d285e18c44e08c31186a2fd4619850108ba1d4c98640d78ade22e45468a8b138e34d48ba86ab0ce6162c08d845d1d3252c48c340ad80520124a1780618ade23e405688e5269a17b408286e90d32042400c40158052012445c88ff00c20054365811d1f56035ca90845d03162f0208ec6cb023a035c22e95aa823b0e041a595911132105206bc5f90c622f1c81a896117ea101c7e3864b134a277455789c913ee126474c8d7929620b6c4d8406191fe22e447c80150ade018406b8fab10be1b2c2c5845d12aa101c0a688ed1d3235e409489f709320b6c0bc814681af15bc3c4822b23921d2c42784dd0685005647f88b9002a035c22a80f3023a25549b1818ba7f6049637b8f930eda07ac208914f151a1f9c3f28a471b1e082c38d84e50bca27ba08ec8f90f12472411591eb109e1d2c1bf83ad222a44c47f98edf0dd9035e06b80f387020d2c7d58d5701f222ca06bc63115be30c461a8bc7206a035c5d681e50eda07ac5468a8b148e363c1058d350e360acc54188eb1af208ea06bd1c90456213c240912d0f39005645c88f90ade041442791c9015a239421b934d01ae381c2f6801529c2062c19587410a5e1e442b185a0815b04142b78d8d11c204d483781f30ce5012601480490f5e02b445b86911172266c198805d10021ec438688f90ba603342eb86f5023a056420381bd0e6207442fc89a5115e479427c82ed096a27245588d4104321e8c1f5810d1d7e049407983091326257a0e8c1590d2222e44cd833110021f3c4e483eb035e0a040bac69b0c1d04762e986f51172266c198880111f205d42fc89a5115e2ac44de8cd70e62185c086c6b50c5e23c431188290bde1e8444e40cd8ba622e44cd88010e1a23e442380b90faa05641408ba7080e0fac3a787870f1227244018b070e6102b645b80490db600a442580ad0bae004c086861705d2007c47c85f7028203340ef410d8092175c30b80490d22174c45c899b29061cc419887af0bee077c2c086b5023902b602485d310961b6c3d7870d0e5a02b430b82e902b21a442fb8a07134622bc4f389b5134e272c4f4810d1172266c02e84071c3e499c8158af529620fac8a990b1051207544b3410d8bee0ba40ac87150d6a0504086883d107e28e414387c30a7219943428123117d02b602486910f5e1c3401488b900ba185c45c899b0662174c42580010bee02b450389b51c7208243a38829109e160435a8104821720a419d8a8680c33b7458a4049916e00a403088b900ba200447c810b022a012401488b9151a363c02e92af28d638fc5458d35138e35e447686ab035e0d4c8978bdf186617e425c41af900223e42b788e5163a162a0bac80111f215bc1bc8a0c809300a403088011a7a23e445c805d021604545458d35009211549af8edf11ca4d341bc817503b220a47828ee1146d05d6a458463223d045651288c10f3a50bc3a785ef00a20aac44e4049805201844008d3d11f223b447586ab1052215476f804911ca44bc0ec8d14821700a403088b900ba1ec442f872d017238fc08588f9118250bc08a874f08d5042e5458a971a6a32cc494885b1af2445c957805d035e07b416d9157092e2efc2038bd88173211c40088f922aa215476f88e5269a17b47e487890215018645b88b9222e018402e80b902ea15bc5458d35005250bc2f788f90dd21aac5b4417580ba) (ReplayFast.packedGroup 6 0x8d600a8826845b005462f422b802a2072114c0151779088e00a8c04843f3c2c9ad8aaf1fa6571a10ec7f905a9086e33c803e84331fe446982b70e31082e3a988c1151634d45498a57151a082c20b8ed48417356436687530dea29bc1728a4d0efe470a0dac9052256227444f85e7036908261b8887684071fcc3438e7483f31ad45468a8b1ab234d426d901d11a632bc1348a9883e70714071c20d01c505760e2815c838700e40e141839a6a118c6e988eb1af2060c310876a83d7118c1e041df847e1f6a0eec7890fba01b442392d683b704dc00c41d9919e45e20e8c4551e4906f642385ef0f0e2dda0dac31f003106062f78787113905d632b82f91b2243d20afc91d0aca29bc6c8818112fe1c047c8821a810b021440d82dc82970be44384111802a4332082c6931215035e212869501aa438a063c4251aba055426940c5826a3d0c0af40b98c12007205bc6110e2d02b68119428814f0ef40e7889881470054331407d8cde08fc0c64069885e06f2023c905064e0edc0e688b2806704ec014c1c500373fcc16b4015916e22e400a857911fa01f401980b70e62266c051801b070201741ce85d9037600a403481f88053005405388fd16660b0c0e8401b814600cc05b85d3133601f433480b9018a1a4455580b70af2035c0238159066615bc014801905a601f4398867f036a175c30b801b0fba17cc37d86f9018e32cc0568eb10d7a0b3a063c6f90df60ccc0f58a45134e44947f78238803715bc0148fd901ae006402380151666123c00d40c58af2035c2b780290032005447e8f390f3a0ee482a82eb06ed02e62bc80a3006602dc2fc80c502b2011c05c8edf11be0a6487d40b9802a10c405b85d3133601f439886690cfe23f405c88e50d2232ac19881b50372175c088804710a2005447e843111ca32ac0dc807d101a44dc2e1826b018e16f419640c5806602dc4cd807d04a102b62348d35196623c4758883510660b3a053c01511be47a447e807d03760ee426284bf00fe43ec79c40a3806602dc2e9899b00fa19a442580b70cfe01f439886db228229146798001012233fc1408aab00fa1cc48a08a450be6408c348817502b100ce0198579014e028c2c540a7802a200406240a38af20054051880111fa01f41ef80a723d23b7c192814b098a1304a3680ad09160f6c8138e0f285d02b600a88fd03b60f52053c801002a23f44728b330bda245c37481b30dbe12cc83080188067029c36d8579020a00ca053c579014e15bc00a879d007e50ba053c0150af223f403e80ad0c8e2eac2f7864b170a06ec01f80a723d21a8c76f8ced1b1a0c946a2885d272e1302056c0ad26c5059617b8019036612fa056c0ad06be01744aa816527f5029e00a81bb11fa00fc2f78787014e3b7c1c990a682cb0cc40b240ad8af201f400a879d037602b45d283b9135e00fc88740ad8af200543ce81bb015a2f941dc89af007e2b02056c579002a1e7447e80ad0862241c1dc80ae815b15e400a879d037602b45f483b9135e00fc13740ad8af21e7403e80ad01d20762056c57903b202b40b241d9802a06ec5df83b90c8e26bc01f8bc4836b20bc10141ad9c921c647338146829b05349f54115822a1b6a0b2c5f903d61db437b892a822b175c00986fd035901f645b807c818b011c53285e7109233b203ec0c500fa005408a8359285d045663b80c5802a01f447d8617018a15e431985d90376059405040c580fa0054051884b0ba60edc062829d0bad031600a83b70c2e17dc03e80a30db602a419388fb0e5a20dc95a80330c4621943d08da91a7e376c22a847515da160203ec8b70af202dc30b85d30cfe07642eb882f036a000495a86230db6005408a83b70dea23f403e80c502b207742b78d7b0f39077630b86b5153e06b20dac579016e185c2fb867f03b2175c4178015022a0edc2e986f50b5623f445c80c5133605647e38a53155e49141048df308aa3ce447886b501ad045605b8617022a06d20ecc1d9016e2c4a0ecc015022a073c0e841158f3a04540e841d59096174c401955083a302dc29b414f829e2f42019c01500661b6a0e6c1b308fa130a0dec2f7098106be1c485670d4d05e60bc818b9e72373a0bcd26521f60b9c80b4175802a11d4843414f87422e6a0a6c041190102de05b8c76828f37e4416845515f233fa0a1c6790ce504be80692731d620ce423483f6825b08fc33b412984e60fb208ec7990e2d045608a8014816f22dc05b8129002a1e740dd942f059a237c08e4129802a23f43ce83b911720314a7b407d802a0edc2f185e900f9049691288c4823b00541db88fd0dda1bcc2f485bf00fb3ce403e40b7816e16ac45c811d00ba241c84e88c11526295c3188b09186627345d640b7823a02dc00a88b9285e1e740dd94f70223005402388510bc63b3c0ee40b7823a19a400a88fd285e241c3ce81bb008250c45468a8b1a6a04442b780b704461bb2088c5f9022218c41989035140d02de00a8431037623f42b780b7058635ec41085e305ee33f2023c01511fa0bdc9af90871dbe011a08ec015285e1e7408ac051059a0f3c162410d879e050a066c7bf0f82222420783ea8173005447e843108ea031484388e5076e01fc0664047817208d201dc03b008e49ca06bc56f049503367928caa805300a400a40b9802a10c423c88e507fa04b465540298d36)) (q (ReplayFast.packedGroup 6 0xa605183872b56569447f89dd035e11748c987ff225646da012c579007e1e72011c3330f2617bc13482750596101c2fc802313ee126417f819f0dd61aac68e82ad0ffe44ac1e3402393be276c6bf89a51a6a23043978e98801b15e4051800d0efa070c13e8715133600e4019820f02c6185c38685d90d3600943488029004500e60e1899b014600342bc80390a6e09f40ac803113ba1df42f78617008619e416b86330bb2034c386831308ba464c41482ff1025010e34d827d044217640b6870d120a4bb201cc1c304fa266c0ac8031155e277420983330e2a028c006877d0af21b2c07780390cf21a5c40f90db0e1a0c4c06b845d0e92464c874893b274629449104039801a213c0e1827d133600c44da80a30efa15e4021869125a2006401c80a28087010c93940ef909e09f40ac8031155e27744da84130efa1cb4384885f0c2e4ddc34884692b3e3ac493985d901de034c386885b057235e487781ec844317bc13e8031155e2774069870d08ba43a49d186ab1b59070e051800d0af20c3c1078163102a04ec34d8097014600cc2f781c50ada1a5c16b881f0cee070c02981bd0bbe15ca0e1c77d064607f41298ec70e55058e107877d109e058c0e1869705ae207c11082910031070e0b1884f038600e63be86990071058e42780330efa17bc0b182d710260c6419194fb040a09ea0b1c5ef044a014c2ef8162844b43249948699049208940c6420f80661df4107869b027608e40e286770d2e44ec6b2881f0e560bac80a8ac8847306c409d869b012e1df42f784f3027a1bac40f856d05ae3fcc240823904a615cc33b420f8efa213c10782210032070c34b82d7103e0a4618c889f0dc222820e1c84f0efa006401c81c30efa207c17783c6844300cc3be85e70d3200e434b82d7103e204c1108239858e0c4201cc0390cdd083e2f784f302c708140b141d793821454864403383ae11e401941d7920a1df442781d70372083a0ebc9050efa213c0eb820f903e227444f85ed1a2d075e4828697085e03dc10741d3920a059c9a880a082c71df413d8162835f56ac01889dd155e23fc9fd845d13ee126474c883f1af20bfc4d8882924164ec2069c5ef120a383c01f869b0d2e0b5c42781d281a324143be8ba70f7500362bc80a301a60f7c006827d0e2a266c2eb80d10e1a185c2fb894b0d2200a436d800100261bf46518aa3154a2a743e78a611a6a0cd4a9f8ee7237e23ac1c1828108aa0aa41fd8403026a08e2014c7ff018a0cbc69e87d700520062068c00d01a615e430b81af016101a627a84f126a2488ca1f81352ae60382006c9550af2028c03480d12b820b9c365885f11fe003413b879d03ae50ba006c41d151a2a4c5458a971afe356452e8a571a6a24a44e880891946383491e8749145e16249fd88370e463c2c31c895116320a442c685b70ec226044c6899d12e600340d482d883af17bc3c980b51382014434c85cb18d204f458680748253192c13740d1ab8215e405180d300d20b9ca1787ff065e34f4062812904ee075c19780190d3603420ebc2770356075a13bc8c10c621d845d641d79afe274447f8a2f03ad06ae55f80190d3606c407c81aa82530cbc05a879c81a32a346ac94851c1a19e409440b58bde152a034d5c1014615e406980d100d20c5c1ef848d016a2a4c5458a571a6a09dc06f949084ef09dc8d3431781a615e40d7c79d02d3241470781bb007e1a6434d82d7062e0062068c7ff065e0bdc0b4912b038a15b40d782d680d3059c3ca806926a21a5c40f80d081a715e436580a3061e266c2eb81590436034c29b4357920a1e5419381cd0369086e13e8031155e277420983330e2a1c3406b893b08ba3a643a484991af2210c44740d384fa104c19985d706ae185c36d80a90bee1bf43e786c51546034c46b821b0bb10c3e187942e870f00c4ad5430f8af2028c2f78793061e04444aa95a5014656ac01889dd155e1e7447f845d21d23a6424b86ab10520bfc09e9386861f0c3c1734357920a1e4c2f787ff036a2cc40d9869b064a0d5a187c0a3070e0c3c4aa4387920a17bc557879d1c1e00fc355869705ae23a440f88290b4d0d5e16b86ee863748748dc8a6a861f00c42c542778ebe2eaa05ac8c1016a516431d830e80d30c9c0b3890526a22c3c40f81b901ee01a20dac7ff0369076e09d8d8483970d5c5f9891110ce17c2011c13b09be008c54d40b38efa211c3dd87ff06361f4c55d81cb0e56325405940b98172252a0b4c0c52a4e1f543e9827702d20a7c2b3842f03b500be8dc8f0b005e38621bfc85509a10de60e280c50496109a1b3cee11dd20be20b9c83505f205cc2388366832324447ab85f0802b00540c842b9802a0ae21bbc0150ce90d6600a8532869700545134349802a222a1a1c01509c50cf600a949c866f0054569432d802a1332098c01502610cae00a9018837f00540df431d802a36c2189c01510750c2600a882a860b005453642fd802a2a02176c0150a610bae00a84a285cf005447a42db802a1e9216ac01509ed0b3600a952885970054a8e42c5802a52ea161c01521250ade00a8afe856700543b342ad802a31b2144c0150cf50a1e00a8bee84fb00543224275802a3062139c01517ad09be00a8ba084d700546384269802a319a12fc0151855095e00a8c3a847700542284239802a114a11bc0151049) (ReplayFast.packedGroup 6 0x174019872d00860d24023899b0e1a29643c283991052211c42787310f161764000912d09024b8c0ac4047801a010c02e80f30065010e0218033001a017402388c500c201de9128aad13350186006805d0066010c03080a2808700cc396800d00ba010c63b83490e1a1eac52c899b072e0e64423884f0e621e2c2ec8001225a1154099404380860034019805d273223144cd839d0bb20e04051877d00ee05641dd93650d862134a01851718fd01de021800d006601749cc81a71335010e006803300ba4e64074812507020a0c5e083bb268a4d9442682312806145c63f80a28067003402e83810af201dc4cd80330bb20e741cc87310e1a0c9c48280a306ae059c3ca82a5120a207c18281b91e7221f4262403380ee185c4cd8579001a017402187850e62028c01980b0808701dc30b80b1001a01741c08579014601dc30b85d7133609f401f86790bee010c0ac841301661b6c00086fd015902ce3c98e0f258206d2021c579014601dc021816880ef25542bc800d074203a4ac880b3173200341d080e92b2202cc5c88905064e01741c080a306ae059c0a78837019a0d645298aaf00ee46e45c78455060a1aba066c4750a1902ce4828327001a017451a80a103763ce443e8795014502a61fd84a526a204ec28880e081273dbc89540239ab2441c79a82ae801b02a4049800d004609f44cd870d0c2e1ebc8cc40238152024c011800d0af204443ce868311fe50bc483863108c60cdc5e3832d1d6603240eb805101c902a63ce80cd012600342fc80230af2028c0e980b301a2266c34880a90db609f419886170d6a1a0c88281a50f7e39e2068c2e7037617e4a17890727f6477470786790d5618c456f8bc70662034406b89b5155e23a40e58b19220a1efc0d240d19ab227ac78c8a06819b024c006879d0206033471f80d104fa266c38691990c2d034608892af01b21ad435d86b911fe241c56f8bf5178e0d0c0a88149019e26dc3b540cd814615e401180d1012600341e892af0bf2383c01f86ab0cf2037c13e87151336056434880a90db6104c018846911ae1a7c5578207153a40c44788705138a279406640df85ce0366483863117ea124c5e340d3821a50ba049c0930f39027630b864b1721024e04e80930046028c2bc83d10efa029c2f781a309e6002407c84810845029e6cc8c8f077a3b8c77a409d8f3a024c00680a7013a0d4c2c580d9285e034a06cc2cb225e095a053c1030126008c0068579014617bc05381a3013a162c05180230efa00342bc86cb06a60b9cad281af01a71c3430b845d233102765578d5905ce1a0cad34093814615e4011879d00c324140dd83b922d2018404b83ba80c31df442780190e8e31fc2f382310a2e2274a01881f01b2044a014cf051dc2329c5fa4023801a028c014827d1336008c38687ab00c21ffc30b86b50bfe1a0c2cd889110522a743e989e5272901862eb871504fa1b6c00080130dfa328c5528a9d14c234d4a9f87510f8a2a0c78591b905be154c32985f50746296a011c029004600342bc80a30c2e010c0584057a2561f4a021c79d0f2617bc30b85ff120a175c4cd803f1c1e06ec0e9804308f2065403086db0002004c8d686fd113a181c02b406188f21e4c3ff952704aa1cac27a84f10629010e707803f0f2617bc30b85ff0d6a24142eb81b50ca21b6c000801304b2172437e881f0c0e14ec0b084e100862abc478845500af1b5c1ff83b905021a441988060808709f43418a151ab2024c30c834711ad00e667488e8805350bc014800d0af2028c4aa82e72b8223fc01c88911ab609da01cc5f911222a8c3ce8631136e00cc56f844917bd00ce3c985ef016a270402883bd0b9631a43588075036e09c2014d42f05ce15e40518023001a00a4ae0857908f2028c57d81b30f26241413b8a8d1ab22bf490a84050fba130419d8325235a3c2409b81ff09e21caa014d5c10f2606d42908905091a0f7c341802904ee2a345498a8b1ab2295c69a92150fba042c7708c3501be2eb2014c90502ce1abc19387c926a21f7440f882903a2292a011c5790d9600a44cd85d702b2086c0148023001a15e429b81b3120a056413e899b006226d419985d7012e185c31985d9007e383c05a80150332066c3988fdb0d220ee408984bf02d608ea014c1112b5600a4006857901461c2442f95a500662b2c5e78bc308ba00e45e2875f11823ae45468a8b152e249c3438d591a6a24a418d82968073117405185ef0f261a0c57e95af155220a48c389290ffe46dc24b4033ab5600a40118171001a00c455795a510be192c01c80330d6a43a447f403980622abc4ee83332b4a3044ac381090d06102474c87c1135100ce0188aaf06661ca43418afd21c62a8c553802b006500a64aa80230af256ac173942f08260ccc0d989050bde54ec37886790f3a1aac0cc90e30926032448383b90225008e0118159014615e4006899b0a6e09f420983330bae1b2c3c98683043606d436d80010026045437e8a5a804750bc17389550af2028c3c985ef004619e400686cb0072192c01440398f2624140da879d1c1e1aac32893fb04b217343ee87c911a22a7469a8f0b11da027402b8bfc806700c4557907d0bea257420983331f5e251c204870106f5008e011942e804b18ec12f402392aa00942bc800d0f3a040c05187930bde1b2c01480230445)))) (q (q (q (ReplayFast.packedGroup 6 0x5452034c06908ea1e0488e80a91e7a1472044c0030c2e17dc037802f0146003401d809100920f7c36d867f13361c5413e8e4b1e4e2ac455786950d2626dc6ac901d1e5a15242c3840512c60224348833119e240c4309867d01da02fc1b4817d025502263c0847500d250fc55c8abb038203f479e872a80df000c30b8579005e028c03780b080e717dc198871504fa195c4b2810902562a8c5549031134a1c1416782c880df04343ce4049801a000c4cd827d0f1a05640a484290d2100ee051802f0af200ec019935100920cbc037404980664d4440490a305ae034a01dc0030c2e028c017872d001a19fc4cd827d0f1a056411e8333006226d455780ad217e32bc04385bb130625a4214869109263ac401d812f0c4e527a017c00d000619fc4cd871504fa175c41786170bee031c0ac802f214203fc35a8683155e1b6c01c830913d61f743f987f5084a197405985490a8e1a444ff941f0662168c7fc8556805f000c30b802f016100ce2b6880703ce0cbc1aa402f8006266c006867f018e185c2eb882f05b615e413e848d0066157436d80df0d2201cc044873101e232bc47488eb005e1afc4ea8e57060629dc02440df8bae1bf430b85f70e2a09f419880d714fe1f3c9548d1d155e2a8c34986bf0d7a0644133407380061a44160879c80671484001899b001a19fc06381590c2e17dc2eb882f05b615e4365871504fa01cc39880f1009e00cc3488331042612c406b8d4d1c4a1c0423880df14ee2a8c55890fd021232bc07940df936e395c92b82850e7100ce9a88033053250fa027c56d009d022600680030cfe175c07887311336031c0ac8617105e15e438a827d15622abc4d58e571ab242648b3901d011232f42f2858707460d3c31984050bb206ec0d0407380e60b5c027935100ea034e09a906f01a1013e403804e818f185c2eb871504fa0ccc0188413155e02b485f8caf05622a8c4d587cf069e1bfc38080cf00b102ce13e868311d20c24557840513d64e7408d865480e72024190400385ce000c4aa402d8d32178c7424003805a000a015c46d2385000e3ce80d3001a000c0158bd3178e2e8c35a8b170ee63a9c546882912da41a2015c00301a600340308073076a2a345458d591b1e34d480e84db0056241c06380df054d01ce00680d3000615e40dd83b5151a356407591c50341000e4aa80610006034c00683b5151a2a2c6ac8d8f1a6a32cc015890717e648fc07580b3001a0ed45458d35247e32cc5f98a9314f22a346ac85790d960a9c53e810908aa0be41b886571d4e21bc2d186ab0fba0d2c1ad837300e608fc08540eb801a53da001c00d01a6094400185790b1603a61dc81bb1b360eec0d0934526a208c42b682492805034e069879c81bf3b841b38861242e1592069c0030146034c2bc40c7866223040638a8d151635646c78d3519664074015923f17e60092066c6830bf223046c98a8d151628546ac8d351966056c084923f17e6195a059ccaf0212195a012cd9304062b5a001c003025202cc1ef800d000609ac139802501d2037c5458d351526295c051822904d21d6415b8579091a0cac75388eb030a095c35a8caf01d600bc06682868167003400182c5004b028c077800d000609ac134875904e60adc2bc832b04ae009402e82871922362475383311526061423786bd0d6a295c2fa80b322ce3c3433e82ad0c064572012c00304ae028c0128578819b033415640ef8006088c0778257001a09ac1348579004a01741668d88804b0b0401240ef8006095c134822d0dea09cc199800d04d60cac0778ea51f8e187c5298a9081df08b4134861d0c360df2001c955000600b602e80e90af2028c3ce82c1285d000e006802d119623045458d35027200b45e780610af2362400688cb20d63a9c0c288c100062f4456580ef01462f1c35e80cd177e03ac5d180b30f3903365458d3508aa0f7c246835f019a275459687dd065e507c00c81e70276488a016c02d2b8104969498db7010b0344023c29905ad00b607783df01461c2403085790d9612340428046805700ac0168dd681e7195c18182dc810b32445468d5909b61d64101901d151634d45498a57131229e44f58d8f000620bc6c490a11b2623a40c28adf0aca15242c6858713a6195c4b189ff12f648fc596821505c60214302873503e222ac37f834d06a2155c0ec4047808e01846488a8d1b1e03bc1ef85790d9612344178d8901e60d7c1988d211f2603ac06c404780c203bc2bc823d19222a346ac901d151634d45498a791b1e1d64246882f1b1203cc19883d717e2348465e804681e72a2c69a882f11d22a346ac83df0d9612344e881090c6203ca085c42d07123c240c640d99b121d644178ea7030a32445468d59203a2a2c69a8a9314ae29e46c78cbd0112042c198846f1a42247c51f80d882172b3c0798109a03a32f4044856481e706144e98a33065211ca077c061001a03bc56588cb179e2f04460906b1b122a345458ea708da356469a8bc70d7a0ac2077c0612b823244072c387151902163ac882f1b123a9c35d84731376084404288f30a4e1ce206fcb1719222ed206cc759105e48fc02340d1838a092c00c40cd87be0b4c94989d51a8d02ce1e781bb06c6202485182d7085e05fa056c6bf1ff90186006909c808f15944a28208808709a46c4826a806710d4911400d801a) (ReplayFast.packedGroup 6 0x100c02287d109e21dc2018c025001a20a40248090803b028c38480250c2e003433f80030e1a266c38a827d00161cb434887af003a05444d589b7078211844ee89db1ab234d46518e0d203a32bc65d803a805f028c00680030566009433f827d0f561c344cd87150016010c398802f0f1a0c342bc8031155e2acc55b8d5914f224a46518e0d112204240bb849f0fba19e417c819f01c621dc34d8dca8063000c012870d04fa1eac0518043005e00343c685790cfe1cc4186899b04a2185c38a8ee7195e32ec2f58657142204245528a9d155229e44f289292326127c22a804f0d6a1a0c01881450ca9013e3658003004a1c34006867f061a002c024882910a23f642c188770276176c0d5932c80933b2494982d701a1010e00580250f063664414804900860562024c003004a1c344cd827904f900ee3f9815515ad00c60068003004a09f43d58afd153a279455189ab0d0617e433f870d133616ec32b896912e600c432f86ad11ce06a40f088388063009413e80030f5601ec4cd402f804a09f4001800d0122147a012c955022200bc02780032b220184012803113ba2abc483846311d621a48c94031805e013c6ac8d8f1c1a0934483402580c20094018402f801a00ec027909d083a000cac880250e9e1dcc0178049076a0a9c56381f88093028c00588c7014e20a42cd809c805f003401d909d004a1dcc001802f00150096027841d000656444608d5d151a2a2c54b86891ab2363c69a8929203a12a43a48cbb004900ee01d803100c21dcc7c9403b807600c43a7800b0146010e053879c807700c4001800b001a01843b9802f805e1e7401ac301285d00c601880032b2200344608a8d1ab2013c20e8d5d19461f7433c800b0c6231dc0f9834a8063000cac880e5118100be006916c80170034001800b04fa1c544cd870d0f5619fc2eb882f0076002c006867f0bae20bc16d80030e1a266c2bc804307021e141cc87310bb2185c01a874f0eb6188c0288c69014a00bc54e8d351d3223ac0ac8455063a04640db807503fa09fc04d94f8805f09f4001870d0f56166c006867f13361c5446981090fba15740178aaf0062056419781ab07c2023a01ac00b0c2e010c006867f0bae20bc001870d0af21b2c01a8aa5153a29e469a8cbb159a23ac65784910be2160c8a588768087002c006867f0bae20bc13e84e705b6000c3d5870d13361c542bc86cb0436056430b80430e9e1d6c3ae80f10c4601245518aa5153a2aa44d58a791a6a24a465d8acd11d632bc01784550be20c744b78a0b00be15d403186330bb206a402883bd093e046417f81b715ba09fa02fc5db00be1fd4185887480bf25dc2b2902901aa3282024c00b0af21b2c2eb899b0006086c0ac800d0cfe20bc13e870d0f56166c16d871511a6407465e81090fba1574436886b005e0cbca0f8ab5156e151c4949193123a142435e85b88087002c30b800d0cfe175c417827d00061eac386899b0e2a00d45518a9d1356395c69a916719762b3465785f507461f3c1a78701019e19f201ac00b04fa000c38685d7001a19fc01a8617105e139c3d5899b0e2a022c65e81090b0e00bc55889ab1cae459c1d187cf0e022522017ccbb159a32bc32b400b8006010c43f85790d96002c017804900d218c402f40698092010c001887f005e002c051870900d22bbc5f395cd066228bc00e864b135626dc06781eb1c3e060c4ed4069883a000c43f882f0eb24c8c01a8d891d4e35745468a9308c6119434986951ab2363c53c8a57159e161c2b28831194625e444a87331f22020c6b0405f800621fc0068c1117b640ec3ac8149019a0362024c043000621fc017800b001a318c57b8c1501722faa021c2e70006017c1af806119a2012403095c1151a356480e8a8b1a6a2a4c52b8a791b1e35fc41787591b1223a4027841d1c1a328c91e84a90b12022c0848921112a010a027c00311fd012600680031596232c5e78bc317a641ac46080351b1211945468a931516356453c8a571a6a32f4045815e808729bc7c889431ac100ee34887af129600743069076805f000c00681bf0085002e001800d179e503c6c48bd2800700ec005805d0006028c017807708521cc2017c0a30006185c006803b005e002c02e84290f1a01bc074403b8f3a000c29b802f0376000c2eb800d0cfe20bc01d800b00ba09f4160873101e21e340d08617080a4d442cd802f0bd2000c2eb800d0cfe20bc01d800b04fa15b402786eb0aba1b6c3558ef9048a4d6a01dc003001a0b6a017c0031625002e00680030cfe266c38a827d005e1cb40518709007601241ef86170d6a03fc36d806f0d220cc400580d700d101be001800d04fa19fc07f86db0d6a0f7c246835f08ea02cc414883510664a4c4b68aaf225e27543178171269e188a034c7b10d0617e4396803911d21fcc3fa8ab1155e16342db89a513d625b44b486550cba3f6426a817106d625aa005c33101ae1a0c2fc8833106a20b4414896d136a2abc8bf82f9010e25940848aa3153a26944f286550cba049c26a800b12d5012601d80a3005e0034001899b04fa1e340ac8031155e185c35a8ee1092620a446386908077000c30b80b1000601bc39886170af200bc051800d0076024402483df0db619fc4cd827d01121afc35e80690d220cc425880d700e501a63c0847501d2014c03482330382)) (q (ReplayFast.packedGroup 6 0xc06d92f5022500a649280288153000c04b814c813b0a1c1ca826e812f007404b838100ae0a740514097813a1e72034c00300b601a404b847d122a35c402284ef0a2623da04ec057007a50ba02bc057013a0074053c907071e23fa04ec057003a027405140a58d5604f2051c631268502763ce800318ee0134a17408fa2563d0c451405785ce000c00e805f012a1e74a17808f18ee017c01f8679004606ec4828d4b0d5600741c085f900ae234488295ab15462a742a38d3513ca23b422a8295097e1b5c4d2809d2815015e33c8905070206ec3ee81310136164404e84bf08fa015a04ec405116204fa04dc003087635c41bb8f3901ba43ec932835c811f000c02f801d011e02560218f9a8093000c18f832500e60b5c02490cb2b9d023e00e838118ee02363ce8089800603ec48281bb22d201cc377856d05ae10ec19280bc80e71a64205406f800610ec369864d29ba0bec5a1405f8f3a013e00180f5285d007600e811080771a2401d4049800624141e280bd03760c7c19280f7097e00640cb869b021e573c06e9426806334cc7f4401d803a50ba016c003075e01cc106818a803b000c45d805f005a00740368048803b00b402f802f151a356470d868300be00b401789d1009e01bc00e866913c21fb4018406f80be00b4024c089005f42746469362803b017c95187dd009e00b4159801d151a2a2c6ac89d11c3619e402486cb005e000c3c78051079202ac08b87d503623f62027c04f00be00b400e80830cd223045468d590d06386a027c05f005a007403788ff0f3a56ac20683010cd2013a037c01d010601bc02f802d076a02265468d59011100c602f80311801022647f92352b5501be3ee806f0f3900c602f802d18b63054179803080931a3402440838546000a037c003003a083402f802d07660c046e783b528da3b6c54684871ab2064c0a18e1a805b000c45d800300de007402f802d01061f740e7866900f5020e016805f0106000c45d822a8107000c45d800300de000c02f802d067a00743ee83af039e19a44608e75151a19e46ac88d3080a020c15e901706ba47dc31b80c10ace2452041c003075e05e40c5835d0ace18da017cd35005e02b40418caf0561020e31f8b9c805b00b43ce407380060ebc1068f39122a3fdc72e91cf046200640228199025900b6001805f003a01041e280f51ede062c03980230cd201b403d8003008200741e2818b00be03d4334806d1cea19e4016857880e7026400e805f1fb2202c1da934f0e9e2744106909d00e601ee3418e7480e70234951405f8006017c039807b01061f7445d88ff120e56ac0449235154626dc6bf8e370c420792044c8ff25be56aa041c79d003a15e402f807b037a01cc71f85ef0f0e008c0448e3f00da23fc48380832b5619e475d82ff1c9a292a044c68309562a8c54e8d7f1a6a44bc0f24083803a23fc48380830dd606c442788a105fe3aecad540838d36213c45082ff1d76162a03dc579003a1e1c03d80830f3a021e00185ef11760f2402886c70a8a167411b4083800601ec2bc8f43277e1e7203dc579003a1e7403bc0030bde1e1c1e4805113824f041e5851300ee036c59e4077909e0ad400c40738f3a000c00e805f0af217bc3c383b300121b0c04a81b10dce03e422a8edb02261bac06d86790a2613cc80a874500da2a1202fc00300be01be020879c80d31e1c42790db1df60b0c18f832500ea00642ce8de280c724140d9869b0dd9018600187c904ba193202fc01d00bb00f43ce405b80061e1c1d786c3202a08140048513008a2452027c8c11ab65252024c05b18a100ee20b88d6803b000c45d801c804722ec001401d85ce4d8cae0801d0dea1d4c4608a8d15262a2c54b8a471ab2295c69a89291b9a086474e95ab0416008c01d80ad205a0aba01dcc09185e103422e874907d100761738003003a00ec618863f172e010e020942e80770074024803b003a1d4c4608a8d148e3734105804280770074024801d0dea1d4c4608a8d15262a2c5238d5914ae34d46e6821914de15e43658043005e02b48168a4c805f00ec5ef401da6c657043a988c1151a291c6e6858b09ce4274001875311822a346ac857905ca082c00e806d075e00bc482831f03ee40b45458d350dea2a4c52b875314de2a341728a471ab208643bf82af11da05c41df403b88d20ce469a8cb300763dda024c0032b7a192c0208b988077455c6bc803a8087000ca75864b00822e2a01dd17f123d00c620688c11d722a345458a97124e1a4c6ac8d3512521b348748e990e922cd424b402f800603ec48283af039a00963ee806d2256228a00ec75311822a3452386f51ab2086454588d3264a105c2728549124608ba006c5670b9d002e1a28003804a266c001800b0f0a1cc402e80430145002e00680250cfe09f400187ab0e1a266c00580a3003a010c01787310f1a0c343ba86230af200c45578ab71ab224a465188912326127c3ee855d08aa067c071869b007500c600180250e1a09f43d5800d003a00bc05180430af21b2c33f87310eea0c343c6861713361c547738caf1976195c0848a9d155227944949193093e11540cf80310d6a1a0c31989b10ca900c60068003004a19fc4cd871504fa1c3465d8ee7195e195c0848aa514f2188c159800b006223a4355803b0aba44cc43a403b80923f6409d819d2a4e) (ReplayFast.packedGroup 6 0x23c2031c005000e004c0008077120a174c2eb805f064e02fc05080e9258e06e417b80730c2e4ad431187a10d5e37841d3866f0ada033a02bc00700ee24141d480ae809f00142bc89050bae174c37a8159009e1a44174846900ae1cc43ab82130c2e17dc5038d4d1f4a294c009838107221cdc07585d90a0600fc3114057800a185c3ce800501a602c2027c57907520232019c00505ce27442e9902d0d9a1522018cee7122100be05183fd07f604d41234007800e01e4027402b8036027c068909505ae018c17b4029844e085a00ec06d06dd0016002879c803711dc14f80dc80171aec23888ec800b0b9c011801d00360014014802b00621a0c017909d151e2a2c69a800a803b006c02b8c77005600a401180470cd22264333401b8c62006c07d8005005230245ef838f00f5006e011863101e6011c07d805718ee00a407a801a801730c435a936e800b00ac002800b004619a2005c01d18ee00a40158005018e32140718e750cf216945468d5911a6101407b80f3152629e44e88cbd02ae03c454b8929151634d4019841f0aca3e4c90f830d1066002c17c403387be2ea406082a921fa01d4019903681ef04d404a81b702dd038e31887dd01e600ac0148c77000a031c2d28a8b1a6a015c365801d18120d2c5ef84631976038c0b88a7c81e303cc07c80f6818f008c00e8057018e00ac07880f781e60014318801b805230c46048adf03ca4d0c5d68a8f061a2a345498a8b152e1a4c34a8d5914f234d449491d3243e2d8465d88330312002e48e83d2800b31dc02b802900560074021802301ee00143a786670062014401780b9151a2a2c6ac8d350016234433c80f30eca0b449b786ab00f9002e3ee82d501e207cc09d8e730035001607b8023047a03ec079863100ae1cb40148c3118122b7c5ef838f08c6120c73a8927151a2a2c6bf8693148e356469a8cb3143a234c8e988eb12fe002c2c3817309ca001207dc02301e603e63f6936281ef015c0218c77005203d644c942e81e700ac84e4057804600ac02b40f18fba038c16a40c78902031a001c1ad000503be0a380028017002c08040e781ce000a04fc09f000503ae0fb800281d30bc400140e5830e000a06fc5ad000503768ac800281b7054c00140bd817a000a06ccd710005035e48a8002809b013400140d581b6000a069c0f50005033e4848002819b1cf400140c78dce000a062d3bf000503060058934817f193400140b9a782000a05bd37f000502a621d8002814f4e0c00140a3a3e6000a04ec26100050266005894c812f10f4001409581ba000a043cca90005021600581ee81030d7400140798866000a03bc42b000501be0fd800280db07d4001405f8786000a023c3b30005010e1e4800280830f14001400785ae001a015c02305ce50bc2bc802b0082011c0148c8500861a0c030805f1ce9011e020802b003a00d4021c0290d0647fc05188ff2b8227445128e751aba10845468a9315160aec52b8d3515060abc9b14007800e000a020c5790056010c0148c85008e1e1c483805f008239d4030c7dd037a01b202fc631268d010633c802911fe118c2f788c1151a2a2c54b8a471ab2297469a8cb31252374c47586ab10521bac09e819f0932127446782ff11423d0c9fd804126c5011e642801d23fe28945468a471ab2011c46a8b21080a013e062906f010a1002023c0030cf2011c003c0c5000d011ea39806d281602da021c01d0af200ac01480a311fe010c01ac0350005010e00e91ff144a2a345498a8b148e356452b8d35008623545908405018a0de4023840080873734ae0801d0cf20de4036940b27f6234c53791b9083e119c51e40358f0e00d2020c00b0dee23440ab801d07be476c7bc85850432019c2c68935140a26542318dd31a2213241368e12806b002424086e6805750bc2bc802b0f4217bc0288545138213646f580030f420f2402886c7277e01d42f785450b3a270426c8055009a00a405388ff1ef6241c15588c10dd6118c4508a97033e0bfc85d4007800e03440f38b288057015403c40298052000c00e804f030e010a014c0030052013c00e8289029a000c1e2842b08ea12f403f943e805350bc001801d005201040c38c768053000c00e83c5085603d414d8c80803b007401580a30f3a00740158029014d00c625089030eca2ba2014c02b005200d400188bb00c100ae00188bb0f3a000c021802b05cd00b6031825a8057002c030801d0702062c2d18c7706be017c0dd8103005219a4246942f213a56ac2f18515005a2a8c5528a9d1492298469a8031217e01bc2fc802b0be226fc1d5863118621fb41498e690d561bac00a807727f640d46fc882d05ea069203bc0030316214472285cf0ad6158421d808080df50bc2f1909d0b46026436580730dd619e416b806327f618c479383dd1bf1018e428856715a900b6030801d0702062c63b942f0bc600a484e8099037600b431883b0805b01cc3758679164223443ee802c80c300a402bc63105f900a600e8029012e029a02ac0030f124efc03b8f43010d00a60018097003a0254001809700ae00741c08789064e02a448280b3013a00a402a8107114a229c427806f0b3e06cc48b40298006008c0ee80610d5e1f24202843b0b3e20a442788d30052018a059c003120a0c9c3c48a35053610ec2f68f2b28f2213c0cd95ce8157))) (q (q (ReplayFast.packedGroup 6 0x14041801b0f5e00943ce8009000a020c00e870d0d221e3c028804300522a7469a8dd30af21aac03e856d05ae00bc1328e7327a900a617380050012004c71688d10e4e19e40ae4025800e0b9c00280090002006c38680830c2e1a443c785d3002605641748b87081a4b8c96f8aa3153a20a443289b7138a3dfc1f585d90502014402180c50fb6077c66587d50172079c06a80df0469006e069879c802b001c17389d115462ac477482b08027001c17380050fda008c2e94011800a0b9c00385d310061a0c70240098002001401182da800f0004002867e8003008c00282e700021e742bc80110012001c3d786170c5e005c311805500c100460028579120a185c00480070bf200043ce862f008206ec31191dd0f0e383c00a86ab0022212c6f790db0302066c41484bf00ee0502008c00500021e7402085790c2e18bc31185ef037647747658e0f0f0e02cc4828009000e211c00d8fc9070a0362004c0050a6e001400980110e1a1e74004857880270b9c002801100020bb47ce857900c214da008c2e7000a0044003868311a22a8c00980250c45004e0028a1700261b6c52480110ba600040c793990e61009602e800080270b9c00280070d0617e40008f9d00b635cc31188030c821864393879d0192193a008c00500020bb402d8536800f1e74002861701620b9c00281030af21b2c008870d00020154398806100120afc003800505ce274442586db0f5e1a4430b85f70e1a174c00984e50c22292c97092a9107e20f435f83d880270014173884b0db61ebc34886170e1a174c0098b2125c22a8c3108a49136e36e438b4013800a0b9c4e887af0d22185c38686930d2a004c38b871d048607a412780590a9225c40128ab1156e26dc494804b06d90096002870d0062007a009c00505ce1ebc30b870d148a293c69a8929003e35e47738307107e016432b4007800a0b9c00080550bde1c3400381bd02b23d0c05292de8013001417380010f0e011c01a86c3001205640d880ab25c6144c71140118f3a0b9c00286170af2241400885d30002010405987310026188c6b9876f009202f403b809701520ba42f6856d2b9e1a6c012808f03a9004e02085ef1c1e00fc76580728023001400083a90022022430b9399057a014c03480b0802300143938aa1000200f49f5400f85ce1a347168a4b154a115453081c88003008c00282e713a2175c2e986f500221c3401483df0c2e00042ff86b50d06013c3d880130e621d5c9798a55020a00dc0078ab1155e28846ac89eb242a022c32a865d043a019c32b8a0502f6155c283862a801f0b9c4e880050d06185c35a85ff0bae374c773912f099617d448e8a0115462a743e789e50caa197405d8557001e0262009c2e713a20014008870d0ba6185c00086b50d06013c2bc85d70c5e188c2f7802907be1bd43d080130b363b8401c8405083e10845588aaf0fba1fdc2db87cf13d64db44b48655023602ec1fe812702e21e740268488802720a43ce82e7000a185c00086b50ba61a0c3178623009e15e401480b5018a3d0c1bf4001800a0b9c30b802907be004438685d70ba61bd402b86db0002004c01d87310eae4bcc52a810500c6013c5908aa31cae187c69d406385ce274434a80590b1a2654031821e807700ec3ce405985ce27443498374807700142eb802900ae000430b85d300264ad43118579016a1a6401d4057800e15e201bc72910822ac45578e5713d639b43994029800a0b9c02b873102b2004438685d30c2e322c17389d1000a185c2fb85d70eae1bd4082870d14aa056401487b1006e0c4c96e8d6710821afc5518aa5153a17ac3e78e69140a0d0443980590ab2139426b4037800a0b9c4e885d70eae1bd4082861714aa4bcc34a8565006e018e35f86bd0cad00de4e882e7000a175c3ab86f5020a4bcc34a854913fe185c2fb80290f6243a45588aaf0c22292472b87cf215e18a41a080370ab2458a02bc79d000a0b9c4e8857900221c340ac845d081a175c2e986f50c2e17dc02b82e910c608043e78a9d0d7e1af44e48ab1246a022c1f5885b043a0b8432b4057800a0134058403b8bde1e844e080510a8a13642268deb0cdd00a600282e70002004c9714011800a174c2eb80110af2241401d80570e621d5c30b86b500521b6c009806b000a1cc403b80410376039425f869108aa493475a4029800a185c31786230f3a006e00d85ef00ee24140208d7b1c1e059400a85cd0b8a00a47c6807101b5015e0028077120a028444285d88077001417389d10af200442eb85d30dea056434185f900ae1cc43ab86170d6a18bc311803b0f3a018c174886302821f3c5228841108628b486089d714761952031c5ef120a35ec0318e0e807700144e882e70bae174c3ab85f90d061bd436d8001022a004c4778341067e291454e90c11d2600ec4cf406381260ea448280631e861b5c30380951e7202042e286d080c70ea404d85910fa5015e00280110af2175c30b86b50c5e015c311804d0f39015e00282e713a217e42e986f505d22694516868302b2050432a88291082210c08f81230f92195c311821d0eaa340a027c00505ce1b6c00983648023001417389d10bae174c37a8579009e001c36d80010026015c34880630e621d5c75a8a5314ae291c52e8fed1566226c74987c50f8e078c27282810022037450284550992) (ReplayFast.packedGroup 5 0x2b6c16b80e10492144c0738262802f0024005805f01a61e3c03b80cd010201cc0618677010e2a6c2b482f6802b002c17389d10026001c002800d0002212c2e980110d2202448098469155e0f8c52586a91ab229742bd94950d9a33fc20b854905161f32008c02300260b9c0048005002a1c3400880170016001400082e713a2003400385d301221cc4334830d23f62d9473f8a7508ca119c20f842114ba29a48fe401180160014000800d000e0b9c4e880150e1a212c2e980910c2e00443988669061a2d940828e7f29a211940c2841f08421af456b40118016004c1738007001a000400480050022024400a85790ba602dc053802508aa1a645258df90d5219e455885470ce229248e789130602188a00ac01305ce001c0068005002a485454e8d35239a185a00ac009001600041d48011268a08c423a809d00ee009ca1f939d015e01fc93280e10512465c8fb80808023008c005800502b2212c000800b000a001c17389d1001a004c04886170bee0f8c65780ad1bf20ac45518aa5134a29841f287c6801b002c00286da8017008c0028537000e27441738005001a174c00580190e610036002800705ce00442e9800b0e62005438685790036115400682bf11b6101400e807321560a6415082d700f900760048853001200048aa829f20de077c3ed80e103ce332411a400d800a002423f87d700e6145442885e30019006e00080050012001c173800b0e620c3433485d3024a20a47ec81db1cfd00560048011005615e2008c0050a6e001400389d105ce174c0058731002a004400cc0210c2d00560008007000a0b9c0ac85d30fda002c33487310e1a0acc22e8b87081a0c345528aa914f224a45b0849b0ba2067c2bc855b25bd0046000800505ce2744003852102b2174c3f6800b0cd21cc43d886170bee032c008869105d211a42bc86cb002a2ac45578ab3136e26946ac89c714f21be437d8cbd006640b4366898d0cda159414780ed07e63edc1b48121048a052a00ac00105ce2744002800708d2002c33485d30fda1cc406585f71dd232bc2f882b1002a282c5528a9d149226dc4d28a791cd21be41678fb706d2091412088790e3e13ac2ed401180120ea42bc802d1e72062c06b8e5d057a473c03980190cee08fc022400b80460004002800713a20b9c009823d0f62174c00e80290d2217e4341921515462a9454e8a49142e29e469a89e5247e002c00d86230cce200c81f801102ea186437d89771402047404280650d6d006e1738005003a004c90a8a9d1a6a00a4348801b0e1a442c30b402980120b9c0028013002f029c22a80170c2d009600480050fae029a00ec3d10012)) (q (ReplayFast.packedGroup 3 0x14003801305ce00344e880030022024401c86b90d221a0c525846f0d7617d490a8aa514c2174c42591fd06c20692001c023000a002c00082e713a20034009800700221a4404885d3109600540ac80030e1a1ebc00f8a4b0d522ac4557857b1492356452e91d3292a33fc202842105021634855899505a60a3467881c70c161c72001c00b000a00041738013001a001c00a81591096174c24680090e6219a4082800303d2003c5528a9d14c234d4077400f800a0034005800105ce27442e98b75292a1a5406040098016004c0028001001a185c00a815900ee0244425800f0e4e02c40048001001601dc00b806f00da) (ReplayFast.packedGroup 0 0x1180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473943 : (runProg 6 (evenMask 217) (s2473943,get4 s2473943 0) p2473943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h42 h44 h58 h59 h61 h63 h64 h107 h122 h127
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473943 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2781,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3663,Z894,Z894⟩,⟨(R (R Z1479 u89 89) u125 125),Z4086,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3837,Z1004,Z1004⟩,Z1572,(R u42 Z2334 42)⟩,⟨⟨(R Z526 u107 107),Z3308,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1168,Z3936,Z1168,Z1168⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u6 Z1920 6),Z2676⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2802,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3719,Z925,Z925⟩,⟨Z1497,Z4106,Z1497,Z1497⟩,(R u44 Z2177 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3875,Z1048,Z1048⟩,Z1615,Z2369⟩,⟨⟨Z592,Z3331,Z592,Z592⟩,⟨Z1200,Z3955,Z1200,Z1200⟩,Z1799,(R u122 Z2578 122)⟩,⟨⟨Z745,Z3553,Z745,Z745⟩,⟨Z1391,Z4030,Z1391,Z1391⟩,Z1952,Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z953,Z3767,Z953,Z953⟩,⟨Z1522,Z4134,Z1522,Z1522⟩,(R u44 (R u42 Z2234 42) 44)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3902,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2404⟩,⟨⟨(R Z628 u69 69),Z3382,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z3973,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1849 u108 108),Z2630⟩,⟨⟨Z789,Z3583,Z789,Z789⟩,⟨Z1411,Z4049,Z1411,Z1411⟩,(R u71 Z1994 71),Z2713⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2860,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3806,Z978,Z978⟩,⟨Z1540,Z4153,Z1540,Z1540⟩,(R Z2300 u61 61)⟩,⟨⟨(R Z472 u106 106),(R u122 Z3202 122),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1126 7),(R Z3920 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2475⟩,⟨⟨(R u70 Z668 70),Z3437,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1327,Z3992,Z1327,Z1327⟩,Z1881,Z2656⟩,⟨⟨Z847,Z3617,Z847,Z847⟩,⟨Z1429,Z4068,Z1429,Z1429⟩,Z2039,Z2755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,Z3686,Z898,Z898⟩,⟨Z1483,(R Z4092 u107 107),Z1483,Z1483⟩,(R u44 (R u42 Z2121 42) 44)⟩,⟨⟨(R u71 Z301 71),Z2895,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3854,Z1019,Z1019⟩,(R Z1585 u127 127),Z2339⟩,⟨⟨Z559,(R Z3312 u127 127),Z559,Z559⟩,⟨Z1176,Z3943,Z1176,Z1176⟩,Z1763,Z2541⟩,⟨⟨(R u71 Z714 71),Z3512,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z4017,Z1379,Z1379⟩,(R u6 Z1925 6),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2806,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3733,Z931,Z931⟩,⟨Z1505,Z4110,Z1505,Z1505⟩,Z2188⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3879,Z1057,Z1057⟩,Z1620,(R Z2381 u106 106)⟩,⟨⟨(R Z602 u5 5),Z3339,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z3961,Z1210,Z1210⟩,(R u44 Z1817 44),(R u122 Z2584 122)⟩,⟨⟨Z761,Z3564,Z761,Z761⟩,⟨Z1395,Z4035,Z1395,Z1395⟩,(R u7 Z1967 7),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z3778,Z958,Z958⟩,⟨Z1528,Z4138,Z1528,Z1528⟩,(R u44 (R u42 Z2238 42) 44)⟩,⟨⟨Z421,Z3096,Z421,Z421⟩,⟨(R u70 Z1099 70),Z3906,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u6 Z641 6),Z3388,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1277,Z3979,Z1277,Z1277⟩,Z1857,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z800 1),Z3593,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1415,Z4054,Z1415,Z1415⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2866,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z3816,Z984,Z984⟩,⟨(R u63 Z1547 63),Z4158,(R u63 Z1547 63),(R u63 Z1547 63)⟩,Z2306⟩,⟨⟨Z481,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z481,Z481⟩,⟨(R u71 Z1139 71),Z3924,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u42 Z1707 42),(R Z2482 u108 108)⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1345 u59 59),Z3998,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1889,Z2660⟩,⟨⟨Z858,Z3625,Z858,Z858⟩,⟨Z1442,Z4072,Z1442,Z1442⟩,Z2048,Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3696,Z905,Z905⟩,⟨Z1487,Z4096,Z1487,Z1487⟩,(R u44 (R u42 Z2128 42) 44)⟩,⟨⟨(R u71 Z309 71),Z2899,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,Z1592,Z2345⟩,⟨⟨(R Z575 u108 108),Z3317,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1186,Z3947,Z1186,Z1186⟩,Z1773,Z2551⟩,⟨⟨(R u71 Z723 71),Z3521,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1383,(R Z4022 u107 107),Z1383,Z1383⟩,(R u70 Z1940 70),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2813,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3741,Z939,Z939⟩,⟨Z1511,(R Z4125 u107 107),Z1511,Z1511⟩,(R u44 (R u42 Z2226 42) 44)⟩,⟨⟨(R u1 Z373 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3883,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,(R u63 Z2390 63)⟩,⟨⟨Z612,Z3353,Z612,Z612⟩,⟨(R u57 Z1220 57),Z3965,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1829,Z2607⟩,⟨⟨Z772,Z3570,Z772,Z772⟩,⟨Z1403,Z4040,Z1403,Z1403⟩,(R u7 Z1974 7),Z2700⟩⟩,⟨⟨⟨Z187,Z2844,Z187,Z187⟩,⟨Z966,Z3784,Z966,Z966⟩,⟨Z1532,Z4143,Z1532,Z1532⟩,Z2276⟩,⟨⟨Z433,(R (R (R Z3179 u58 58) u61 61) u64 64),Z433,Z433⟩,⟨Z1105,Z3910,Z1105,Z1105⟩,(R u1 Z1655 1),(R u44 Z2446 44)⟩,⟨⟨(R u6 Z648 6),Z3408,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z3983,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1866,Z2648⟩,⟨⟨(R u1 Z808 1),Z3603,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1419,Z4058,Z1419,Z1419⟩,Z2011,Z2742⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2881 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3825,Z995,Z995⟩,⟨(R u63 Z1553 63),Z4163,(R u63 Z1553 63),(R u63 Z1553 63)⟩,(R Z2324 u105 105)⟩,⟨⟨Z495,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z495,Z495⟩,⟨(R u71 Z1148 71),Z3928,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1722,(R Z2486 u108 108)⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨Z1353,Z4002,Z1353,Z1353⟩,(R Z1900 u69 69),Z2664⟩,⟨⟨Z868,Z3635,Z868,Z868⟩,⟨(R Z1453 u61 61),Z4077,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2059,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2796,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3712,Z916,Z916⟩,⟨Z1492,Z4100,Z1492,Z1492⟩,(R (R u42 Z2142 42) u58 58)⟩,⟨⟨(R u71 Z313 71),Z2904,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3866,Z1039,Z1039⟩,(R Z1610 u64 64),Z2358⟩,⟨⟨(R Z579 u108 108),Z3321,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1193,Z3951,Z1193,Z1193⟩,(R Z1794 u107 107),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1387,Z4026,Z1387,Z1387⟩,(R u70 Z1947 70),Z2688⟩⟩,⟨⟨⟨Z88,Z2818,Z88,Z88⟩,⟨Z949,Z3759,Z949,Z949⟩,⟨Z1517,(R Z4129 u107 107),Z1517,Z1517⟩,(R u44 Z2230 44)⟩,⟨⟨(R u1 Z383 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3895,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1630,(R u63 Z2396 63)⟩,⟨⟨Z619,Z3375,Z619,Z619⟩,⟨(R u57 Z1229 57),Z3969,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1841,(R Z2619 u59 59)⟩,⟨⟨Z781,Z3577,Z781,Z781⟩,⟨Z1407,Z4044,Z1407,Z1407⟩,Z1979,Z2706⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2856 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3795,Z974,Z974⟩,⟨Z1536,Z4148,Z1536,Z1536⟩,Z2287⟩,⟨⟨Z448,(R (R Z3184 u58 58) u64 64),Z448,Z448⟩,⟨(R u7 Z1118 7),Z3914,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨Z656,Z3417,Z656,Z656⟩,⟨(R u122 Z1313 122),Z3987,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R Z1876 u5 5),Z2652⟩,⟨⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1424,Z4063,Z1424,Z1424⟩,Z2028,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2885 u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3829,Z1000,Z1000⟩,Z1563,Z2329⟩,⟨⟨Z506,Z3304,Z506,Z506⟩,⟨(R u71 Z1155 71),Z3932,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3491,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4007,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2668⟩,⟨⟨Z878,Z3645,Z878,Z878⟩,⟨Z1468,Z4082,Z1468,Z1468⟩,(R u57 (R u42 Z2070 42) 57),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z3668,Z895,Z895⟩,⟨(R (R Z1480 u89 89) u125 125),Z4087,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1006,Z3839,Z1006,Z1006⟩,(R Z1582 u127 127),(R u42 Z2335 42)⟩,⟨⟨Z527,Z3309,Z527,Z527⟩,⟨Z1170,Z3939,Z1170,Z1170⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3505,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1376,Z4012,Z1376,Z1376⟩,(R u6 Z1921 6),Z2677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3721,Z926,Z926⟩,⟨Z1499,Z4107,Z1499,Z1499⟩,(R u44 Z2179 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3876,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1616,Z2371⟩,⟨⟨Z596,Z3333,Z596,Z596⟩,⟨Z1202,Z3956,Z1202,Z1202⟩,Z1800,(R u122 Z2581 122)⟩,⟨⟨Z749,Z3555,Z749,Z749⟩,⟨Z1392,Z4032,Z1392,Z1392⟩,Z1958,Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2824 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z955,Z3773,Z955,Z955⟩,⟨Z1523,Z4135,Z1523,Z1523⟩,(R u44 (R u42 Z2235 42) 44)⟩,⟨⟨(R u65 Z399 65),(R u122 Z3089 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3903,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2410⟩,⟨⟨Z633,Z3384,Z633,Z633⟩,⟨Z1237,Z3974,Z1237,Z1237⟩,(R Z1850 u108 108),Z2639⟩,⟨⟨Z792,Z3585,Z792,Z792⟩,⟨Z1412,Z4050,Z1412,Z1412⟩,(R u71 Z1997 71),Z2716⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2862,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3808,Z981,Z981⟩,⟨(R u63 Z1541 63),Z4154,(R u63 Z1541 63),(R u63 Z1541 63)⟩,(R Z2301 u61 61)⟩,⟨⟨(R Z473 u106 106),(R u122 Z3203 122),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1127 7),Z3921,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,Z2476⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1328,(R Z3995 u107 107),Z1328,Z1328⟩,Z1883,Z2657⟩,⟨⟨Z849,Z3619,Z849,Z849⟩,⟨Z1433,Z4069,Z1433,Z1433⟩,Z2042,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z3689,Z900,Z900⟩,⟨Z1484,Z4093,Z1484,Z1484⟩,(R u42 Z2122 42)⟩,⟨⟨(R u71 Z302 71),Z2896,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3858,Z1022,Z1022⟩,(R Z1586 u127 127),(R u42 Z2340 42)⟩,⟨⟨Z561,(R Z3313 u127 127),Z561,Z561⟩,⟨Z1178,Z3944,Z1178,Z1178⟩,Z1768,Z2545⟩,⟨⟨(R u71 Z717 71),Z3515,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1380,Z4018,Z1380,Z1380⟩,Z1926,Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2807,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3735,Z933,Z933⟩,⟨Z1508,Z4111,Z1508,Z1508⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,Z2382⟩,⟨⟨(R Z604 u5 5),Z3341,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1212,Z3962,Z1212,Z1212⟩,Z1822,(R Z2590 u113 113)⟩,⟨⟨Z766,Z3566,Z766,Z766⟩,⟨Z1396,Z4036,Z1396,Z1396⟩,(R u7 Z1968 7),Z2697⟩⟩,⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z960,Z3780,Z960,Z960⟩,⟨Z1529,Z4140,Z1529,Z1529⟩,(R u44 (R u42 Z2239 42) 44)⟩,⟨⟨Z424,(R (R Z3103 u108 108) u123 123),Z424,Z424⟩,⟨(R u70 Z1100 70),Z3907,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨(R u6 Z642 6),Z3390,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1281,Z3980,Z1281,Z1281⟩,Z1858,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1416,Z4055,Z1416,Z1416⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2871,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3817,Z986,Z986⟩,⟨(R u63 Z1549 63),Z4159,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2311⟩,⟨⟨Z484,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z484,Z484⟩,⟨(R u71 Z1142 71),Z3925,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u42 Z1710 42),(R Z2483 u108 108)⟩,⟨⟨(R u70 Z677 70),Z3456,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1346 u59 59),Z3999,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1890,Z2661⟩,⟨⟨Z860,Z3627,Z860,Z860⟩,⟨(R Z1450 u61 61),Z4073,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2049,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3707,Z907,Z907⟩,⟨Z1488,Z4097,Z1488,Z1488⟩,(R u44 (R u42 Z2130 42) 44)⟩,⟨⟨(R u71 Z310 71),Z2901,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3862,Z1034,Z1034⟩,Z1598,(R u42 Z2346 42)⟩,⟨⟨(R Z576 u108 108),Z3318,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1187,Z3948,Z1187,Z1187⟩,Z1775,Z2554⟩,⟨⟨(R u71 Z726 71),Z3522,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1384,Z4023,Z1384,Z1384⟩,(R u70 Z1941 70),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3752,Z942,Z942⟩,⟨Z1512,(R Z4126 u107 107),Z1512,Z1512⟩,(R u44 (R u42 Z2227 42) 44)⟩,⟨⟨(R u1 Z376 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3884,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,(R u63 Z2392 63)⟩,⟨⟨Z613,Z3357,Z613,Z613⟩,⟨(R u57 Z1223 57),Z3966,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1831,(R Z2615 u59 59)⟩,⟨⟨Z775,Z3572,Z775,Z775⟩,⟨Z1404,Z4041,Z1404,Z1404⟩,(R u7 Z1976 7),Z2701⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨Z969,Z3786,Z969,Z969⟩,⟨Z1533,Z4144,Z1533,Z1533⟩,Z2278⟩,⟨⟨(R u42 Z437 42),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1110,Z3911,Z1110,Z1110⟩,(R u1 Z1656 1),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3410,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z3984,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1869,Z2649⟩,⟨⟨(R u1 Z809 1),Z3608,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1420,Z4059,Z1420,Z1420⟩,Z2019,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2882,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z3826,Z996,Z996⟩,⟨Z1555,Z4165,Z1555,Z1555⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z496,Z3301,Z496,Z496⟩,⟨(R u71 Z1150 71),Z3929,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R Z2487 u108 108)⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1354,Z4003,Z1354,Z1354⟩,(R Z1901 u69 69),Z2665⟩,⟨⟨Z872,Z3641,Z872,Z872⟩,⟨(R Z1454 u61 61),Z4078,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2060,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3713,Z919,Z919⟩,⟨Z1493,(R Z4103 u107 107),Z1493,Z1493⟩,(R u44 Z2171 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3868,Z1041,Z1041⟩,(R Z1611 u64 64),Z2359⟩,⟨⟨Z580,Z3325,Z580,Z580⟩,⟨Z1194,Z3952,Z1194,Z1194⟩,(R Z1796 u107 107),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3547,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1388,Z4027,Z1388,Z1388⟩,(R u70 Z1949 70),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2819,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3762,Z950,Z950⟩,⟨Z1518,(R Z4130 u107 107),Z1518,Z1518⟩,(R u44 Z2231 44)⟩,⟨⟨(R u1 Z385 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z3896,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,(R u63 Z2398 63)⟩,⟨⟨Z622,Z3376,Z622,Z622⟩,⟨(R u57 Z1231 57),Z3970,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1846 u108 108),(R Z2620 u59 59)⟩,⟨⟨Z784,Z3578,Z784,Z784⟩,⟨Z1408,Z4045,Z1408,Z1408⟩,(R u71 Z1988 71),Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2857 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3801,Z975,Z975⟩,⟨Z1537,Z4149,Z1537,Z1537⟩,Z2289⟩,⟨⟨Z450,(R u122 Z3197 122),Z450,Z450⟩,⟨(R u7 Z1120 7),Z3915,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨(R u70 Z661 70),Z3422,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u122 Z1315 122),Z3989,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R Z1878 u5 5),Z2653⟩,⟨⟨(R u65 Z830 65),Z3614,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1425,Z4064,Z1425,Z1425⟩,Z2033,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2886,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3830,Z1001,Z1001⟩,Z1565,(R u42 Z2330 42)⟩,⟨⟨Z512,Z3305,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3933,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u106 106),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3495,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4008,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1914 6),Z2673⟩,⟨⟨Z882,Z3651,Z882,Z882⟩,⟨(R (R Z1476 u89 89) u125 125),Z4083,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 (R u42 Z2072 42) 57),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z3670,Z896,Z896⟩,⟨Z1481,Z4088,Z1481,Z1481⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 Z297 7),Z2891,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3840,Z1009,Z1009⟩,(R Z1583 u127 127),(R u42 Z2336 42)⟩,⟨⟨Z548,Z3310,Z548,Z548⟩,⟨Z1172,Z3941,Z1172,Z1172⟩,Z1758,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z706 7),Z3509,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1377,Z4015,Z1377,Z1377⟩,(R u6 Z1923 6),Z2678⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2804,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3722,Z928,Z928⟩,⟨Z1500,Z4108,Z1500,Z1500⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3877,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,(R Z2377 u106 106)⟩,⟨⟨Z599,Z3335,Z599,Z599⟩,⟨Z1204,(R Z3959 u107 107),Z1204,Z1204⟩,(R u44 Z1804 44),(R u122 Z2582 122)⟩,⟨⟨Z758,Z3557,Z758,Z758⟩,⟨Z1393,Z4033,Z1393,Z1393⟩,(R u7 Z1962 7),Z2694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z3775,Z956,Z956⟩,⟨Z1525,Z4136,Z1525,Z1525⟩,(R u44 (R u42 Z2236 42) 44)⟩,⟨⟨(R u65 Z405 65),(R u122 Z3091 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3904,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,Z2412⟩,⟨⟨(R u6 Z635 6),Z3385,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1269,Z3975,Z1269,Z1269⟩,(R Z1851 u108 108),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3589,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1413,Z4051,Z1413,Z1413⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2863,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3810,Z982,Z982⟩,⟨(R u63 Z1543 63),Z4155,(R u63 Z1543 63),(R u63 Z1543 63)⟩,(R Z2302 u61 61)⟩,⟨⟨Z474,(R Z3208 u125 125),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3922,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u42 Z1701 42),Z2477⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1334,(R Z3996 u107 107),Z1334,Z1334⟩,Z1884,Z2658⟩,⟨⟨Z854,Z3620,Z854,Z854⟩,⟨Z1439,Z4070,Z1439,Z1439⟩,Z2043,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2788,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3690,Z902,Z902⟩,⟨Z1485,Z4094,Z1485,Z1485⟩,(R u42 Z2124 42)⟩,⟨⟨(R u71 Z303 71),Z2897,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3859,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,(R u42 Z2341 42)⟩,⟨⟨Z570,(R Z3314 u127 127),Z570,Z570⟩,⟨Z1181,Z3945,Z1181,Z1181⟩,Z1769,Z2547⟩,⟨⟨(R u71 Z720 71),Z3517,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1381,Z4019,Z1381,Z1381⟩,(R u70 Z1935 70),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2808 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3737,Z935,Z935⟩,⟨Z1509,(R Z4123 u107 107),Z1509,Z1509⟩,(R u44 (R u42 Z2224 42) 44)⟩,⟨⟨Z368,(R u57 Z2928 57),Z368,Z368⟩,⟨(R u6 Z1065 6),Z3881,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1624,(R u63 Z2385 63)⟩,⟨⟨Z609,Z3351,Z609,Z609⟩,⟨Z1213,Z3963,Z1213,Z1213⟩,Z1826,Z2594⟩,⟨⟨Z769,Z3568,Z769,Z769⟩,⟨Z1400,(R Z4038 u107 107),Z1400,Z1400⟩,(R u7 Z1971 7),Z2698⟩⟩,⟨⟨⟨Z161,Z2838,Z161,Z161⟩,⟨Z962,Z3782,Z962,Z962⟩,⟨Z1530,Z4141,Z1530,Z1530⟩,(R u44 Z2240 44)⟩,⟨⟨(R u42 Z428 42),Z3158,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1102 70),Z3908,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2437⟩,⟨⟨(R u6 Z644 6),Z3401,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z3981,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1860,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1417,Z4056,Z1417,Z1417⟩,(R u71 Z2004 71),Z2729⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2872,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3823,Z992,Z992⟩,⟨(R u63 Z1550 63),Z4160,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2317⟩,⟨⟨Z490,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z490,Z490⟩,⟨(R u71 Z1144 71),Z3926,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1716,(R Z2484 u108 108)⟩,⟨⟨(R u70 Z679 70),Z3467,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1347 u59 59),Z4000,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1892,Z2662⟩,⟨⟨Z863,Z3632,Z863,Z863⟩,⟨(R Z1451 u61 61),Z4074,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2051,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z3708,Z911,Z911⟩,⟨Z1490,Z4098,Z1490,Z1490⟩,(R u44 (R u42 Z2132 42) 44)⟩,⟨⟨(R u71 Z311 71),Z2902,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3863,Z1035,Z1035⟩,Z1608,(R u42 Z2348 42)⟩,⟨⟨(R Z577 u108 108),Z3319,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1190,Z3949,Z1190,Z1190⟩,Z1778,Z2560⟩,⟨⟨(R u71 Z727 71),Z3524,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1385,Z4024,Z1385,Z1385⟩,(R u70 Z1944 70),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3756,Z945,Z945⟩,⟨Z1513,(R Z4127 u107 107),Z1513,Z1513⟩,(R u44 Z2228 44)⟩,⟨⟨(R u1 Z379 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,(R u63 Z2394 63)⟩,⟨⟨Z616,Z3372,Z616,Z616⟩,⟨(R u57 Z1225 57),Z3967,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,(R Z2616 u59 59)⟩,⟨⟨Z777,Z3574,Z777,Z777⟩,⟨Z1405,Z4042,Z1405,Z1405⟩,(R u7 Z1977 7),Z2703⟩⟩,⟨⟨⟨Z189,(R Z2853 u127 127),Z189,Z189⟩,⟨Z972,Z3787,Z972,Z972⟩,⟨Z1534,Z4145,Z1534,Z1534⟩,Z2280⟩,⟨⟨(R u42 Z440 42),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1113 7),Z3912,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),Z2463⟩,⟨⟨(R u6 Z651 6),Z3413,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z3985,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1874 u5 5),Z2650⟩,⟨⟨(R u1 Z811 1),Z3610,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1421,Z4060,Z1421,Z1421⟩,Z2023,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2883 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3827,Z998,Z998⟩,Z1561,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3930,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3488,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1365,Z4004,Z1365,Z1365⟩,Z1905,Z2666⟩,⟨⟨Z873,Z3642,Z873,Z873⟩,⟨Z1457,(R Z4080 u107 107),Z1457,Z1457⟩,Z2061,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3716,Z921,Z921⟩,⟨Z1494,Z4104,Z1494,Z1494⟩,(R u44 Z2172 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3873,Z1043,Z1043⟩,(R Z1612 u64 64),Z2363⟩,⟨⟨Z586,Z3327,Z586,Z586⟩,⟨Z1196,Z3953,Z1196,Z1196⟩,(R Z1797 u107 107),(R Z2566 u58 58)⟩,⟨⟨Z735,Z3550,Z735,Z735⟩,⟨Z1389,Z4028,Z1389,Z1389⟩,(R u70 Z1950 70),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3763,Z951,Z951⟩,⟨Z1519,Z4132,Z1519,Z1519⟩,(R u44 Z2232 44)⟩,⟨⟨(R u1 Z386 1),(R u122 (R Z2998 u106 106) 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,(R u63 Z2399 63)⟩,⟨⟨Z625,Z3378,Z625,Z625⟩,⟨(R u57 Z1232 57),Z3971,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1847 u108 108),Z2626⟩,⟨⟨Z786,Z3579,Z786,Z786⟩,⟨Z1409,Z4046,Z1409,Z1409⟩,(R u71 Z1991 71),Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2858 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3803,Z976,Z976⟩,⟨(R u63 Z1538 63),Z4150,(R u63 Z1538 63),(R u63 Z1538 63)⟩,(R Z2297 u61 61)⟩,⟨⟨Z459,Z3199,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨(R u70 Z664 70),Z3425,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1316 u89 89),Z3990,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1879,Z2654⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3615,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1427,Z4065,Z1427,Z1427⟩,Z2034,Z2753⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2887,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3833,Z1002,Z1002⟩,Z1566,Z2332⟩,⟨⟨(R Z522 u107 107),Z3306,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1158,Z3934,Z1158,Z1158⟩,(R Z1744 u106 106),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3498,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1373 u123 123),Z4009,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1915 6),Z2674⟩,⟨⟨Z884,Z3658,Z884,Z884⟩,⟨(R (R Z1477 u89 89) u125 125),Z4084,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 (R u42 Z2074 42) 57),Z2777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2785,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,Z3677,Z897,Z897⟩,⟨Z1482,Z4090,Z1482,Z1482⟩,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2892,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3841,Z1013,Z1013⟩,(R Z1584 u127 127),Z2337⟩,⟨⟨Z554,(R Z3311 u127 127),Z554,Z554⟩,⟨Z1174,Z3942,Z1174,Z1174⟩,Z1760,Z2511⟩,⟨⟨Z709,Z3510,Z709,Z709⟩,⟨Z1378,Z4016,Z1378,Z1378⟩,(R u6 Z1924 6),Z2679⟩⟩,⟨⟨⟨Z35,Z2805,Z35,Z35⟩,⟨Z929,Z3725,Z929,Z929⟩,⟨Z1502,Z4109,Z1502,Z1502⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3878,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1619,(R Z2380 u106 106)⟩,⟨⟨(R Z601 u5 5),Z3337,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,(R Z3960 u107 107),Z1207,Z1207⟩,Z1806,Z2583⟩,⟨⟨Z760,Z3563,Z760,Z760⟩,⟨Z1394,Z4034,Z1394,Z1394⟩,(R u7 Z1965 7),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3776,Z957,Z957⟩,⟨Z1526,Z4137,Z1526,Z1526⟩,(R u44 (R u42 Z2237 42) 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3093 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z3905,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u6 Z638 6),Z3386,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1275,Z3976,Z1275,Z1275⟩,Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3591,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1414,(R Z4053 u107 107),Z1414,Z1414⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2865,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z3811,Z983,Z983⟩,⟨(R u63 Z1544 63),Z4156,(R u63 Z1544 63),(R u63 Z1544 63)⟩,Z2304⟩,⟨⟨Z477,(R u63 Z3231 63),Z477,Z477⟩,⟨(R u7 Z1130 7),Z3923,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1705,Z2481⟩,⟨⟨(R u70 Z674 70),Z3445,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1344 u59 59),Z3997,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1886,Z2659⟩,⟨⟨Z856,Z3623,Z856,Z856⟩,⟨Z1440,Z4071,Z1440,Z1440⟩,Z2045,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2790,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z3691,Z903,Z903⟩,⟨Z1486,Z4095,Z1486,Z1486⟩,(R u42 Z2126 42)⟩,⟨⟨(R u71 Z308 71),Z2898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3860,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,(R u42 Z2342 42)⟩,⟨⟨Z574,(R Z3315 u127 127),Z574,Z574⟩,⟨Z1184,Z3946,Z1184,Z1184⟩,Z1771,Z2548⟩,⟨⟨(R u71 Z721 71),Z3519,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1382,Z4020,Z1382,Z1382⟩,(R u70 Z1938 70),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3739,Z937,Z937⟩,⟨Z1510,(R Z4124 u107 107),Z1510,Z1510⟩,(R u44 (R u42 Z2225 42) 44)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3882,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1625,(R u63 Z2388 63)⟩,⟨⟨Z610,Z3352,Z610,Z610⟩,⟨Z1214,Z3964,Z1214,Z1214⟩,Z1828,Z2595⟩,⟨⟨Z771,Z3569,Z771,Z771⟩,⟨Z1402,Z4039,Z1402,Z1402⟩,(R u7 Z1973 7),Z2699⟩⟩,⟨⟨⟨Z163,Z2839,Z163,Z163⟩,⟨Z964,Z3783,Z964,Z964⟩,⟨Z1531,Z4142,Z1531,Z1531⟩,(R u44 Z2248 44)⟩,⟨⟨(R u42 Z431 42),Z3178,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1103 70),Z3909,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),(R u44 Z2440 44)⟩,⟨⟨(R u6 Z647 6),Z3403,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z3982,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1864,Z2647⟩,⟨⟨(R u1 Z806 1),Z3602,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1418,Z4057,Z1418,Z1418⟩,Z2005,Z2736⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2880 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z3824,Z994,Z994⟩,⟨(R u63 Z1552 63),Z4162,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z493,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z493,Z493⟩,⟨(R u71 Z1146 71),Z3927,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,Z2485⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨(R Z1348 u59 59),Z4001,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1895,Z2663⟩,⟨⟨Z866,Z3633,Z866,Z866⟩,⟨(R Z1452 u61 61),Z4075,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2054,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3710,Z913,Z913⟩,⟨Z1491,Z4099,Z1491,Z1491⟩,(R u42 Z2135 42)⟩,⟨⟨(R u71 Z312 71),Z2903,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3864,Z1037,Z1037⟩,(R Z1609 u64 64),Z2357⟩,⟨⟨(R Z578 u108 108),Z3320,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1191,Z3950,Z1191,Z1191⟩,Z1784,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1386,Z4025,Z1386,Z1386⟩,(R u70 Z1946 70),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3757,Z947,Z947⟩,⟨Z1516,(R Z4128 u107 107),Z1516,Z1516⟩,(R u44 Z2229 44)⟩,⟨⟨(R u1 Z382 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,Z2395⟩,⟨⟨Z618,Z3373,Z618,Z618⟩,⟨(R u57 Z1226 57),Z3968,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,(R Z2618 u59 59)⟩,⟨⟨Z778,Z3575,Z778,Z778⟩,⟨Z1406,Z4043,Z1406,Z1406⟩,(R u7 Z1978 7),Z2704⟩⟩,⟨⟨⟨Z190,(R Z2854 u127 127),Z190,Z190⟩,⟨Z973,Z3789,Z973,Z973⟩,⟨Z1535,Z4147,Z1535,Z1535⟩,Z2283⟩,⟨⟨Z442,(R (R Z3183 u58 58) u61 61),Z442,Z442⟩,⟨(R u7 Z1116 7),Z3913,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,Z2464⟩,⟨⟨(R u6 Z653 6),Z3415,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z3986,Z1312,Z1312⟩,(R Z1875 u5 5),Z2651⟩,⟨⟨(R u65 Z821 65),Z3611,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1422,Z4061,Z1422,Z1422⟩,Z2025,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2884 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3828,Z999,Z999⟩,Z1562,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z503,Z3303,Z503,Z503⟩,⟨(R u71 Z1153 71),Z3931,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u106 106),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3489,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4005,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1909 6),Z2667⟩,⟨⟨Z875,Z3644,Z875,Z875⟩,⟨Z1462,Z4081,Z1462,Z1462⟩,(R u57 (R u42 Z2067 42) 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3718,Z924,Z924⟩,⟨Z1496,Z4105,Z1496,Z1496⟩,(R u44 Z2175 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3874,Z1045,Z1045⟩,(R Z1613 u64 64),Z2365⟩,⟨⟨Z590,Z3328,Z590,Z590⟩,⟨Z1198,Z3954,Z1198,Z1198⟩,(R Z1798 u107 107),(R Z2567 u58 58)⟩,⟨⟨Z739,Z3551,Z739,Z739⟩,⟨Z1390,Z4029,Z1390,Z1390⟩,(R u70 Z1951 70),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z3765,Z952,Z952⟩,⟨Z1520,Z4133,Z1520,Z1520⟩,(R u44 Z2233 44)⟩,⟨⟨Z391,Z3052,Z391,Z391⟩,⟨(R u70 Z1089 70),Z3901,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,(R u63 Z2401 63)⟩,⟨⟨(R Z627 u69 69),Z3380,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z3972,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1848,Z2627⟩,⟨⟨Z787,Z3581,Z787,Z787⟩,⟨Z1410,Z4048,Z1410,Z1410⟩,(R u71 Z1993 71),Z2712⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2859,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z3805,Z977,Z977⟩,⟨Z1539,Z4151,Z1539,Z1539⟩,(R Z2299 u61 61)⟩,⟨⟨(R Z469 u106 106),(R u122 Z3201 122),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1124 7),(R Z3919 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨(R u70 Z667 70),Z3427,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z3991,Z1322,Z1322⟩,Z1880,Z2655⟩,⟨⟨Z845,Z3616,Z845,Z845⟩,⟨Z1428,(R Z4067 u107 107),Z1428,Z1428⟩,Z2038,Z2754⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2888,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z3835,Z1003,Z1003⟩,Z1571,Z2333⟩,⟨⟨(R Z525 u107 107),Z3307,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1163,Z3935,Z1163,Z1163⟩,(R Z1745 u106 106),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4010,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1918 6),Z2675⟩,⟨⟨Z892,Z3661,Z892,Z892⟩,⟨(R Z1478 u125 125),Z4085,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2076 57),Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473943 ok2473943)
