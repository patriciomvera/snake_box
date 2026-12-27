import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2470580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595480224) (lf 13134568224772871192612)) (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (lf 128107132035271) (lf 136904835899593)) (node (node (lf 12416458903) (lf 1089543) (lf 12416458903) (lf 12416458903)) (lf 34638441930775) (lf 114912858317001) (lf 141303419363565)) (node (node (lf 15100813471) (lf 1032199) (lf 15100813471) (lf 15100813471)) (lf 33539064504349) (lf 68725718605901) (lf 3449251))) (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 89464347790445215167578120) (lf 1015866) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55530236715075) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 113263389532354) (lf 1941613)) (node (node (lf 87421711769747) (lf 13422862408) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 12470404363979179180050) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 737297) (lf 11476967587) (lf 11476967587)) (lf 105565801316508) (lf 1826911) (lf 3244303))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 66527500755045)) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 15906513101) (lf 132507057823917)) (node (node (lf 12684894365) (lf 1089660) (lf 12684894365) (lf 12684894365)) (lf 12416639157) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 125905424130211) (lf 98967321215016) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 6510338081) (lf 3277083))) (node (node (node (lf 1679505) (lf 3391829) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 16107044954) (lf 11611234469) (lf 11611234469)) (lf 15503777987) (lf 66528037642281)) (node (node (lf 1252017190627065862) (lf 3375485) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 33538661834789) (lf 14027448519) (lf 132507192058031)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 16711688377) (lf 52233044189267) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 105565196386356) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779502624) (lf 1153045214430625952) (lf 3522857)))) (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 128108474179749)) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 16107143280) (lf 7449600047) (lf 7449600047)) (lf 1044949476249747652) (lf 136905372803241)) (node (node (lf 101165137297544) (lf 1187973) (lf 101165137297544) (lf 101165137297544)) (lf 11437260579666835947558) (lf 132506252353743) (lf 132507192074449)) (node (node (lf 123708011454621) (lf 12080021521) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 53332555767837) (lf 3383707))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 12885639232) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 13208364209916567142438)) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 7315497035) (lf 68727060930637)) (node (node (lf 4093878299) (lf 1089626) (lf 4093878299) (lf 4093878299)) (lf 35737953558569) (lf 5704933397) (lf 811059)) (node (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244535) (lf 69825498701855) (lf 3490067))) (node (node (node (lf 13490266249) (lf 3408201) (lf 13490266249) (lf 13490266249)) (node (lf 11745452195) (lf 13422805064) (lf 11745452195) (lf 11745452195)) (lf 8412670170696942895236) (lf 62129454243913)) (node (node (lf 10537312403) (lf 3473779) (lf 10537312403) (lf 10537312403)) (lf 8855234388183685070992) (lf 1695823) (lf 62129856897103)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 1622166) (lf 208915598639164)) (node (node (lf 99517413531813) (lf 109962437656616) (lf 99517413531813) (lf 99517413531813)) (lf 96114251527134608856825886) (lf 141302345490653) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 3227993) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 14966972619) (lf 62129856946281)) (node (node (lf 14966579355) (lf 737287) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 12765570287955625001034) (lf 141303352131776)) (node (node (lf 56628540203047) (lf 123157382692916) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 6913024067) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 13422362682) (lf 22542605918217) (lf 22542605918217)) (lf 5570617411) (lf 127558718357668)) (node (node (lf 139273) (lf 3228003) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 1032316) (lf 16040468655) (lf 16040468655)) (lf 1044949476249747592) (lf 9150666052579048063144)) (node (node (lf 32437673631771) (lf 12080685108) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579116744491030) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 2617548835) (lf 475153) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 68725718556701) (lf 3178765))) (node (node (node (lf 1220741) (lf 3473729) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 131954281152576) (lf 128104447385737) (lf 128104447385737)) (lf 112713432342723) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91880723694654925561987088) (lf 6241755205) (lf 13429734148748914294828)) (node (node (lf 6241394717) (lf 15301910628) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 6241820741) (lf 8121032761)) (node (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211743) (lf 15101321423) (lf 3277077))) (node (node (node (lf 630801) (lf 3195211) (lf 630801) (lf 630801)) (node (lf 4094009387) (lf 126458065109076) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 57731273269289)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 7449747535) (lf 69826438291535)) (node (node (lf 4228128799) (lf 12080021511) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 8120967253) (lf 210015244632158)) (node (node (lf 6641602578041397330052) (lf 125355600674856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105565935550622) (lf 141302345490593) (lf 3162407))) (node (node (node (lf 253959) (lf 3359067) (lf 253959) (lf 253959)) (node (lf 15906349229) (lf 15033401440) (lf 15906349229) (lf 15906349229)) (lf 44535120453641) (lf 132506789404873)) (node (node (lf 1499287) (lf 3383707) (lf 1499287) (lf 1499287)) (lf 11363464596172608667668) (lf 1712209) (lf 62129856913457)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 3219847)) (node (node (lf 96218610196643) (lf 136351522422836) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 57731139264549) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 15301640250) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 61029942616163)) (node (node (lf 1187977) (lf 3424613) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 1486230763086635074) (lf 9150666052578913616040)) (node (node (lf 50031738740763) (lf 1089594) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 5704933443) (lf 132506789224625)) (node (node (lf 2886000675) (lf 13422362641) (lf 2886000675) (lf 2886000675)) (lf 95509714830349899919622172) (lf 123160135106764) (lf 3293453))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 127558852591782)) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 13758980293) (lf 16175177901)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 11511308765289750364200) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 1015825) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 6510338141) (lf 3227927))) (node (node (node (lf 630829) (lf 3211601) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 14228111444) (lf 7315267629) (lf 7315267629)) (lf 13893181639) (lf 66527500738633)) (node (node (lf 14295670933) (lf 3506553) (lf 14295670933) (lf 14295670933)) (lf 3691405331) (lf 6375989319) (lf 16175194343)) (node (node (lf 6375596059) (lf 475143) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 189124053827668) (lf 1720444884026638398)) (node (node (lf 8412526040113757855876) (lf 11275305000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260913) (lf 1013431976714698912) (lf 3375401))) (node (node (node (lf 647199) (lf 3178845) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (lf 99135754491495030974873608) (lf 128108608430249)) (node (node (lf 12282224791) (lf 3506559) (lf 12282224791) (lf 12282224791)) (lf 101167217803412) (lf 62128917192781) (lf 111225344864161882050265136)) (node (node (lf 10625612834976808796176) (lf 16643981319) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026805) (lf 68725987057755) (lf 3293443)) (node (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (lf 141300197630113) (lf 59930162274341) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933327044768) (lf 13134568226422339960868)) (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 15436054630) (lf 7449468971) (lf 7449468971)) (lf 114912455614601) (lf 136904835899561)) (node (node (lf 828750302433935496) (lf 139269) (lf 828750302433935496) (lf 828750302433935496)) (lf 34638307680295) (lf 132505178595533) (lf 132507192107217)) (node (node (lf 123708011454623) (lf 1106046) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 68725718605853) (lf 3482023))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 1032250) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505150531) (lf 13208364209916567371846)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 1679437) (lf 68727060930661)) (node (node (lf 1286173) (lf 14227767301) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 1187930) (lf 11476983971) (lf 11476983971)) (lf 105565801250972) (lf 69825498701915) (lf 3260687))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 131954818023496) (lf 32438613270563) (lf 32438613270563)) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 10182836931262867980292) (lf 3359091) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607917) (lf 14832738501) (lf 1080994217999302828)) (node (node (lf 14832378013) (lf 1032197) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 14966907031) (lf 68726792364093)) (node (node (lf 99517413499043) (lf 100066832859176) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 6510321697) (lf 3178785))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 16643981402) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 62129453998121)) (node (node (lf 1252030384766599174) (lf 3391869) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 29140480991253) (lf 14966989007) (lf 16040911055)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 16711622825) (lf 52233044189211) (lf 141303889133792)) (node (node (lf 56628003282983) (lf 109963242962996) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238511067168) (lf 6913040483) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 12214829110) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 130307497435301)) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 16107159664) (lf 11879702699) (lf 11879702699)) (lf 936859236700815496) (lf 132506789159081)) (node (node (lf 101165808402568) (lf 11274616837) (lf 101165808402568) (lf 101165808402568)) (lf 11437260579666835947542) (lf 123709085556937) (lf 141303419347177)) (node (node (lf 15101075617) (lf 12080783412) (lf 15101075617) (lf 15101075617)) (lf 35738221977629) (lf 68725987057741) (lf 3178761))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 5436448837) (lf 68727060930605)) (node (node (lf 6241361947) (lf 15033171973) (lf 6241361947) (lf 6241361947)) (lf 66524816023607) (lf 51132995625029) (lf 679987)) (node (node (lf 55528088969251) (lf 15302008932) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 69825364451407) (lf 3178773))) (node (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95669055742114) (lf 14227816532) (lf 95669055742114) (lf 95669055742114)) (lf 8412670172895966150788) (lf 62129454243881)) (node (node (lf 12147925139) (lf 3539315) (lf 12147925139) (lf 12147925139)) (lf 8855301943827363070096) (lf 5436465227) (lf 62129856897071)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 12416639145) (lf 14899789974) (lf 1711436585126035516)) (node (node (lf 125905692598437) (lf 116559507521576) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 123710025212065) (lf 3195173))) (node (node (node (lf 253969) (lf 3277145) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 4899528773) (lf 128108608659657)) (node (node (lf 1237139) (lf 3506557) (lf 1237139) (lf 1237139)) (lf 11363464596172608782356) (lf 14966972615) (lf 62129856946257)) (node (node (lf 12819095703) (lf 1106010) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 12765570287955625000986) (lf 3162371)) (node (node (lf 88858040197222780681601030) (lf 125356405981236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691323553) (lf 6913024035) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 14227767354) (lf 57727112241189) (lf 57727112241189)) (lf 6644392003) (lf 129757741613220)) (node (node (lf 270353) (lf 3260771) (lf 270353) (lf 270353)) (lf 11745452199) (lf 1044949476249731208) (lf 8855486620552901755048)) (node (node (lf 50029859676187) (lf 12214255621) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 8265082710607389065360) (lf 132507057660081)) (node (node (lf 2885984291) (lf 1187898) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3195149))) (node (node (node (lf 1351813) (lf 3522881) (lf 1351813) (lf 1351813)) (node (lf 128104984289417) (lf 136352327729216) (lf 128104984289417) (lf 128104984289417)) (lf 117111478853827) (lf 130857454854342)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 7315497029) (lf 13429788193594314162220)) (node (node (lf 4093878293) (lf 15435874309) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 6241820693) (lf 206716307046456)) (node (node (lf 55528894308389) (lf 16107315312) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956087) (lf 15101321375) (lf 3293461))) (node (node (node (lf 237573) (lf 3244363) (lf 237573) (lf 237573)) (node (lf 7315234859) (lf 131955623329876) (lf 7315234859) (lf 7315234859)) (lf 12027628456416746422278) (lf 66528037642341)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 5302214727) (lf 69826438291503)) (node (node (lf 6375612447) (lf 12080701492) (lf 6375612447) (lf 6375612447)) (lf 12953526453) (lf 8120868937) (lf 210015244632126)) (node (node (lf 8412490009117514285188) (lf 126455112319016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105565935485086) (lf 141302345474257) (lf 3211559))) (node (node (node (lf 385031) (lf 3391835) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 15033417824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416069) (lf 132506789404841)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 62127843434569) (lf 62129722695729)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 11584825526706189451290) (lf 1810525) (lf 3227907)) (node (node (lf 100616656707747) (lf 12080611380) (lf 100616656707747) (lf 100616656707747)) (lf 106115557105825) (lf 59930162520133) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 15435874362) (lf 57728185999397) (lf 57728185999397)) (lf 13624729795) (lf 57731273482279)) (node (node (lf 1319057) (lf 3457381) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 113813212455107) (lf 1958125)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 5704933395) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 13422960712) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 123160135106716) (lf 3326221))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 13422510152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 130857387475110)) (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 14832738507) (lf 15906676941)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 11511308769138242404392) (lf 14765695172) (lf 17181909176)) (node (node (lf 88255274414894044026257412) (lf 1187964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 34638576148511) (lf 53332690051153) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3342673) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 15033172058) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 66527500738601)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 7449731143) (lf 16175194319)) (node (node (lf 4228112407) (lf 1105978) (lf 4228112407) (lf 4228112407)) (lf 16711622837) (lf 189124053729352) (lf 141303956250849)) (node (node (lf 1368103) (lf 11275321384) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 1153045214564941984) (lf 3408169))) (node (node (node (lf 647215) (lf 3195229) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 15301836900) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 136905372803301)) (node (node (lf 10805764245) (lf 3539327) (lf 10805764245) (lf 10805764245)) (lf 103366241058964) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 10625756950164884652048) (lf 16644104312) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738222026781) (lf 53332555816989) (lf 3326211)) (node (node (lf 127005875314855) (lf 109963377180726) (lf 127005875314855) (lf 127005875314855)) (lf 7121298999747529801888) (lf 13134568226422340206660) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 6715398561535624495238) (lf 126456051843126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602263833815416992) (lf 130307766132933)) (node (node (lf 1302663) (lf 3342687) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 15436071014) (lf 4228243495) (lf 4228243495)) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 87970997764232) (lf 1187845) (lf 87970997764232) (lf 87970997764232)) (lf 30239992635415) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 12953329821) (lf 11274616849) (lf 12953329821) (lf 12953329821)) (lf 68723570860077) (lf 53332555767885) (lf 3514795))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 109964048269376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 13208364209916567371814)) (node (node (lf 3422724115) (lf 3457383) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 5436448843) (lf 62129722662989)) (node (node (lf 2214830107) (lf 14228168788) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 6241820755) (lf 9445818463007429755056)) (node (node (lf 93469629776035) (lf 15033171985) (lf 93469629776035) (lf 93469629776035)) (lf 103915929829532) (lf 53332690034719) (lf 3293455))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 1342097980676988962) (lf 136352864600136) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7822338331541218279556) (lf 57731273498665)) (node (node (lf 10182981046450943836164) (lf 3391859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607913) (lf 15906480325) (lf 1957999)) (node (node (lf 12684861589) (lf 1089662) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 1818822) (lf 208915598770268)) (node (node (lf 125905692565667) (lf 11274764328) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3211553))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 1015898) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 1252030385236402182) (lf 3416479) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 33538930286629) (lf 16040730831) (lf 16040911023)) (node (node (lf 14966595743) (lf 14227767303) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433594024) (lf 51133398278171) (lf 141303889133760)) (node (node (lf 56628540153895) (lf 116560312827956) (lf 56628540153895) (lf 56628540153895)) (lf 11806208974138999439392) (lf 6778806339) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3178809) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 12214845494) (lf 26940786663461) (lf 26940786663461)) (lf 6644342851) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 16644014200) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 101165808386184) (lf 11275378728) (lf 101165808386184) (lf 101165808386184)) (lf 11437233557518980268054) (lf 132505178579145) (lf 132507057856721)) (node (node (lf 8265006124671624773776) (lf 12214255633) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 68725987057693) (lf 3211529))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 101716705222823) (lf 125357211287616) (lf 101716705222823) (lf 101716705222823)) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 3422773267) (lf 3309933) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 6241787981) (lf 68726792429645)) (node (node (lf 2214830101) (lf 15033475168) (lf 2214830101) (lf 2214830101)) (lf 66524279136297) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 55528894275619) (lf 15435874321) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956091) (lf 69825364451359) (lf 3195157))) (node (node (node (lf 237585) (lf 3457353) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 66527500755017)) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (lf 3691421747) (lf 5436465223) (lf 69826572574799)) (node (node (lf 2214846491) (lf 11274616839) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 14899789974) (lf 1711436585126035516)) (node (node (lf 125906229469349) (lf 11275026472) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 141302345490641) (lf 3227941))) (node (node (node (lf 385041) (lf 3293529) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 12282224791) (lf 3539325) (lf 12282224791) (lf 12282224791)) (lf 11363446580124630417428) (lf 16040714439) (lf 62129856946225)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 126455917625396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744817) (lf 13060754226330580041762) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 737338) (lf 31339370061863) (lf 31339370061863)) (lf 97322144410151951708749891) (lf 1062977070777794724)) (node (node (lf 401425) (lf 3375461) (lf 401425) (lf 401425)) (lf 12819226795) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 50029725442067) (lf 12214902838) (lf 50029725442067) (lf 50029725442067)) (lf 105015642742935) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 3422855203) (lf 12885426193) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 12885917760) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 130857454854310)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 7315628109) (lf 16175177957)) (node (node (lf 6241361941) (lf 15436128358) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 5704818709) (lf 141303956185273)) (node (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 123160269275294) (lf 3162391))) (node (node (node (lf 368669) (lf 3342667) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 136353669906516) (lf 3288703013) (lf 3288703013)) (lf 13490512067) (lf 62129454227529)) (node (node (lf 12147990677) (lf 3449251) (lf 12147990677) (lf 12147990677)) (lf 3959873587) (lf 6375989323) (lf 13503521126143398363182)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 8120967241) (lf 210015244501054)) (node (node (lf 8412526037914533249156) (lf 131952670539816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015575691422) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 647175) (lf 3440987) (lf 647175) (lf 647175)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 136904835915977)) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (lf 103366442524836) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 53330676293663) (lf 16107044871) (lf 53330676293663) (lf 53330676293663)) (lf 11584834533905444192282) (lf 53332555817045) (lf 3260675)) (node (node (lf 127004935774371) (lf 12080627764) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 59930162520101) (lf 3326257)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 16107044922) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 61029942616103)) (node (node (lf 1450129) (lf 3539301) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 13758980291) (lf 1941675)) (node (node (lf 10404224882845128286226) (lf 12885991488) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 6107586627) (lf 9445818464107210014896)) (node (node (lf 6644129827) (lf 14227767313) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 123160135041180) (lf 3162383))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 1908841)) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849705) (lf 14027432133) (lf 15906676909)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 14765695124) (lf 16712007864)) (node (node (lf 95119098552483) (lf 1032209) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 1286289) (lf 3277139) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 15301640282) (lf 7315234853) (lf 7315234853)) (lf 15503794375) (lf 57731139051561)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 7449862223) (lf 16175194287)) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (lf 12953526441) (lf 189124053827656) (lf 141303956250817)) (node (node (lf 30239321546787) (lf 100067638165556) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779568176) (lf 9445746397716005126304) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3277149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 15301853284) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 10134659209) (lf 57349) (lf 10134659209) (lf 10134659209)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 13577312605488242360368)) (node (node (lf 123705863954589) (lf 1015815) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 68725718605909) (lf 3350935)) (node (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545776) (lf 13134568226422340206628) (lf 3473717))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 130307766132901)) (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 101165808402580) (lf 1089553) (lf 101165808402580) (lf 101165808402580)) (lf 34638307581975) (lf 132505178595529) (lf 141303419363561)) (node (node (lf 15100813469) (lf 11275477032) (lf 15100813469) (lf 15100813469)) (lf 68723570860061) (lf 68725987057749) (lf 3547567))) (node (node (node (lf 73733) (lf 3277119) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 116561118134336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 13208337187768711561254)) (node (node (lf 5570207763) (lf 3539303) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 5167996997) (lf 62129722662957)) (node (node (lf 1946378261) (lf 737285) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 5704933445) (lf 811091)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 69825498701903) (lf 3326223))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 13422788680) (lf 11611234467) (lf 11611234467)) (lf 8412634141899923931268) (lf 66528037642343)) (node (node (lf 10182981059645553156100) (lf 3424627) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 7084346957107568115856) (lf 15906611405) (lf 69826572574823)) (node (node (lf 14832345237) (lf 139271) (lf 14832345237) (lf 14832345237)) (lf 12953526455) (lf 1818774) (lf 208915598770236)) (node (node (lf 125906229436579) (lf 105564391079976) (lf 125906229436579) (lf 125906229436579)) (lf 96111964126363120197550110) (lf 123710025212113) (lf 3277089))) (node (node (node (lf 1679533) (lf 3178841) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 1032282) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 132506789404901)) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (lf 31339638464533) (lf 13893198023) (lf 1974385)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 52232909905947) (lf 141303889002688)) (node (node (lf 56628540137507) (lf 12080332852) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421873) (lf 6778806307) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211577) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174565) (lf 12885426234) (lf 31338833174565) (lf 31338833174565)) (lf 5033746499) (lf 129757943210148)) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 16644030584) (lf 12819243183) (lf 12819243183)) (lf 1044945627757707400) (lf 9150666052579048063176)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 11437260579666835849238) (lf 132506252353741) (lf 132507057856689)) (node (node (lf 1335331) (lf 12215001142) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 68725718556749) (lf 3227913))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 126456722931776) (lf 128104447402121) (lf 128104447402121)) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 7315529805) (lf 68726792429613)) (node (node (lf 4093911069) (lf 15301640197) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 46734814781461) (lf 2039929)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 12913153249393756454942) (lf 3227925))) (node (node (node (lf 368657) (lf 3162443) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 56629748359235) (lf 66527500754985)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 6376005711) (lf 69826572574767)) (node (node (lf 2214846487) (lf 11275395112) (lf 2214846487) (lf 2214846487)) (lf 16711622839) (lf 6510256201) (lf 69826438225983)) (node (node (lf 125906229502117) (lf 123156577386536) (lf 125906229502117) (lf 125906229502117)) (lf 105565935550638) (lf 123710025113761) (lf 3309861))) (node (node (node (lf 647185) (lf 3342681) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 136354475212896) (lf 15906218149) (lf 15906218149)) (lf 5436416071) (lf 136905372803303)) (node (node (lf 1302679) (lf 3359103) (lf 1302679) (lf 1302679)) (lf 11363464594523139899412) (lf 16040845519) (lf 62129856913489)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 12765561280206010400794) (lf 3195139)) (node (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744801) (lf 1876069) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 15033172026) (lf 31339370061861) (lf 31339370061861)) (lf 13356277955) (lf 1892455)) (node (node (lf 663569) (lf 3391845) (lf 663569) (lf 663569)) (lf 16040452267) (lf 50032947060803) (lf 9150666052579047833768)) (node (node (lf 50031738724379) (lf 475141) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 6107603027) (lf 141303419314353)) (node (node (lf 6644080675) (lf 12886089792) (lf 6644080675) (lf 6644080675)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 3260685))) (node (node (node (lf 73735) (lf 3490115) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 12885934144) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 1071984270166769830)) (node (node (lf 84672462880915) (lf 3375473) (lf 84672462880915) (lf 84672462880915)) (lf 91882494649641645356941328) (lf 14027432139) (lf 16175177933)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 11511308769138242404404) (lf 12544200348022960848916) (lf 17181909224)) (node (node (lf 88253503491431971867082756) (lf 16644186232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956063) (lf 1843297) (lf 3211543))) (node (node (node (lf 630813) (lf 3178833) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 14228095060) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 62129454227497)) (node (node (lf 14295474325) (lf 3473785) (lf 14295474325) (lf 14295474325)) (lf 3691405347) (lf 7449731147) (lf 13503584177088541343790)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 12416622761) (lf 189122443116616) (lf 1720444884026638398)) (node (node (lf 8412526040113556504708) (lf 136350717116456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 1153045214564942032) (lf 3309863))) (node (node (node (lf 385055) (lf 3490139) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 131956697071716) (lf 3288719403) (lf 3288719403)) (lf 5436416009) (lf 136904835915945)) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (lf 103366442524820) (lf 62127843418185) (lf 13577312605488510992432)) (node (node (lf 53330676293661) (lf 16107233392) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 53332555817037) (lf 3285391)) (node (node (lf 100617059377319) (lf 12214288438) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728417) (lf 59930430971941) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 16643981370) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 61029808365607)) (node (node (lf 1712273) (lf 3359079) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 13893198019) (lf 130857723052202)) (node (node (lf 10404368998033204142098) (lf 13422362629) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 6107586579) (lf 8892402629997261095088)) (node (node (lf 11208532131) (lf 14228267092) (lf 11208532131) (lf 11208532131)) (lf 105565801316524) (lf 121510263619740) (lf 3211535))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 62129454243941)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 14832771277) (lf 132507057823949)) (node (node (lf 10805813397) (lf 1015813) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 14295793812) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 1187966) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 6510338129) (lf 3244315))) (node (node (node (lf 1417361) (lf 3375445) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 15435874394) (lf 7315365933) (lf 7315365933)) (lf 13893165251) (lf 66528037642313)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14027448523) (lf 132507192058063)) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 1549304248956256328) (lf 141303956119745)) (node (node (lf 56627600613411) (lf 12080070708) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568160) (lf 1153045214564843680) (lf 3457321))) (node (node (node (lf 1302673) (lf 3342685) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 131956831289446) (lf 3154468903) (lf 3154468903)) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 12416376981) (lf 1105925) (lf 12416376981) (lf 12416376981)) (lf 1499191) (lf 101553901283135817486237712) (lf 13577312604388730732592)) (node (node (lf 12953329823) (lf 1106044) (lf 12953329823) (lf 12953329823)) (lf 33539064504365) (lf 51133398294557) (lf 3416479)) (node (node (lf 127005338427555) (lf 12214550582) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545760) (lf 13134550210374361710628) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2470580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e261d9875496ff00ac01381e50ca2088a58fcb890445014e1ad873d0e76037c48288ff004a014c48d8b1f12262ddc58083ef03b6042c3ee822f00952c7e1ad873b0eba24dc4a1875f12561cf45ae8b1f1246153c48f8b930fb92c7e1ad873b0eba24dc4a180df120a23fc01280d9163e30025aec63d0d0619dc5f0892f12660c1c2f186c716ba2caa5b2caf91129014e1ad873d0e76037c00088fd1806244c0718b7716021ed41d381db0eda1f0c02989429207153c49147dd8c7a1a0433a8bc916fd014e1eb863d00a6240c015802716ca242c11187db0fba1dfc3c08897105e301449b8769055e16dc1f1814f02f5301631e866f0cf62ffe5ff893298070d6c39e873b1722250a600c04b02112f8631e86830cee24bc4998b2b17431b1c44d87530f0623da5c8c3b307ae18f406f890511fe00ac013802516ca242c5c889370ed20abc11387d90fba1e243c088ef105e2e841f1804b02e6042a5c8c63d0056009c5c8866f0cf6088c5e4c933179224ba5b2c63d0d0619dc344892f12661da45958be116c92ffe595892e97fb01f41e388278f4622c44134bfb839a19fc307481f91be207a5fcc1cd0cfe2fde35a860e8f4f193c33287a6976f133c5db4bdf8b622f7a5fac35117012fce22e849096a70d445a94b178f0e236a3d3cb1712651df603e877d0f4d2fc61c1836e97df105c2324b1f8a8e1524275844d0b42117458f893297db0b341764beb86861cf25e4cbc916552fa635f8068975f15245d7845d0d8e24ca5f3c733119e1e2447787530d8e24dc2888be68fc31e1c3f04be78e66233c46888d30f121dfc3c088ef112e20bc3a98b2b07c61b1449782a10cfa2e9e35a871e963f1b1c3a888ef11ea1e243c087d911462c7c4898ba70c522dfc325873d06be242a58fc349163e1cf40ed8b7e97cb1b443a84bdf920a23fc1018bde97c723543ee4be1967222525efcb6301192f760b7829907a52f6e1788bd997aa1d22595c02d00562caa5ebc4410c192f5655c87fa97a71b1c5e8c5e30c452f3e2f18626979b178c363863f0c492f2e0fd863497932eac3ed4bc788ba18ca5e2c7511672221a5e1c4cb09312f0614c808c977f19ec39b4bbd8cde1cda5ddc3430e752ee65d8882c976f13443a84bb5903a0e625bfc02b004e18f43468b7e97670d5439d4bb191ca1fe25d7c5490a8e11742d0893317332e643a84bad89f624da5d5c8e5112d2ea656887d8974f152422e893303ca242c5c9835f0e792cf655886c716792e963438736974711043084ba196ca1d5449985a1173f11742a54b9d887a14ea401c80311e220aa5c9c1db15fa2e4a5cdc78111a52e6659d8ab0972f1fb43ddc8dd0f752e5646988d5105d2e463378689172224ca5c9c9330d1a2e460f2890a971f11740f28932971b1a345a14b8b8eaa13743a9479f80fa047c3cf87bd91be1ef25c4c63d0056009c0f2822712660abc3378936970f1a8c31f8af497072e0c3fb449b893610725c2cb3b0ea92e0e3c488ef0ea92e06162840296ff088c4854b7d839a1a143074b7b91ae22943124b79888601a25bbc34306312dd61be874896e71e0c3ef4b718b421d425b7c4610a992db63a48b6b91a22da647288e296cf1d7c39b4b658eb61d4c363893696c716cc2a34b618b421d525afcad10fed2d7644b862516b71dfc4504b598b461d525abc5a10a8d2d5619e831896532ca43ef4b53858a10125a8c6c50c692d3e1bc836c969b1e1c4004b4b91a223943fc82ec96930cfc18d4b478f0a21925a2c8e510c12d0e1ac873c96832b943fe4b3f86a2073411b4b3d8ea62cee4678b3991e223ba59bc6a3125d2cd657c88ce96671bf4598c8d311aa22ea3bbc777023d2cbe2bc8748965b11443114b2b8bc617fa594c8bf11ad2c9e3b687e304891f5646687d4964b0d2439c4b238db218d2584c64f161224ca590c36d10271e244094b1f920a23fc1a4831d079a0f2c0464b1d859e2c6e015802905d92c661a4873a962f247c58ac45d0a912c4e33e8b118882124a587c6690e6d2c361aa875d0e712c2e2d985de961318f4332891f160f117431c4845919a21123b8c07d0ee21e7a582c4410c251dc63b887e504892c0e57387f88fd3145c49147778f821ddc3f4824496030d0c18d4aff8eb61cda57ec45d0cea18e257dc2cf07060ba257cc8f1113d2bde21485fe95eb178c2fe4af3873601a2578c6110c1e1314360806895df184430784c508892bb6276829d01192bae44f88f10fb12ba644b8ae791ca2342452c8bf11492b963c1889a95c707941844ae18c7a1cda56fc41f0a7d2b763cf8adb80b61e4e3b8879295b31dac0074ad7801e016c3b588dd0f212b561848ad3919e2b464788802959f194c2fe4acd909e237442b4acb877a1d4a564c6a3158f0e343a34ac588ba1512561c42914792b060f381e9157f003c03e876f11be1e7a55ec79f00f92aee3a28ab98f02239a55bc1f7011a026404d8ab58696042a559c0f10a912ac63238732955f1174556c1fb0c712aae32987329553034c29f4aa7888228f2552c1bf05f12a8e4f6864713dd2a6654c8a9695370cc44fc4a9995322a6c0e68aa193f22a7e19a89c2953b29443238a5295372a64196832b039a271a54cc32105ea2a5e54a89f90662277254ac32706562782549ca9314f22a0431f8a8695272a4c53a864714ed2a4e320865314fd) (q (ReplayFast.packedGroup 6 0x42c19b892307f2246c0c58ab687f3241447f80df009211ec0858109027e225c2a484590a8e0594046845d126605cc000890f07f20f5c198818d0b9e250c3c28be7074e0ecc18c89128f0b18f43238937057a1c8c14d823c866f037c024847b0212042c44b890f0002241447f8025162a15240668933089a116422a85470046059404681f10f0a246c15d823d09020c6c4898327066d1e1606f810b0a8e05940008b15126615242268109027e24141eb8331031a173c19b447b912e243c015802906420d2c48982cd05da1ffc3c2886508f6248c0168029124e145c5ae447b864200ac44b890f000200a41a58913059a0bb43fc877f11a2037c58a85491266115439980490002241447f80250c7a190432387dd125e24dc23d853f019a035c01181c115e1225e1ab80490002037c08480d91246225c55bc5511255225e00080df00920d5c08480cb021606040c5891b17c218f43428679125e24cc59588970efe234455b8b8f0e652ade06f88ff16922adc601c4590a912f865f084910b9e152a5f0c90511fe009422c8455011a008c0df8bdf83e208ea5edc19f05e92f260f9831a975f07ec18d484d917e21325c7c32b122511fe48288ff004a18f432c865f0c9a24bc49b893315e211840e0802287f30fe400080df120a23fc23f89230aa2154c495891f171e242c1968333066a244c487891b16aa0f341e5808d175b16c45c9c4590a952e3e000847f1246154c48f855112560fe419080df171d2b9e190800101be042c084818b01b2246c198890e88ff0fe4190800115ce242c199847f121d2b9e06f85490a8e13ac1fc83210002241447f8ae70ba216cc083808d01b2243c19883271236244c584c3cb156e0c72573c0df0a92151c27583f90642000448288ff004a24ac2aa891f08aa01240858109027e059406c80cd031a0234487802307de07c4193831d1225218636f8632866f000406f802b00521f7439988cf11a21e243bf889f0ff20bb439482cd066d1f7631e8641092611044974781972600021fcc00101be0fe449185510aa624ac48f89270f022c7c02487dd12151e064938781175a2c24000886115ce1cca584c90b00021cbc06f864f0cc22c24499893708ba1d842a58bdf06c9218628b802d005221825d6c9270a2e1e04487802d005600a41a58913059a0bb43ff878510ca2d721fcc0010f02243c06f890511fe00b401580270a92151c22685a109d62e844858bad07f217442e485b31286042c0468049123e2ebc49981f9179218d431e86730cda1ccc49b892f119e234446b87890efe1e0c4778897109a1d4430186eb08f12f2636286e10ea224dc477865f0f12233c3994baf91fe185c23284170a750fe63c0890f01be15242a384eb1742242c5d68001120a23fc012892b0aaa247c22a80490216042409f8165019a0634046802307f207c411e868b126e2ebc4a14bad81be151c2d08781121e00ac014835d0696246c48982cd05da1fdc3c488ef17912e8600080df0f4e2e4e39988d10efe1fe458e4b9183b618ea430c86116bb14dc2be893e909311042a047818f0200045ae890b109211fe06f890511fe009406c81090a7e152423f804a96bb000406f8b5d124615442a9892b123e2e3e0248b1f963e042a5aec00101be0364084853d0a8e01242e4891f12071554495489b83b618d23c0c00106ae242c3c088499246154c48f89270fbb24fc28b800101be00b4014857d0a6e21843bf88d10e66193c3dacb1512651e06000834112260d5c48580df0056009c06c87a70a7a15242a387330b92235c49587830aaa1f7c48f8b8f0445014e1ad873a800324ec029800106730c8439d43379226189c0ed831a8003014c49d8001005600a4180833712361d7c495893f122e0b3c1c182ef0ff61e0447387490af2249a19bc63d065e242c34186770d1224bc4998937165622643c088e7159224fa183c0e30e890c06190873c81c72ce447040019276014c190890f0e7a000447e830712360c0407183370f6a237440643018eba24dc4a1875f12560c8406f890511fe00941808b5d0672247c025810901b2240a19cc67511362e8449943079276014c190890f0e7a18f406f890511fe00ac0138025000223f41eb83071226038c5bb8b010f6a076c3b6880d0672082c3ee8937055e08843ed877f112e226c025810b109224ac58fc5d10a8d226e31e86810cea2ffa424c5b70ed11f7606f890511fe00943ad86870096042c084813f02c60632183c32912161a2449b8b5d1285014e49d830700a6243c39d802b00520d3c1b083631226246c48582cd05da1fe43bf87db0e6e00ac013863d163d0c1e49d8c0300a6243c06f873d060e1f7448f854f12561d7c48d893f071a2f6c2be89268fbb1f740ed8b930636244a183c93b18061cf400088fd060e24ac2ac875f10ce250c48d876d17221ed4071430781be24ec2a385a11806014c487873d0c7a00ac014802710920b345f082ed12361fdc3fc875d0f121dfc4a1893716ba23bc3ed890b0eaa0c1c111484981be24ec2a4844d0c7a00b4013800111fa038c3da876d10ce156c58e87f90ffa1dfc3c18849113611e46028bac963b2c7448b4be1805600a416682ed0fee1e244778be097b700ac0148bda9807014c48780df005600a41a783611226246c16682ed0fee1e244778c018a8e2f862d08bc99286) (ReplayFast.packedGroup 6 0xd4c04d809918d10c4e04f809b0bbe1d6c3af8547132e26cc1898992996f19a431a431381be0eb45ba88e711c22354478880711de1d4c36286c7135e19a431a873d03b60c84189830f131d32d63408b1099672cec3994cb1813e026431e8647189f313c2484caf8aaa269a45fc8f70dfa22f645f88bc995b19f45eb4cab930e0d5c4c54ca9839a329e3368610994b0eb43a94ca38cfa1c923d0c7a100f932862538498993f199c3064c9d8d8a1c8264dcc410615222e446888a992b1ccc558865f135e2b144cd4c91813602641ad8c6898fb1a843074c6b87061d2261cc99b1623027c04c8b10985f0794186477f98d631f43bf873b136d1dfe6358c39131e26ec4df8c2f0b4215cc636877e98fb31ac61c898f137626fc61785a10ae60c84648877f136d1e262aa899a8eff1dfc4d98abb192a26aa3bfc09f013a31f431e8733119e23443c4877f11de238c3a887450d8a1a843904c7d813e027463e4abb95561a8c55d4c95992a32663c488ef192f1d541de8992992b027c04e8099119e238439987450c7a1a8439289b30cbe2c444cd4c938ea230f43144c0b8bc6302a648c98f06c2014c4cb898b17120e346394c8f95f22382646c7290c49322e3a481b3191323b45a682e898d7020c03f8c6a990f23bc642c8f1116d320e4d78c819892266a63fc3a706ee0fea636c09b01320c84193898b18d303640864c39937e26ec2d0857318d226dc636832118ae265c61c809d0136100c20283a706ee1d54639c0e30e9131b66398c6d136626ec63489b7137e16842b9809f013a1ccc31e8c3918fb1c9439186a10d8a31ee3a280e30ea130e663485c918721d9a639cc6d136626ec4df85a10ae6027c04e808300fe233c46887890efe23bc47187510e8a1b143508c6b0e4131c655d873298db26ec63489b7137e16842b98c6d0b9231c41908c73132e0cf41a2898b130e198463cc73311a21dfc4718c778e9231d61c1899298e7319c19088cf11c21ccc5ae866113160cfc4c34c71813a026c63888ef0f1223843a48377080a265c1be899298e3027404d8755074e264c20183ad132d31be32f873298db020c03f85b498d3020c03f8c690e7631ae2e485b498d326fc4dd85a10ae60d241a1899713160e343a488e118cf1e244778c658eaa318e1d6899298c32da44444c5f8136026462ec0f1069e042a62dc2cd05d1316605c8ade98af026c04c8321065630c44c7436581b20d9262ac1b315e9314e20f848a98971a1c6254c51841a1bda627c45d135d31362a889b69897153c4cd4c49813e026422e86750921311e0f2862496b70794396862516b62312622c3b31712310e1848c4191ea30fe46a8806987b23d461dc8d5114511de23b86fe9873026c04c8c3781e20d1c0854c35813602641908c30986702e429b4c3181e2042a617c06100ba167a616c1b305e130ae157822498530abc37b4b5f96be0c2a613c09d01320d345844c2586b21ce2574cae90bf9308e100863a9843080431c4c1f813a026431e865b047e261a419c3df0f0f1e1c4194c1d85aa0c2a55ccab91131306e1a182f4983313ec37a4c1789f61bfa60ac09d01320d3411f4c13867a1012608c309041a0f72607c4270bf530361d4830a981707943134c0986ee0bd25f3c321061e0c341d982cd17cd1dbe46f876e95bb2b7403e4c07859a0c2a601c359047d30061bc83de97cf262c1a8899697c30cc4167837905d12e8633c86328f231e4402d4abb9576234a5c7c4290bf52b66169876d8eda2b625aec38d0e91213e03e86d50f4a220c45943a191ba213a1cfc3a100c60e7a5a4c19f06260be258bc74911c21e244778aca961307ec11e4ae7898212f43064ab78dc207fc31a4903868a0c5a430c46310c123fe2618444912f130c22548658dc21c8a3daca490cba29f23d3c7a7148219744e947a78c8619144e447838b46298a3c0c16102d610022e5c35d0316042a23dc45b0c650cde2e5891b066e242c00080df120a23fc012847b123e012c33285530aaa248c495818b15ce042c1a98781121d11ee2e5891b066e242c00080df120a23fc23d832d0666244c4878b55079a0f2c601808c88f711ec19b890b01be2c5449987a71742244c48783410f05172e01288ff120a0cdc3da804b123e242c000833501be154c2aa89231256151c5d0890f01b214f42e581048ff3035c2cb85408fbf16c42eb47b580021ed4487833712160cd45d047dd8db218ca3c1c3371216000432787828f6b1f74000833712160cd406f847b0f6a1e0e19b890b0002037c01580270f4e1ccc48988d70f060c6c3ef81db04451f76000834112260cdc485833501be11ec3da87a780020cdc485802b004e079411187df0f0611fe46b873288f70cdc485800101be1e9a1fcc0d9020d0cde00080df120a23fc1fc847b121e219419b8331064e246c48985490a8e13ac2d98b0901190cde0008337123e154c491847b121e21943ee891b163a1fe43bf88d101be0fe40c5810700020cdc48f80d7019a152423f87328fbb2194000847b121e0cdc48f80df0fba244c5d78933163a1934400c801162e1cca432c47b121e0c841ae834b1236244c3eec02b00520b3417687f70f1223bc06f8c008f0b16845c4447b866e247c000847b0aa6248a23dc35707f2037c06c81070a7a172c2a343f9866e247c4818000866f012400080df08f6))) (q (ReplayFast.packedGroup 6 0x1ee646687b88f5f23343d7478f919a1e3a43dc8df115521de46f887a90a3237c42847e591be1f923e5c8df0f951eb646f87ac8bdb23742f647e391ba1f8a3e8c8dd0fa120de46a883690e72394462487191ca21ca40ac8e510291ea647887a8906b23c4438481b906a206a20ac88d082902c644680b090bb223443b472d91961cb241bc8c70e591ea6461872c8f4b232439645ed911e17b23d1c8930bd91e6e44885ec8a4321742904415906e1052058c7a9016101f63d2807c8f2f1e8c03e405b8f36016a3cac79500b51dee3cb805a801f1dec00747798ef2003a3bac775001d1dce3b9800e991f18fc64743c98d8e0f225b2c5e316c92b0601d8ac0971f19245c7476b80561daa679c5e319e533c61a38cf098ab191462a40e18072038215ac09505690ace04a82b2856f025415b4179812605e20bdc09302f5031601480c48563025415841bb805606ea0dbc02b036d06e601581b881cb00e407241ed807607b20f5c03b03d507be01d81ee88a700f4229442f805a10ba216c02d085913f604b84fc808f009c02340c78052031a27fc09709fd030e01480c299db1a0439e4c27813e33b25d3c667174d2fbe0228bee91ff00d447f48978cee309a232c035112d11260228464809700d4224403f807e012a289c09f0a25145604f851481bb00c406e42c9813a0b22163c09d058d0b2e04e82ca95db0114576420580860812222c0350889076601981d8831b026c0c6420980860822103c043040d112e01a844a888f00d422341d78066075a0e9c03303a5075601981d483a300cc0e840b5806202d23b5c5e30bd217ac00781b90ed623743e44d678eba347a6b2c4630c75358e0c585e09ac3321c3a94d5f89de138c3914d5d8e3a1394392446988d21bd26adc6770e79356602484909aaf01240864d5585d21fee46a87fa9aa7072c3074d1986be34626a8c63d0e79238e47188d08d731adc35c80688f3b1e7403e4d4f8b1a35361ca87489a970a2414383089a930f146a3c5a90ea9351609a82ea8f33016c44187989a872e6c3994d41828e176269fca390aaa293269ec579149534ee38e84c10e45344668886f49a731a0c39e4d37831210025d0c45d17411dbe3b7800e9a6b037c226854a9a670ac43c9c05b0f261fba41ec8cd107934c613d8279061120ee05c82ea8277237c41d40b5816a04ec06e4d2f8092040a696cc870ded34ae024810a9a5315e43a248e391ca238c3a34d2781be1522692c1e70bd61892413c50b0bb10f2636486cb00fa209c1e44d2388aa1512690c0490b95347e34487389a3b1a0c39c4d1b8d461d1a642c6a31a25227e642889e9a331a3439f4d178d1a1cf268ac7610a221c8a689c6f71a231d1c687cb691171343621f860c9a171a8437f4be98d822fa2420c8dd108134262fe86030bca10b2683c1fb062d228e46a88a30c49341632b8c289a070b541de836e9a032b2c3a98cff875a27e267ec201063d0f460b5816f0a8d0f3e1e88087079d33ee3148cf99146235447a875299ef2c0c17443f187e20fa418b4cf582de0f4a679c6410e662cd43134cf1879a03b418c4aef95de33be01a861099db13042894ceb86520b54674c3a9061130963448c24918b23143964ce78382183a5e0c0431781339601880350a7d338e16782cd13ed33860d98cdd18a9337e0b5854c8f3b23743ce4cdd96820ba25b2c62316ca17ea66dc2cf05d1336615786fe99af18fc2fd4ba7813e027436c8ba690c72354431489991aa2262664ccc911ed33561d98cce99a71d745de4cd18eba2eca667c2cd16ba0c8c6654ccd8cf61cf2647c6a317a6323c3a2484b91aa212a665c8e7187e0c2a405c835101533264528622998f190461c89aa998b073411a4b8f8bc61a8c5c74cc38aa2267a189c05d00c20c4c2cf4cbf96761d4265dccb30ea9320e06f854691df18fc5e98c3d0ea90c4e18989ab0efe027c04d805d00c215cc4dd859d0bbe23bc1908cbb13661a8c3a288e711aa228c65f89b70ebe320c4df89970a8a1cf42268bd3135e19dc4c3832f198332444c54cbf986a23ba65dc7610eb6265c62b89b691df1dfc04f809b00ba01842ce85df062623bc6418cbb136d320e4d5875b1366195431f8c82997723bc31e809f062626ac04c8c4f8cb21904627899a992b027c04e86a118ef1b6438f48ef8efe027c04d805d00c216742ef89bb062626ac484894b0ae631dc4db875b0ebe151c4d989bf132e1514351844d0e8a239c47088e311aa23c447288a311de20b45e989af1892118422389930a7e0eb41be80b30ea60f7401186c5055e261c33b8c7983ea18d263bc77f00ba01842ce8313135626ec2b9809f0136177c3998abb11a226cc472876111c632f44cb4313862626fa403cb7516d61cca189c05d00c216742cf89bb0efe15cc18989b7100e26bc61c8c77131630d463c4c778ae61dfc63b4c398c7a193461c4c77900e151463b841711a531de4a5808308ca2f9e22088d381b214fa403c9b7013e026c2ef89bb0a8a151c22e899b100e262c5f386671975201e2a380df013e026c2ef8c7711ce235440388d3186a32544d98761132e03c44c783b3180d30d66368c35131d2f9e06f89bb136e32ec3b0899718ae2f9c4c386650e66234447288e3197b2dd44c94be7813a02640e6860f047e08e4350833f03b61d144c788e7187e2f9a65dc7651973) (q (ReplayFast.packedGroup 6 0x252e4f489e70b46279419c854f0e6e1cec4f1894b0cea0d8416a89ed13c2079462247b78f6e29c2716c45d0ce21f726cec7370e7619a433d8361069e29ac5368a2b1b3a2802715cd99145538a6334867b1c0729ac3638a6c8f6f37443db8a5914ce380c2a88a8e9c07296428b89db1c06389e53e8dcf8e6e1cec334867b069e0d845428dcf1515380e16787370e760c841a78361141a28dc1d4890d06f21fdc5d887a9105a178c1ee8a85055e19bc54547b79ba21edc7118e028b13154452545858b12161456d4e25866637561678dd49c47154452b452f85da1c9c29785fe9c07295c5328a8d0b46388c3aa8d69075a380a711c5a30aea145c49f897d059e23d447988f911f620dc438888b0f0e15a42b58117023604645e18a7b0e6e1cec70a867b06420eb41bc83dd055e2a22710c6c715951036206842e9c3f1cdc39d86690cf60d3c1b08a5f14c21b1c6804e1d96820bb25e1c4131706179c3b7800f0f8a21540bc85c5094a2f0a70dc54f1475386628c851b0ed9385e32e8af69c2b1cdc39d8da906c2384c6e389f89c2728b43348a2e8f6f272c3db855113ad384607881068f6f27344e585750a2e1edc6cc89c68f6f168c4a6890b059e0eb41bc875511ea23cc61f8837102a21c41b7836d0ad2046c08c819d08261dbc3db873b01c20c841a7830b138537466e88a709c1f16846414dd19ba227ca705c51f0ee538161d68335197537465488dd113b2381453d8df103660ccc167865b0e6623445d882e9119e2ce43aa83671c162992706c4d715b9382e5d882ed017221c429e8df70ae61c9c2b54e098d66016c4574e059c0a29ea703c20d1b0938166f88b83151a366451a4e03946a2c645054e0181e22c526ffc9ad12e22b726fec1b31bed37ee3328a3e9bf324241a78a0c9bef2eac5d885ff18b20bb26e8cdd114e137d607885469ba337446f9ca911be3168c5324def8a3a21ca6f6c1e303be2afa6e8ca911ba229c265fccbf0e6537466e889f313b22a341998ded1506193c39988cf16721d443638a890d6a32b46f54ded9bda37bc47a8b9b0e6619943308a4715122b1458a88611bc937be3a886c5178e37aa6f6c66b1bd715545234de997c208641ee4de7958a2c545e384ef1bcb05b42da4de38c2218346f0c26f03a1377e57385129bbb0abc1ee4ddb86661cca6ecc3471baf03c418c4dd586fe06bc1744dd3844e08940c881ee9ba31cdc39d866914ca29c44f989d915222a0c2d18dc7069e282a6e7ca0d1b3a28da6e6c51f0a3a046455f4dcb944a0d244fd4c1186420b3c1a7836113fe28a467f8d6d06f223d447d87fb187e1e1c6088cda9b931e1c47d4dc79ad20ef419281e51b8b31046c24dc3877a2b8a6e0c2af065e0f726dfc3610e8136f61928ae29b770bac1b783df024a028c0a687bf823e03143d787be9b730ef41854db78d8a1c6a6dac67b0c1d36ce33486329b630a8c0628b270f5536be06b85409b5b13842894dab87820efc56e4da9869e1cea6d3c11b15ad36963d787949b4702a42b84da18cea1cda6cfc9a30036005c00c88289b3b0de4472c2af11c9366e16788729b330d8439d4d978f721e826cacd691b2721cc4794d9182f21dec3e3485389321dcc4294d8f8bc621ca6c6c5e51b192e0e1d68b83121936362f38abe9b17214424c4d899b120cd419889c09b13271c19989e09b0f361c196833313b9361e4e08327138524361bc890c9b0b0b541844d8394de15e45314d8189c613ac2484d7f87520df41ee4d7d89f213d456e4d7b81b60e7417b4d79939e15544e44d7793f635a45084d7594e615e45334d7394fa196c4ed4297852e0a6c0d24d7183fe18ea6b7c6710c6535ae02280410a9133fe67f8d6a9adb0eb41de89f899ff1d546b48cfe9ad7283c5c489f699df00cc6774d69877a1d52605ca7d13b62a146058a0c99c300cc01882f897a710cc24549838cae198453c497f813200fa4bdc53f0a7a130c2ce8143021a121c01f497793ae287c4f8895714f1259e4ad89670d4629a42bc8a5c92c7280c49c89dc924b24944b1874492e714fc0a3853a92d703dc18c496792b6258e3a3838313d2257e2bc89e692b731ac3a286a313d5255e1c186a312722f543a34953808a010c31d48f1834223c24a7c6610e65252e1a789dc927306cc57d492985f20bdc13681d2924b23743a249218cea1cf2486c2cf065e06cc174490987520ca41ee48f184c20742472c2d507520ca40f2830911bf200c1ee48dd942e15e450a48d583622bd2466c64519c1232e31f8bd2804724e401148c9924a232a463c91d1191231648a88c69187250446248b1927a230a455c9451161224e49088aa91232444449488f926a2242446c90d111d220e48c888c905324a4441408d921220a201fc02f007d011e0488037008d006e00d808c803300640464017802e0232011c9770045232e4b380229193257c01148c792ae008a462c97f0045230e4bd80229163260c01148ab92c6008a449c953004522464b98022911f253c011488d92b6008a441c96b004520a64a58022810b02140114045808a008a021c04300450106020802280b720a402d400f9052003a3fac8290fe901f6441807c8ef3220c3bc486d910621b23d9c8830f651e8e45887a28f2f22c43cb477b91621dea3bac8b10ee91e6e466879a8ee723343b94869919a21a23e6c8cd0f99) (ReplayFast.packedGroup 6 0x2e6c399863d0cca2e8c51e4e1f87063754537880114b60efc1e089a5125625b44928c6b096a160c56d8799157a22b42d586b10cc21b3465f4aa7902a2a9a608ca6f077a2804526857d18d6239c5cd87330aa6193c51e8e0114d51f0e3db87c31c823b0c493896913423aa47688a6318221fdc5a68b3911da3aac3aa4c119d8624e452e8ec31822238459c8e1e98233b0c4d08969124e39047558c110e753b4639985550c7a193c51d8de714bd1f0e1de83ad0f863b545a688ed18d615e47684ed58f860eb476a85a31272385276ac3ad077a3b464ff8b1914511f0e1d683bd074e1f0c16783831d9215e42d18c6b11ce23843fd8b9b16720bac49c80b91aee3b4453c4ed3888214fa768ca3314123b3e1a3853d0a7e130c220859d12fe3b360a1810c9aef1ccc2aa864f1d9a14fc2208d771bb22892766ca031d9728fc7008a749d930eb451483bd13fe3b1e1d38dd89d8b18f430747c3859e0e0c3e18ec3124e25a44d08a4b0b0e31ac470881316720db43a9875517160a0c2d48e7e9d8715e42d18c6b1d7f038c3aa47838b0e31ac4708b390aa21e0c3aa47c3877a0eb475d87c3149627f451385790b4631ac47388e10ff62ce449c8751149e2c94334867b128f29443638a528f870eb41df83bd07820b3c1c1858718d6239c47088eb0ff620d459c888b1636336c7248dd505d624e40d480bf1d7e168c28b87510ad220dc26b84130f86003e24c885500b6251c00747c380a212942e2854f02f21f0c3ce895512de2584760c34f19d93afe2c38c6b11c2204c1d6896913423a3c70a4ebb9d763af65258a550af2168c63588e711c22e6c59c87330ea2155431e864f0d8a28e45e38a509d770efc1e082cf0706161c635855111ce2384531893b12f226d43fd88351672168c28b8cdb05d61d442b48837035202fc75cc4d708262afa75bc1550152047a75acc6b1d6715cc29e4eb183ca18a2757c5e30c8a17fa756c1570a412a9e05183730f470a04122479f934a24ac4b682cf07061e8c537887f11ce23843fd881316720bac1b787530eaa2e2c09380a31d0a05643cf487f859e0e0c6358747096a2c8443c812b026a0dbc43ec2eb0ff6205a3d1ca4d134a24ac16783830f4621f4470881316720dbc0ac875490fb0b3c1c18c6b0e8e15cc25a8b211ba221e440b812b06dd21e62c9877b10f91e8e52682cf0706200453487a311ce1fec5cd82eb0e6602e43328aa70a7d1e8e5268383100229a44d2892b059e31ac3a385731ba2205c3d1813505d62d3446d87330cca3a2c51e47a3896a0b3c1c1859310f221fc43e87bb00b6375412987f7169a0dcc46d811f0e66002400580af0c9e1e8c3d44e2f9d3628225afc2cf070631ac2b98ead1c5e1d52000c00116362d7c4894e41859e0e0c7204ead8b7231aa720cd4f11ce23843fd88131c813aae2d385a9059e0e0c63587470b162c8456d8799157a22b4755875311ea23cc3fd88150a420dba755c2cf07060a0c367836d0d62205c3fd893896430b3c5904da59b4a0312754c2cf070623444678b691762205459c8c6b1a9e0dbc3aa858b0b521482753c193049e0912752cdd9138d3a8e55c87469d4319ec5924e8d8f2e3a343d8800901893a7e16187249d3b06bc1774e9b8b4237d23cdc3830ff6336c0d48939059e0bac6ea8b1b077e0f046358d4f0b1614843bd87950f221ec43f1879d018a002c0538837048a0dcc40d88fb17ca1e6a74cc1a904893a5e6cc895c9d2b110430a4e9381e20422748cbb70b893a3e1df83c1059e0e0c2d38e8d9c7e2af2745c4410a753a2621d853a8a430b3c6ea82eb0ef6028c3e0811e801b002400685209c4f389c743c333065e2a3c6cc8a369c4f161c63588e70ff6154449c8e27151d36763fd89391b393a1616783830d9e1b4c1418a6d14d60db4337881710361fec4768cdb12721d1c0d38c7d14d138ae1978e2a9d070b3c47388e10ff620dc409836f06da06741228055035e047c740c0bf05dd39ee16783831cfe2e2c47a88f30ff62da440a8e491baa31ac1b7858f1cf61eec3c84e7f859e0e0c3cb879d0f8239fc63587470b1e16443c88b219baa094c59087f69cff0b3c47388e10ff6204c73d836e9cfb03041774e7b859e392417580bf023d39e612283729cef27bc36389ec9ceb15444f44e738ce22f1a738c5e70bca1dba6cecd9d14d139be1bc83ad059e1fdc4098b3906de0db43a9875502b20a0c26e88858efa22142d74e6d9b2e05741854e6b8a32146c3b74dc58cf619a45448a830d8e07946e287528347068c1254e6981e2282a733c80511e60c2c70787549ccb28dc1d48a0c9cc708042318e429cc3024404a82269cbf09f4143821e9b2f0c2c6a58d9701c1397620f86129cb7317c4c74e598b820f7a72bc4290c0539563638a2e9ca728b4709867b0d8e28c2728c6810e6d393e6d489f89c9b1bdc37a82a51af9392e5dc82ea9c930b3c1c08e4781820baa722c1650801390e00d801700853906175812706dd3786308860d033e378271fc7bd0fca09141b980a3023d38f635a8e369c7711046f54e398d7a184a71bc6670c1d38d635284f90de938ce0bc85c4900306cc32d880119b538c60d986029c5f23d46e8c7fb1b770bac622c0b90a79252e47d878711e6205447a87fb059e0eb41bc8dba8f7f028c3df47b79ba21edc4fa89e5138227a44a5855113e1)))) (q (q (ReplayFast.packedGroup 6 0x19a439e44f593b21e0c3db84f514ae250451a87691be20cbc1d6837917061d5453d88f511f619ec3fd8c3f0f0e336c1ee820d1b0a282c5e1c34f0e79250649f897d059e29942d185170aea250447a88f311f220dc438888b0af615a42b5854f06c2046c08c8a471786387a4a0c5a3128137161b089209b8313ec36386f4982319d45e349418eba2a243aa8d690ea20e9c5058c110d8a1b1c54189410a9e291a4a0c9bb128219d4319863508ae116c1008203118636c672180f306312bf6192830a91df210c229458583b62bf22bbcabd0f2e16143e38e3289eb0b3c2918a650b4613d451a83ad06f20cbc3aa88f511e623ec3fd88150f0e336c1758dd506da0dbc1ee81a9022e046c6d844f594ca168c3c185230f6e1d74544836111de23d447c87fb187e222c27a897f148e13ec789873d14160ef41928dc51df224fc4dc82cf1baa0bb42bb80b9061639a408444f591de23dc45e88f51876226447987830f6e29941b0875d1512168c1678dc112422a0c3258ced14f606cc2f186c709ea37da6e0c3a7077a375c50548ef8f0629941b085a31e1521061d683791b8115de06f82cf05da336c05c80a10702041406281730f6217142bb877a90730eb43aa44f58a46119c4908ced150629ec2f188ef1c6a2f342ff8409042a10b437e883909ea21042294e1f99da29ea6c1c2cf06fe3a72608c34914151e0e60889d71dee1edc3b38783064a28241908a6f1c3e298a6bbc6b50c191e0e53789d71aee3aec3c18a549aef29bc4eb8383059e298c6c18ec318d60ef44738a090ff60bac49c80b91d9e29e2608cef71aee273c1998c111d5535de6bb83331b0e0c8477b89cd1c3f3c247614d779dee0e0c2a88d7711ea23cc3fd8b9b16d22bec3998747034e17dc31e86a11c3e272c6bc8e9513a1387e77b8d7711e62da4635857911ea2e6c7684d778f6e3bdc3b383d71aee27342d18ec31ad20e9c70f4d779dee15446bb8ebc9d933b0c5254ea996d631aa6bbc7b71dee1d9c1eb8d770b463b24768892713423aa26bbc38310020b3c6b48755074e3b242bc8c6b11ce1fec5cd82eb017235da77bca711dee2a3278ac44d15653c4e1a38f1181e2375c1f7810a8af715ec7884ef79dee23d45cd89d906661ccc2aa863d0c9e291c6f38a828f671ecc3f94de986f237a24a5c32f12953bde77b8a709e23045c2b54f0f859e2ec443882ef018a002c08d8f0d893215c277bcef71ad21edc3b38a0b068e3c2e6b48a0b0eaa3c261d38dd69e0f05a405b4e339afa38ca782cdd912a93c0e0bc8f018f2e1f1a77fc2030c753bde77b8a8c9dfb20544164efb9762399a77cc1b314f53bde2d0855513b2291c1998df5158a282c54183bd1deb193c0f2873315a63612774c2cf1dd13bce6fa89f89d333a641b94ef19bea281a777c66b178d3bb66fa8a009dd30e046a24ee1896a2b6a713c55113f92c9646b88a50c511f0e00382448f6f1edc3e189f5138227a44f38579164a389c47a88f3187e3b82713c9e913ce168c7134b2593d2279c2bc8b2513ca27044f88ee911ea23cc5cd8b69124a2dd435089e11b1a3bae39983211b0e375c6fa80f10a920f2c1e684eb1d0d3ba64f489e70b461d541d683a71ad227746ec89e09dcf09141ba4ee5870a1d1c129836c9dc70f041df8abc9dc32da45ba89e10e6e1cec190834913ba0ef46c281e513da2ef4334895b13dd389e6b4875513ba0eb458c89e091ab1abc46a4db985aa36e26c6c63d0cb619944f58bd713c52b5632781e515aa1cca592c989121e27a42c389e70b46145c2a889f1164a23d447988f916d221c444589250e922dd42b5856904be12a41c3811906d2016c3bd883710aa1f1c2098499099638ca592c9e70a2e27a42d18587131225444878d690eaa1d444ee83a707820efc1d689e1164a27ac713836b91ce238441a856b0ad2046c1b584d71b1a20da713c3491312254448789250e92259c12f8e2706ee0e1c4f783ff07fa2b6c15f817f157a13247434b25964a19ec3348e769d430b547334e879316005c00d80191121389e35686a913d63a844f74dcf9b0a27723e1c7b70f86276c74389db070635d46358e2714b2239c5cd87fb14e6336c49c81a714fa3ae46e78a8e892f125c2b44eb98e66155431e8ba31491389e7138a728f871edc3e18eb9139e27347618ed7874e0ef44e18ed58642375a75cc7c30f6e0c941998eb91daa3b5a76fcb6918d53b567618ed514c53b5e5008da914dd3ae63e183210e763ae276acda913fd3ae63e18321064a0ccc1d38ea59bae282269ec5871a791f0e3db87c3139e273476183a7077a0eb470fcea51385367628b80bf106e15a40cb8eb88f870b3c3db83830f86296c70f8d9d0fee2d344098b3911da0dbc3aa856318d5367670f8eab1b3a2934167838305d624e405c8a691d6a238459c87531c521cda6ceca5b0afa31ac6ce88e69d57296c167838314de3b547558c6b1dba1fdc4098ed69d57239c4708b9b16721ccc3a9863d0c9e19947554edd87060b3c76dc2eb01723ad276cc8d1119e205476bcb3906de158c3aa4ed594de29342be8c6b11ce23845cd8b390e661d4c2a9863d0c9e3aae3628a3d178e29aa70fc3bd075a28045158b191823296c1c18a6f100229a46088e1f169a23b446d89250e661a8431e866517ae28f270fc38314de20045348a5b1822336c0d38e1f11ce) (q (ReplayFast.packedGroup 6 0x2b6c0ba82a3157939a66fc8a8f15f6069c1c182cf05d602e47208a4914e61d7454584fb1aea31ac1b0810d11d605cc72ec88b0b8939063408ba29bf30e0c53983331002154453e8a591aea31ac47387fb17362bec0d38eb89be3090c5484db593b626fc1f28df902e60434676803e9b17154452c4d83834e3972664c44116bf15545244afd814203823cfc1b3188a0bb23c1c27b0449090e16787b70f06090c4b6892b134a273c538838315fa1d7451583ad065e1e7c5268b5f0eaa2e2c3a98e851992239c47088ed0ff6204c3c38e4906de0f7c0ac8ccf9e0205ea664c9a5065e0e0c4b68c6b0e8e15f43508e6f121a2bec53481a71b692d7e1978383059e23d447988fb0ff62da440a87871c9231ac1b783df0afa163c0a685208f3f0cbc1d683830a462d7c2d0879f0a8e21f406f8ccf1dd92d7e19783ad07060b3c734875495fb090c3db878314e20e0c4e789a5125625b4167876914da2bf45af8a4d1b061d545c587530d9e0d8466488e711c21fec409836f02b22af43778517106e268c5348e290e79360e52688f316d233266358c598afa296a5eac19d04892d7e5af85a117aa0c947764bd596be148c1c182cf12ae1e7c534887d18d623845b48b391cce1d4c5008e2906921cf243ec2cf0ae6158c29e836f017221f25c1c7fb05d52d7e2918383134a24ac4b682cf0eaa23d44798b69102a31ac3a38ee506de0db435086a90d4604ac43c87950f32016c5348791023615943d787eb10aa20dc0ce82450eda01ec2f48a6b0cd2183c0d38f0e95fb1edc3c182430ed20ef4500834904860ef47848a00934706cc7408e7092971e643f58383059e252a3dfc3830fee2d3459c88ed0ea231ac3a386cd0b1e16443558daa8af71aa437a44f597161d4c0d4815905061dc2121c24309ea15ec76189cc8f372da4402457b8f06090c4a6898509ea1cbc3db83c1077a0efc1d689c3138e0d243ae89d51d361cf42bd863d18d6239c47488e10ff622f459c87510d9a1b1c3ce89d30fda20344908669067627244e88afb09f61a8c0da82b10dfd1bee2d189cc8af715e44e6424389ea1e0c3db87bf04863b0c1c1857b0b52169c764858718d6238459c875312d22684377c2cf11c2204c1b6828306de239c3fd8e9d00fa1e5c55e87eb0f823a0c28d8e6b023e06a473e457b8eaa23cc5b48d3d18d515de5ea8c6a84870eb41218769144e35b42adc34f0a9e2894209c6870e79090e3ae82430b460d8469e8a4b134225a42d18a61059e0e0c63588e70ff6238440988e9117a1d3c209855b0aee1aac15585bf0df515de1678c6b11c2204c1c183c10182169c77187bd0b4602fc08f837311ce3a3c0ce8529106d156e177821b042e06cc2df854f0dfa268a209c2cf0706168c57d82eb1baa39246f8440d97aa0baa121c38306c21e6c47088eb1672222c3a88b5f048615e45c188e116721d4416788e70ff63a74475888b106a204c1d683bf07821cbc20685170a9e15ec1b588370ad215dc57e841300b2362c771440d8ea21fec1d683bf0782294c366855a84871e6c4708b390ea22e0c3cd88eb11162d7c4708b390ea2204c47387fb17c60eb41df83bd07820e0c167840d00aa01640d78d831a7a292c05f854f12f63b8c3be87a11e061ef442d878f0faa171408f804709fe0dcc36382ab0dde090c0f7822092f71b34530440d8f3623ac4458b5f11c22ce43a882cf0706239c3fd8e9d12f6292c62c805701820bbc0d481b30a9e103457e8ee2881b218c09d8e6b106e103429b4c598ea20b3c1c187fb1d3a0eb41df83c10a9e15dc0d982ef017e14a441b8e710f8a3b8c0bc84d10b8915de57e8577134525ee2c6897a970725944ba86c70a9e25c4490896096bf26742c38ece95fb1b344d1ca7719da290a4bdc58b0b0e36ac3668a528f370efc1e0838318d6353c3a3858b0b0e15e4491899d12ca294c35586a31afa36ac52786cd0ea223d447b8c3b0f3622f46a8873d19da1bf43348a39042a2944228862892972bec7568e988f7f13d41c18783059e1edc291897b0ed2252c2d085a30b52268c57e8e4116be239c47087fb10260bac3df836e95fb0cbc1928ef293470eb4514494b8a46252c1c182cf07820efc1d68d6d123626544ae834f0e7a18f433d866f0d0e28b45178a250366178c4d1879d1706239c44c87fb0bfe316417749a38da211446648be492973b0c3aa894b145125ee3c184f507060b3c57e85a10b46268c1b0873d1bea25ec4ff80b9077a0c9477d82ea9d7b00240518d8304893aee5b48e669d570aac35586f69d3b00a401582ee9be306a47474afd89ea0e0c3c182cf0f6e3a741b08df111ea23cc61f8b69102a31ac6a7892512ce162c2bc86ab124e26843c887bb1d560dbc75b8ebb15fa27fa75dcced12fe3c4a755c579074e0ef475d4df18eaa35a41d38f051d3a1d443668755077e0f046b4878309ea0d841eb852307061cbc75588e711c223ac3fd881311163af4767855b8f2e3b8c43587e50ab637c47814ecf812e024c2e24ebd874e15e475dcdd713fd3aae6358d4f124a162c2bc86ab124e26846d54e9d8f6e1e0c27a875d14c20d8476183a7077a375c5034e6991ea23cc3fd8b691db538ce05c8eb29afb025c6be4e1f8f3206cc6fbc8ad0d6137c602a82cf025a049474c82ee8ab7171427d855a97070e0c6358d4f0e8e162c35787909283) (ReplayFast.packedGroup 6 0x24404a89b50cc2253c59482249d03046c08b80c492f72a1c4ba89b106663b445298ef90fee2d3459c88ed11b61d543a88c6b0e6615f4327897b1d013be61998383059e2bec17580b90316384450383bd1ad2084e47a8c3f1736361410987329c230d1c7084ed186660e0c4008a77059e3b4417580b91a8714f429f8573088231ac52188e70cca350a768c3330fee2d3459c88db0ea21ccc36286650c9e290c77c8a7e87df0fbc4ec47b78316176a1f7c3ef059e08447878ee712fa26e45448a35075a0de419787b68e7f0eb476844818ebe062c1b085db0bbe1cfc25f848109c21452793c47d082e111a45fcabd1dc622fa787cf0f15123bcc51a4f258bb6178427185149de70cbc7794f0f87de3bb61088ee78ebe36621f7c3ef13b13b562d985b11c850fbe1f78f0e8f6f3b5476843ef87de25fc77382cf04222a343db8eed0666233c2d08ad1031639bc2ed85df141612fc1de830b0a2a037c270854a8f4b2b943d24f23806e00ec4b78f218366088a78fc097012a1bf278ec3bf1e371b3c3a94f199cc206cc4d44f1783160d1c1ff4f13864a39bc5044f058aa628fa3bfcf050136027c3bf85e09e23154c5294f0f9db62a2451a87b7075a2e547684de99db628c41d68e050eaa23d447d87fb1bd13c2e28b82cf017e046c0584f058136027c2ef4f0189fa016c42d4e7d859e0e0473e4efb88561a947184ef9888219ac3088de3033e18d2773c21107de3b9c3b24ef78aa6289a779c3ad1da237243aa4ee792fe0b3c4be89b9151a1edc19988d1119e2ec440a8ad116723754776818b186e282c1de830b1b0a2b2c0ee8b8b02ba0a1c03e8d970fd602a47734eed8f6e233c59c897f1ad23bae5058e6f831630da1f7c2111cde0fba76dc333065e28ca76ac82f105a20ac3fd88151672375466d84f586de13d41b64ed186f23772767cac5145d3a664868a5c9bd31e1c6f44e6f95121edc4678b391cde1d4c363895f150539be2d083bd1bea282a4afc5a115890fbe1f7895f0ea937a65438de914610fbe1f7895f91ea2e6c3dbca8d15120ccc4a743ef875a28d43a886c5077e0ef41e083a708ce0b3c4be89b9151a2a2450583330cc21b1c366873315061e8446888d70f1e1f545d88b73008e062c1a38dd305420fec1bb880105d629ec05c866b020e18d431980e90402115c46142118f6e08444fa89e91cde36341f78e990eba27841d689e90eaa23cc5b4895f16e93b26337873c9d73170c1ef43ef842227d44f48e9907dd22fe36782a5117d3ab66e789670f223a0e2c586a90e89259e2c68585870e1d221f7c7b71cde1da410889ef1b1a27d44f489c10b0a119c33184fb12fe3a0c3aa88f511ee30fc61d88bd12ce1bd435189eb06c21cf433489ed07de18a4312844d0e52152406f80f1062227721f7c36103b607944ee80f118620fbc18e496793de1d544798b690d8e27b41b0873d0cd2259a741c21113ea0ef44ee83a71b1a1edc3b483491bad373e1c28db18d561d1a2c2c9e31b621d5447a88f7113230fc61d88bd1d723ab476489dd0b0a27b40f28c511b9e3a0a2c2c9210b0a373a764cead1b621d5447a8c3f1d7223dc45e8c3b11320d2449089ed1d0631465e686a318a22bd2756cdb10eaa23d461f863d0c9627b47568dcf03b62c1a75cc6c50d8e27b433a863503b624846e7c3210692373a6d8c98912a2243c1d383c1077a27741a48ead1b621d4447988f716d222f47558eb90b1a39343518e829d7333b44ad4db19316244436286c713da19d431a86330402080c22b845b1b62010a756c6571d0733b44f54d8d842227d44f487b70ece1d8c74c8e8313e227043aa88f517363ab43328d8d13c53ab677589f09d0727a47418e998b46279a747c3850e8d3a0e4f889e90aaa0ef44ee83a71382278c6c68e8f119e2ce474187509d1f27c476a87329d070ef44ee83a71daa0ef44ee83bf07820e9c37383d713e226244a8873311ae2dcc1a38e830da21e743c587ed008e3a3c112822304aa0ad2747c9dd03b63a16078831c9d07278c1de89dd0dce26244a889ed1d0219c4362898b1222132431a8201040633c47214e81877e0f044274e69916a1b526c6c9f113d2270474087011b1a39a2740c9c113e2193c4f6863d178d39be10889f2917f22fc3a94e698aa227920efc5eb03be1892703c53b1bf3106425c84469be304ec56d81b11a1131862aa89e28f1b19ac5eb42118f6e0b3c1218943130226f44ed8df1070637e45478211065e28dc3ae8a8b18c229f40d986570d461d1c47388e911322f8c3fd88bd18aa38c42fe82ef150a107c2f285e7017214fc52c84290856268c06080bf14921e343b98675008e1e5475582ab0d8a226c1104c6193b637e45478211064233b44bf8c609b6b153c5394c61865e28dc1928a0d06423c42425c3ef1bad0a8e63085c48423276c1088a7d054624e2108c21105472d344768d7518d508464ed8df9151e0e0c53982cf15f60bac05c821114b2161c63588e711da30fc3c3854f149233b41b0834f054628da108c383059e0bac05c8afb034e276c6fc8a8f14e639045248db50b4216fc2dc853f18d6107c4738df50a8e30fc4258545141a037c226830d0426084423c4db593b637e45478afb034e0e0c16782eb017239044bf8e69146e1da433d8d7518d61cf447388ed069e30fc3c382a3941a36d41d48e0682eb))) (q (q (ReplayFast.packedGroup 6 0x27fa240c5a10a8a37d42408d6c86d702ec73689b1126e25d41b5897707060b3c24b8383059e31ac3a3858f0b222c843cc8adb115a1ac449c87f710262ce41b6836f0ea62e2c0ac828315790dae4bb89b112ea0e0c16785b706d6125e47388e10ff6204c59c8afb1baa13d21b5ca53136224dc1c18c6b10fa21fa05dc383059e16dc73c8ef301761d5447a88f30ff630ec5b488151d3a31ac3a38dcf06da0dbc35486a30256125c3bd879915b61e441b587c10fd621641928eb509e615f42af886d048a386403b86cf04fe20dc08f800b0bda192c31488bf08de13f2436c7fb03520674177852d106d157e03c807b1d7a047a279cef3064a3ad409584970f2230ec16785b709e621e432586c703be157a24bc06b00da01bc4ca8aa713521d7c6e38b0f1bfd0dae3fd82cf07060bac57d81a902563a7475240bb9cf23bcc1de8aa70175085e35186fe817739e41de8ef31d6a085c05d88e116721d4436682cf0706239c3fd8e9d11320efc1e08abd06d606cc32b86a3134617f21b5c21711c22ce43a886c7092e3bcc27940bb91c22ce43a886cd0d8e23a445e8497077e0ef41e08ef3070613cc32b86a30ee202ec04b80950dfd02ee47388990cae06cc2fe85e50e4e38c43fd82cf05de3a744708835102623a445e8abd01761eb4428836b1d0212c4786477192ba1d7c74b40bb9132195c0d985fd0bca179c71887fb059e0bbc74e8be3157a1e8409d8e710faa02ec0f78e8d00b20aac21686ff08ea088210bc49706420efc1de8ef307060b3c63587471b9e1aa43518eb51e262a9c10b85831e561e643c886cd0fd61d446a884f311ea23cc61d881503be09141b9855f823615943b6821b8bd220da10bcef3077a0e0c3a386a3154e3c4c75a86a91b9e31ac24b83bf0782086c2c88f2d0f7e1dec3cc87c10fd61b343a888f7117a23cc40a88f518760c8477982cf1aa213cc0ef824506e6047c05f82ef041e085c31484cd0df9086e7798aa71e263ad419082cf0b6e21e409a812b1aa213cc363875111ea23cc3fd8c3b102a0bbc0ef837304361dc2279c3211296385210dc2170352086c39782cf0b6e1b343a888f311ee205445e83730dfa091427987eb10da157a4a5c73d0ebe384a24bc3bf077a0f047798383059e3ad47898aa71296239c47087fb102620d459c8afb05d637543a881a90d9a2af43f2824506e6049c0518adb1c7e1dbc2c08dcd092d2a9e4ca85211319252e1c187470d5231ac6e78ef3077a3c4c75a83bf059e374c6d5877b0f321b343d887eb0ea223d447987fb102a2bec175894b03522a9c2be80c49e27244c290891a9d6b257429089549ba70efc1de83c1059e3ba409587fd0fee2dcc4098b3906e61d4436386cd0dda1ba475a82450fd61f9c6e9807c9d6b06a40cc821e9cf30e0c1678937136239b43aa88f511e62da440a8c6b0e8e3b941b78e7912ef0cbc19289769cf304ac25a8799115a1fec49c86b09cdb0ef41d68977940e28c4290c75f1631084e1f7821112ee084c29085a11cf20c947364e799cf2084c29089b512f224ec1c182cf1d6a16ac2d68ef111ce23843fd881316722bec6ea836d1e3a06a43b84ef18b5a16ac1c182cf18d6373c2b185810b060dbc56d881b157a23ec78e4eb5842614845314e7f87060b3c4098b3906de3c745c581591cfd39e610985210b420ef4736cdf51411350e35186f48a430e0c16783330cc2253c46888d7119e2da45d88815117a2ce463587471b9e3a741748f1d1dd21aa40d48d4306de3b640ac89a10a41350e77482cf07063a743a78f1f0f22252c3f185631cf1084e5438333136224dc4ba8383059e16dc75a82130fee2d344098b3911da0db41b7875318d60a0c0ac85631cf621fa109ca871d6a0ccc1c1880114ee26c44ba85a1059e0bac05c8d4314a63bc41998383059e0ba4109838306660b3c17580bf0ea62e2c7898c6b11ce30fc7364f1386663be616783831da314cc1754d438666350a75ac3330b423ad45a688db0e6619943278a43158a29fa75ac3ad14620ef4503833307060b3c754c2eb160b02e44bd497787de25dc5824e119dd237de25a8de98f3237da582cedb160a3bcc77c8a33132a253c4678b390eaa3cbc3a84b059bd22a1a4bdc18b1c2125de1f78383059e08444bd89770eaa23d447987fb17362da440a8c6b0e8e373c1b6836f0d421aa43518ea906660c944db8a7914123c4c0c5803f1c2202e453182ef0afa069c5828a549d5304ac16783831d3a2bec175894f035226d4752c7910ef61f8c3d8824500ee14842be8e8092ef0e9c1de897706420ccc7524977877e0e0c1678ef916360bac6ea80b912ee23d44798b9b16d220544a78c6b0e8e26d42b98ee90d52252c2be853d14a925de16783831df20bac05c83bf077a0f043a886c712ee26d4768894f1d5223445b48eb492ef1b1c36283bd1e5e25dc5048a811dde3cc64bf8e6e9e5f1b343638dd5059e2c6c1df83bd070619844a788d111ae2da45b98c6b0e8e3ba435486ed0f2a36ac6e9c7d5006e374a796c5910b1e36aa795c5810b0636aa754c9b5133a253c2be8ea89e1f238441a85689da32bec0d48dd5136a3b444a781ef11a23c3c3e94f29903623b2787c2cf07060bac5b4881518d63ba471f4ef987061fdc5a68b3911da236c3aa875118d61d1c6e7894f0d9a1aa449d8979136a36ac2c18a629da3) (ReplayFast.packedGroup 6 0x1d1c3a9825b084e04dc44f8b7995b62bca590c63f0bc61a8c78f88bb117222645b485fb171e1d1420f899d162715cc29d489f8d8e18fc351828504f62f3444f86f695e713644d1c15f1579252e29e853f02922de243fcd7b15e51f0e34284818092123a1f7c65b0e65065e00c801b008100fe03c82110902065c1cf876107060ef41d3877f007e20043e1403f87de01e41088197073e1d843bf83bd074e00fc50143ef80f208440cb839f0ec21dfc1de83a707de1f0e01f8a0887df01e41088481032e0e7c3b083bd074e0fbc3e1897f0aa621fc4fd47c380f208441cf87610a2219f44d188e11672062c2f085df029216841d287510d8236da1f7c33300f208442408197073e1d841c183bd074e0b3c1f7897f12961f0c47387fb17360bac55380b90bda27ea581c18b0219252e1cf89fd10ff0d1c0c58403021a09a44a547c387061d1c3508333073e0ef443f8b4d11b62a9c4fd87c3068e062c71b810d04da252e0a283a490ff31ac1c18573066621fa1f7c07904220e7c3b0877f07060b3c28889a311ce1fec57d82eb034e02e41f789fd068e062c20185e10c2b09a40a483a487df19f41f78441005e150430a859717d1157e2d58be4832f12041c183ad077a0e9c03c8211032e157c400894a8abf28b43b0855e8ee315f453141978ee20eb41de83a700f208440cb894b94661d845814197875a0ef41d380790422065c2a98a250ec2252a0cbc33309020eb40cb8d6d145215f463588e717361ccc3278e01145d065e199848107060efc1de83c1074e01e416782111346239c47087fb106a2ce474e8afb05d63b440d387610efe19f4288860f19de065c5f4814307fe177c2d08751068e25544c68d9d13fd268e10880790ec2144463585731ac5200619988008ee312041c183ad00f21b9c10887711db624744cb89951466289c48d8801145a268c5128aa711a22da45d88c6b0e8e375470849a38cfa110474585730b2e31ac5f488e70c2a1fec0d38afa8ee301e4108876109020e0c1d683bd074e1dc42af89a310022c0a43fc2cf1b751dc603c82110ec212041de83a710fe1dc44a589a316062a9c4688b6917623b72581cf1714112a9e332873293470c840c583fe92ef0b3c1c18dba92973c5c4fd48bf806200d42a0487f9e2e27f23b8c67d0a221d843bf83ef005e1dc40c587250bc20b0c2cb859500d11f7e28487de90fb15242758bee8f87291452087bf8c9e1cca3b8c7610efe2fa42cb81968e7f19f45fb471385da2d0475746ef8886327a01fc18b068e100c13483a5029205142f0810d0a2200fa374c50f0bc117b60c583470219157e5168f171405065e3b08be90312065a2aec5170ad513ce468873289030eb41de83a71416376451a447785861c821f7c5111625065e20087130bc101e610883ef0002275403c8196833b3a9c1b64197929a242c4c28383059e067424089d7032e1d5478e875317161b1c4e9847711ce23843fd881306da0dbc0ac879700fa2af43e087eb1d4e2bec1778e7d064202fc08f8517106e39c44a089d0890325344c28383059e13cc23b88e711c21fec5cd881316720db41b78f1d1716056455e87cb0fca12047538d891b0e2c1417744f596060baa279c19d0eaa065e4798b69032d06764a6890b130a0e0c16785b7033a13d44798f1d171611dc47388e10ff6204c1b6836f02b21e5c03e87b10fd63a9c17780a3024e03120cec90b130a0e0c167819d0ea9120655582e90326093c0dc4477929a242c4c28ef11399067647a88f30ff62da440a8c6b0e8e373c1b6836f0d521a8c095877b0f3221e43d887cf0aca20dc0ce81b904273a041774079877a0eb44e189c70a42084c03c436b8ca62742109c5a1077a37d44e1419798d615f44e640bb832e06e203cc9d713aa3b5c1d689c7077a270c4a6890b130a0e0c167807913961efc754407987060b3c03c88e70ff62e6c17487331556069c31e865f13a22e8c4e44079929a242c4c28383059e31ac3a38dcf0d421a8c4e880790ea223d43fd8b9b05d21ccc0d38ec480f31aa436686e91b561ccc5818ee880030fbc108821301760dac2408001065e0c947898aa700020c84197832500f21cbc1c182cf0b6e3ad427988e711d223845f188bd10262ce41b6836f1e3a1d4c5c581590d8e1bbc55e879d0f42145c3f288670faa20dc0ce824503de06bc35582ab0aba198c23b822089e7000419783251d6a3bc427940799e2601e4773899480f31dc41c182cf0b6e13d44798f1d0ea62e2c03c81b30cae1a8c3a388e711c222643fd88130bfa0bbc1b6836f033a17940ac80a3157d13d61c182cf16d2205463587471b9e3bc41b786a9025621e203ccee71ca61cf2000c55f09ea00041c182cf00f217b427a80010f861fdc39f47c398d616446e7858f0f321fac1c1857d059e204c59c8e7f06da3c743e1473f89ea3be4635407980f201d403d85ab1cf513d6000855f09e9000639782cf00022c6c17f8bb11e2620b439f455f92ae0e0c4d4855f135a2c3c334875f132a1cfc417882d0ff62da457d874710db069c63e455f8c961b1c6b08f1e89eb0e0c16785b709ea157c2f6c8e711c223b43fd8c3f10262ce43c38afb1baa0db41b78f1d0e7e06a40ac82450fd601f401c830b1d69157e1c18c6b10fe3bc443e896489eb16ac5c580e310fd13ce7738a288903120405d44978a42)) (q (ReplayFast.packedGroup 6 0x133c4d14031802235aa017c38d0e9900960f18e5f0c49008e0d682d105d900561a2831c80270d3468f4011905200444888341122900460088321122900464148035006200bc00a8013002222fc7b688b10aa61544449892d01e20414011893508ba152c2e7848a8047008c4988015002600447b688b1117e20a4749834b111a196c0d9802f0aa224b4737891d0e6623445d580250a6a3aba7b6c829069e24527b5c68915fd15de2bb8afa9ed31c0c2ee49078ce62f2a480c389036a0bc2012c023126206cc5d58bb118aa3abc17882ed04be0e2c0118931120e0094259842512021e427a0c5ad0ea93cb6150871e9c2310842f285fe9203240401282d305a21db2677c44d19e52516284871a927b0edc56e49159d2620a20a9c15102a61d52448c299040d008e0098011002a008c49e8f691122251448a8cef0d062234000888291c70a6c10348c3855e0e34689488f87ba1d1c019cb691059008e00a80130022230c70880350066184c350801500260044011888d111e3d0447187329c2300cc00a8013002200c41bb82fb1122230c1c18882911f0c841998f2c8047005400980110046223c4634ca783061762447c829068a3a4a011c0350066008c33f86108047004c00880151ed62244653888f0662230c1c680231c22238c5584f6b905200c40198f67867e0be213cc28504f13d460cd819105d109e613c83dc994f00d40198ca69dbb0b6428d88729d7b028456b4915806a00cc75e48298022004c00a891510520b544414ce1818614da414c829123a245400a8013002233841d4888299c33b747a889110642338276ecf51122200c40198edd1016236c7b68f6712793b7600a801300223b744178b9b1ed622c47b6cf51122200c400a8013002200cc17c8357111a1ccc32d8f4112613dae7a889111ed300c40198f6786b60be27b2c57d0e913b7648a830b1ea22444414891d006200cc17d83771db93d8e3ad8bbc9ec30abc7afc4fb0df93d761c482e91eb709541ee4f598b0e2d727abc7cd03713d5626c86229ea33d444a24f53905a2da45ae4f51905224740088013002a230c1c68915059a0c8c4838901006200bc1d98f510616037c082817307be20bc41587fb16720bac3a98b8b1e7a02846cb4f51871a241c4808025100a30fc5b48bb1105e23d45638b5d05d23d241ef87550ea62e2c12e84b5026209f40a98adc9e9f1f540f64f4d871a0ecc166832311ea23ec3fd8c3f0f0e0ba41848f4b841a3d261c683dc9c8f0e2c7234c0186460ea46004f478eaa2e2c4424f458eba1a1c3a04f43881a1d1a7a0c035006618f43084f3f89ae15c279ec3c506163cd60ae87549b631ab47188ce589621d1248cc0a3023923261c98db090430e643bd8820917f004c0088015117d20a60088013002a20a446148bf99ca2322414c9191052245445f8f3512213cee2c787449e7307741224f37877a0b5459c8ad11ad2383c18548bf928a0ef416a8907120200941c18f37117e0bac3fb87fb16722b4440988e70ea635a45c5830b1a960dbc7728c6b0e8e05743ce84b502561e4245fc383077a0b544838901117e31ac58b88e711c230fc59c881306162e2c1b780a102aa365a45fc015002600442b98533117e232279bc031005e0c845814829928a246448a83bd002a004c008892d1e6a224476188289e6b00c4019835305f13cce3bd8821072d3cbe39987a9119d2dee0f2832d16f6253a796cce112213c5e1e08d469dbb3b741ef4f1387c604bc1ee4f0d8d9a169c3a84ef983ee0f2c18e4e11806a00cc7084ef3836a0e241744ef18786352c3a94edd82e6037c018802f02093b5e1d983089da3062c2014ec58cb606cc574cae90e653af635a86129d6b18e437082049d5317942f3876c8e2706cc3894ea586c61cea66eccdd1c613a763638d129d2700c40178e929d1b05cc2ec4e7f855e242273ec6331cf718e437282049cf31d7c5d94e6d8366195c1578b79105e0f7271fc10d021205840c64e158182384e215842515ad384635086a30c2624c26f8c7a911c1375635e86bb00d1374e06c82f69b8f202c3964db78d6a1c6a6cec2cd0c7e178c62a88cd03ca22541c68af915a2189418683c98612056c1e44d6186fa23926a8c1cd0c1d332e15786610df9327e1c6832f03662de2647c3b3059a332c5634c51975622e25d1c4fd1be221625bcc8990ff62d962fe8b2b8e520ba2590c4290a2e23be3d285fa916f073435e86bb05ea0be40a28068908f179c168883688df0e4c357874688d3179c1688872885b1a8c2f1863f0d8e11bc3a8842d0c462d9464788a1187600b42588bab16d222ec57a87471e3e1bd409b825b00b62edc2dd885b08e613f2216c6c708de1d4431f85e30d4611a426c8847117622e444c8b690bf61d1420488ef096204ec298842c913f00f45bc48478d8e11bc3a884d908d200f43a9889f02be18fc2f186a31e3e1bd43ce877d10ae211c45b85fb15ca23a43a284ad0b7613f245bc4d90812114a237c6c70c7e178c35188f511e623dc44c8c3b16d222f457a85fb16562f3462887450e8e3c7c37b825b032212c413c813715b61e643f787cf05622b1c0db44698d8e18fc2f186a308de1d4447a88f7113222f423485fa88df1b1c59086c70c7e1a8c45b846f0de922de01e86c70c7e178c35188bb117222dc44c8b6916722bd42fd8b2b0e8a) (ReplayFast.packedGroup 6 0x1a8c4d98c4f0e3e1c843b3866f0e6a26bc0f28f9d11ea32f27cec3b30136026461f830f01be042a7c9c07f0102020c3ab89a71f26263a7c6c9bb131e1a843ab89a700fe02040418f8c989f1b1436c8753135e23d42f18645168707944514793931e1d5c4d3809f013a020403f80830f2626cc5a186c5189e26dc344871f0d423e4e4dd8f8d9b3e38362bc83071961381604e8099047e067c11e4cc7847e08f40cf81d6989f01fc04080830eae269c4c7879313662d0c362832b189e233c59c8cbd9b3e32c62d18b8898cf106c2244c4f8e66190432c89af1ce6266a5a1c98f013e02645a189b70656319c47a8b9b0e6618f46274c67931e0ecc3a94b43931e0ecc3a9879313661a244c783b311ea319c5a1898a98cf30fc04e809910fe076c1b1823c8f27263c3c989b706562aac4678b3907661d4c3ab89a718ce1e2264cc9b718db1d5c7c64c678d8a1b1c5d089ae8f271b9c3ab83d70bde1e4c1b1805d18a71da40294bd38d9e1bf23c9c6e70f260186189809d0132020402f80610a7614f42238021082e152407f80d90e7a075c33b820904691e4e1eb87570d1a1dfe3b487368eaf26ec3ab899f0efe1e4c4cd8bd3136e1d6c65a89bf136626ac2168c49135d2f4e3ab899f01322f4c62b8c6d132e39bc4c74bd38eae267c3c9899b0626026c04f85d9137e16843bf8bd313661d844cb8c5308ba26bc663873318ce233a629c77f17a626cc3b089970f26266c189809b013e17644df85a10132124431e868b130e38144c94bd38eae267c3c9899b0626026c04f85d9010626fc74589ab1376168404c808100be0184373842d15561b0c4d788cf08ba2ce45e9875109421b1434f81a30c751e4e3ab899f13261e4c167898b06263de24a4c13107bd1e4e4a489930626027c04d85d90b421e4c47a8839137d1e4e3ab899f0f26263c4a48c53136e315c4dd899306fa026c04c87fb1736325c399810d0cca0d2c4c347939292314c4db8c571376264c1be8757133e026c04c83a905aa1e4c6bf882f0ff630fc18580df020a325e05c82eb01b2262a3c9c99305aa25241d48c53136e315c4dd83d70efe0c4c04f809b011e020403f8905010617644df87650b4235a473386e71b3e23d45b48815187e2e6c5ba8ee51a622a9c2c085830f260aca629c9bb1292264c1be83130eae267c04f809b0bb226fc2d0853d18be263c6b488f50ff6314c4c7808100fe020c06c83231d0d314e041808100fe1d5c4cf8c911d0e0c4c72d853d059a20ea5f9c38d059a0baa4a4c77f06261d5c4cf809f013602644cb875f0ec226fc4db89b30cbe17642d08e6f131e31b43998c99119d217e2c1858115b51d5e64b8bf3132e26ec4df809f01360264040807f01061dfc3af8761136e26cc18985530bb2266c73785a11b3e32c44c7857d0a2e1d5c629885f10c62ce447387511f261b1436389ab1dde26ba3abc949011e020403f890501060c841a987331d0e234446782cd16d221c459c8ad11e7a1d2446485690ea21d5c1ca8e0c98a7027c04d8099021a042c05c854318a614da64bcbf3132e26ec4df809f013602642c78cbd0e8a238459c83130bb239bc2d08c97131d32f64dd8bf3132e1aa44d987610efd32ae1c88c658b221d225f9c9bf013e026c18985d90b4231944dd89bf197a26dc04d809f0626176403f80810106367c2be85171f3a315c47a88f317362da45f9873316ba26bc3278caa9f3b168404f809b0132043408580b901e2150c4c785531712266c47a848b10c6107c29b4cbd937e32f41d98e5a997b026c4df8313013e17642d0875511e62da465e405d8136026402e810d02163e6e05980dc997b26ec040807f0106367c2be8cbc97e7027c04c8c570aa61ccc4cd863d17e53e66195830e9f2f1b3c1e187529f2b0d146834f9393760c4c04d808100fe020c57889b31b3e1a8c7c34f9186fa1d1a7c7c4cf09ba1bd25c2c3ad17092ab63368aac9f1b15444d34f8b84b20f723a6c09d013602640408321020603a44c78209065a0cac1938987132e1d344c54f89995e26da7c0c6a31f0217ea7c3c57d0e893e1601983de9f07153c4cf4f8195ca23a43a24f7f864a23327bec2cf13252c463358b109ef7026c04c834102151d5e1e186cf0ead2e9e5d389b29ef3036429e4f778bfe1ca41764f75937610b44d94f73867a0bda7b8c37d13ed3dbe162871c972319b45c84efd8636224418c490987520b544848efd06d93c6e17c82f5028a3c6a7b6c2f905ea183c3088145098a3c6e13880689dab09ec78d4e938cee2d0a731c7450e921aa41c387908d6317d43584e5990ba23e2721c6e5140a10b45064e0b898e05240344dd58a3a382a6cec8990ff62cac2ff4d6b8a22175a68fc67319ef07e431a4c0f8d5a303a462c98f0032005c00d88c499d333a42dc874899d323b43c38e58998b1d4c5c5815304fa2af25f4ca35144233a45054b918ce61b0a578c5110ec217824d1c02d0056180a4a9c3bd15960c243628b9090ff0b3419183088023004443f494b80223b520cbc011032d24d60088dd4916f004445b49318022252a496c0111cc524760088e42810b0044042404180220102021c011008501160088044922b00444a9491180222fa235cc0110d7122fe0088af080d3004403448b1864a3672449c4c5088d2236130824a90530c9c1668cf70e651d361a88cc4806b))))) (q (q (q (ReplayFast.packedGroup 6 0x68a046c4e718cd020e0d0888c8103123c270849280ff11ec01780170036006448a405f805e2f0202ec019123900be3ab89a700be26ac02e899b005e1a044db8313198500be4dd808d0106020403f8c1f1d0e017c4d58757134e00bc1c686a118ea183c4cf81a70b0e02644c78bd90135026601786a118ea267c3ab89a718be3132046c08d136e265c1b0808d136e017c4d5805d0131023602e899b00be26ac4c989870d0a023263ac05d1336017c5eb89aa811b023402f89ab00ba266c3ab89a70c1a11046614993983e082c39787571b1a264a189c31300ba266c02f8e8b1355316e1de8d84983f01744cd805f1356327c4db89bf86b633b23c9c38d01370c8c62d405d937626fc63a89b701361d5c4d3805d132e020403f80831b3e264c1d68ec31981017602e84670106307c5f78792983f307c02f89ab18db19a462bc3610e79312617482f118730b4c0624bd39daa2f4a4d9c0f106820c6a04dcc57133d0236350802f137501763ab89a7062614ec7c1402f80ba00bc3ab89a7011a267c02f89ab136626dc1aa809a962319ec586405d811a267c3ab89a7189a396c3ab89a7132e01744708b39010201fc0418cbd137d026e2a7809999da266a02ec757134e0234557899e805f00bc190808d00b900be4d989b70106020403f8e87011a267c3ab89a70b0e017404c836111ce00bc4cb40998ff626cc4db8083010201fc743808d0136026472d82cd00ba0d844cb838d05d602e408280df191e26fa4d9c08d18d926be1c18f42912f0df473f478986b61cf2046c08d136e26cc02f89ab0e9b1a0c5d3409d8b4e2f92046cb11112e26cc02f89ab013a070404680cd0e9a374402f89ab162226cc04e81c1011a0334624409d8106020403f8f891d0e225c4d78757134e26cc02f89ab013a02647cf8c39047e1a143c44c3980be26ac190835d069630e44cb898f0e660e3416688d11762325a7cfc9b318920c846e8c35d0696265c4c78083010201fc7c48e87059a0e347cf88e7062637427cfcc030a793e264d9805f13563df60e68cb981b232261ab82f89623017c58889aa980715cc3a24b1188760c4c29d498b871a322244bc9bf1366017c4d5866d013a02644c98b11136e225c4c78cb91ad223cc5b48cb5131607346014cb587061d1a588cb1118ea266a657c1cd06a20bd263ac757195d2e9e1b1873c9623017c58889aa9367017c4d58987136631d44d78cb5136e19845d34cb5930e26cc63a89af00be26ac65a899b0cc62e9a65cc3130b4214f439e80ff0a8d32461d9887e98eb017c4d5864f0ca226dc65a899a985f096c12b821e936726cc4db8987185e262c63a8f9f1972265a63ac757134e020403f808311a22da43a285791b3d30be199873311a22da463a874696a3076c5a849b3930e0c4c02f89ab010201fc0418c911d0e30bc4d9867b1ef6265c563838d065e239c3fd873d069e263c29e82cd192d3dee3ae8dbe985f020c040807f19223a1c02f89ab196a266c3ab89a70136026427d8f7b132e0d844df810b01be1cf433489af0d8e1bd445d8e5b187e3df41928c2e9ef7336445c8b69158d017e02f89be9eeb0df47c880331cfd381605c810498db31b44cf4c9f8eae269c2a883131ef2267a64cc38d193e3256473874688ff2b9423f4c8183e60c5a63fc01d01b9312604d8099021930761d48c1c986b0d5c06c8d56983f1d5c7c44b6597562ec45b248b18d4622c23cfc3df07ca09ec159409f859a0c32047c5e7032217f2030c6d30ea60a147d1405f80be233c56888d11762020c040807f013e3a1c03089b7011e265c3ab89a7013602642a88313133e30dc61a898f059a307c1ae879f130d307e04e809b0132042c08680df192e31fc185405f80c226dc3ab89a700be15443998c35133d017e04f8061136e023c4cb85ef00be18f432d898706ba381460f409f811e265c04f8cb9133d027e64c80619892266c04f899f011e265c6408d990eba3dd44dd89b3192a1954041808100fe3a1c2f783130136026429e853b0172107c61b8e5b00c20b344c381b31c620c9470e4f75813e32444cf4ba9861a2ea41114c81811e265c4d78d99011e265c3ae8f749893023c4cb8c49135e3dd4631c75d1749027e04f89af1902315e3ab854f134d027e4dd809f011e265c3ab89a7085a161c4d9875d06c2027404d8403080a0e9c1bb8c4b98e61d4a04fc08f132e1d5c4d3809f013a1b1436389b30eba312c3914c158d121cf2557c5870e891e4e3ab807f010616d42a2408f8f26317c047490597620bc2047caaf0f2626dc60a89af0d8e315c07886411f3e23445d88bab0bc6026c04c808f010201fc4828083020a042c7bd80b906963a1c480898703663b1475782f109660e2c1c68e08982b26dc3c98757134e1554700899a9613095c1594aaf8f26318c31e85ef00be2c2455789b71f4226bc3228987069a3054702ce0503ad3e8655789b7112e31244c3865d13352abe31e865b0c8219644c389af155e266a584c63d013a02647d089b70cb619044c389af067e2c227d0c63d17d5318e6318fa09f47178c3124fa19f4226dc62f87929f431d4c47a8b9b1f3f315c3994c958d4626cc3378c949f3b067c0e94f93866a0fba7c6c6a70f21313e1d985e30c8a079467c86248f27263c3c9898706520ecc3ab89a707ae027c04e808100fe020c4dd8f8d1f26) (q (ReplayFast.packedGroup 6 0x1544538404b88fa105c0255075945a0e344f55073855e28b2838c00113e141be6c38732a0db1d843905069a0d241ae1088a20a0d308445118a19143610b450e5067859e2fc2832c109021604fc06e4fb79f6e273a831cfe7067a0bd2830c3531ba5417e1ac82f4804b0b3401248b1937a26044ed8a7d150a27d44588a0ca0bb0b3456a505b958e1d145138587145541662568878a0af2a0c2be8a5ea0ab019403383a4a0a7043469c897ea0a306cc19782229df31d8477c4b358c823e8c59a873287730ee41dd8abc8dd31d84374504f857641361e58402a0970b14339823ca09301a47f38fec99af06fc66b504789863f9a822c5110bbd410e16e87a8a03707d480d504181ea153281fc1c905f940f60778196a07719b431a4da7822e369a81cc3351bb940de14c8204a06b054466750338cd63eaa818c9cf0cc229b2817c383196a40b6794836e863b03c41a3831ca05707dc18e50298b9214ea813c2bb04694096076831ca04711840225021a032010280fd00b0c6940761c683dea03719b431c500d88c60f341e5900ca033118431d501793763e5280ac0f92015404e1478720a02305b4805500f879a017c19e83cb032e0c6a806c0191ffd402e37286e3032d4026391871b04d60b1a803c7cd0f2940165b98224a007244438f5001867e341a689c2af1a253ffe2308463002e01127fec203125a15325bdc33f16f53fee03484430a753fe65b48d289fef18d4101807e9feb099c1644ff39f5e14f27f8c97f02151f460e78f1b0c2509fe36e82bd0e3d06460c8827f049e1f427f7c35d0316041a5e2cbc50b893fb606a82f69fd726cc0788dd719e22eb402f4fe98afa15ba7f3c39d073601a2106c38d04f20f741748f5d041a1f460f687d103713af61d9861f0bd23af2770c38d105e239c47a8f4907be2b1c5ae8259198a04c47704bb987ba2ee41744fe58d1a0d3439e4ebd871a0c8c166875311ea23cc47d87fb187e2da43c3830906162d745638f5d05d63d4409a84b51d793f8e0e086109fc3165c35c4fdf823639c27eecb6916e93f6e0e386129fb323445b48383059e3b646354f2b8a12358a42fc8d1119e2da459c8f1d10be3cac36685ab0ea13cae1e08dcf1e561e74731485f919e2ce478e88d116d2373c3aa8b8b0b5a1e7455e885f1cc52c9e1d48b269faf092400c47158bb21c542ed4fd58cd601fa7e9c0b90a810d9617a836505f5213e3a98b8b109d3e2e12f8f8a9eb7096c7ad4fd186520b5c0ee8ed69f9f3f3c4e8864f14e93f3e320865b13a5382e53d865b13b100be0178e0a9e3700bc78d4f6d805e3db24a5c02f129524d60178934916f00bc45b4931805e24c2496c02f125900660178018802f00bc00b401b805e006a488c02f12211ae601786b8917f00bc45f4aed805e2bb2034c02f00d13f3612f8f328a33146428d8ac09f9719040da8af504be0ba27e4c5e30c8217ea618c34b186116662e485989f8f0be40df80409f8b05046e94fc386622ac261ac02f06ae30d406c853f030e0be429e84c3039201a2008c0d900213f0613681d69f7f0d2c6eb4fbd805e07346a88611098a3c6a7ddca8b076628c27dcc72906193ede50081e514d52c9e1958b269f6b176c2ef84bf0a292c9e59387329f671d6c5d24011805e374c17c80111f6309b40a483a2806700cc7c84f6981aa343e1a982f6976b1c047b449bb805e0c6c31c89bb0c690f6668786f4804b0c940f286450bc606cc2ff8895113a2be456887e1169a3e8c3138309061a009410f82e905da136c0ad825707b204cc3ce8bb49f5f00bc2ca859700d13eb661e8fa295d3194c5744883805e006400b801b11053eae01784411d1618343088973098e09bc0344f8386be356c4f689f509ce27bc69c8f829acf0794328862689cf0d7c6b3441b89ce106c2504b078cf22c1a7d4c0f7063d3e9e0e082969f4b176c38885d89f43199c31a4f9f8c8227b27c4c4590a8926ae34589aa9f0727ac21689f29e071d847b747d18fa21f2277dc38f055a0f7277cc18b0bbd2c9e46d8787119e2b44468881516d20df416a8b751f22373c6c2836f06da12d4095879104f2066459349198ade15a40ac89189d8b1a2c3924e8781ea0212736c8f31595396e1de82d5062137fe10889de9bdb1d140718b889ba310b44f745cf805e173c0c486b90e41240e0fb89029b3f02b408e400f824e003a6c6c4291f01347e65280e31f21335e0fa823a9987080c31a4cc190e623cc3ac4cbd89d6017a64fcf91192f038c41c4c8f967220d43aa87510ad20a2426b884e98eb277c16a89dc981b0c8c6064c679be21d1262fca19036627124b1c9631385316650e86a31431065e0178017032d307e2f18c1e989b178c66b4c1f8c46191431f89d497ab34f462c8a4c978303ac06e810c974703bc2a34b7b83ee0c5a579c18d027e0124084444b891e124425e844a937705ac57649b7809208fa4d5c0490479269e14d805c933f03e42a3405d805e01724a9cd3d0e89166e16a8952807f0b7c01f400184160002121c2df048516662cc80650b35266e04b8ba2807f082c01f4997865e39b24c9c64f16f501e616f8078931f00ec6f649878646323a48ec3331d8924560498f0291ab24cc6ff46ef8d7e1bba446c6571df51d5e32288d488f71b8468f4035812e00d2189c03d15e5068e1a28ef88343094c5ea40998526) (ReplayFast.packedGroup 6 0x2c9c50151e182c605ac0855097a12e477e3a2874918b21a8c1be8a30a3bb40f42a351db85820fea8ecd1d915013dfe16a83831efd47666758a08a3af0ccc49c43058c4e0c143d445dd831217728eac35d0805474e84c8746972f047c5cb82b2a3a30d5c17e82310219473e0758040a39b424c0758546a397285c8e4c5511425471e06a8185021947162168a6ca08f234c7bc904720c1470e2b988f70bb222f427886f4a04f07c481351c1864e301a8dfca690aa2293a887ca89146a443c51051bd827e050417b51bb94a610b452b51b98aaa29ca8dbc0a70189410e70c90430ed946c68d88a48a36b29cc6c58a8ea367154c52451b18aa629625a0cd8b14e5026e2ff8b41013539160b78e448b9f0afc36e85ce8a5f2eac5d8852f10e546be1a881c9046900561a28c8112d600528d6c37906620f728d5ca17059e27a28d4c5ff09661aca8d3c1310f3d46960d687a2a3073a3c8c151a38b161ab43a24e8f8d5e3a3a77bcef714494686509919f8a9e285a5a9c76116a546762a989e4837b06f41238272a3370d740c58404a333032c644519794362dd451751958d8a1d4a8c9c1530b8946464738ee1127b0ed449e518f867a0c5a8c6c6ad22e62ae4557518b8eae2ae48bf5189808e089a8c3c093012a0f8a8c2c211142d460e4b38daaa30315445154285850a2942854d0a913950a162a88a6a84f7397c3a9827b050a087a8bfc6af22fb0e3c3a3517b83c61b4c7d15179896a17ea4a4c8db0f0e23445b4839112921d22672cb6917561ab46728fc8a2ef00f401d862698cb0e5463251758aa229a249eccab127945ce21586ad0bf545c63b09045831641128b7c45500891c663b0833d0a1e1c642848fe7201e0ff28b6d00f06311f4603387d0a20f284c6528a26981b441c4ef415585aa4204606815501522b0281cca07138640e44fc516b943a2b2c5034f1b8b22163c3c84d1386fa344a45bc1cd116e184a074c0e90081181e30386bb1e3545a606a82fca2cf28442a98a12a2cb278c19389faa2c7279419389fca2c30b5456a4df7826a37da8afc383059e0db23c1c1e30f0545764e2832d13ed456e1c18b16a2b31d543a891290d8e449a89bd137151d455e61f887e8a07140c39051558d0a276a183c3070ea5454e22a841ca2a3175c1fb85d8a0930d4c82451338f3a1fb415a4d3fa26634fa82ec32d20b9453e519838d13e145366b68e64a2972a3c50f9111146545264e581e513f9451e7938544a187430c510514586fa288a8a1c4010e6a0fea8a0ca410aa629426bccd79065a42ba89fca010b0e27f289ec32d13f944ee25a8746a27327940d989caa26f28241d98a32a26b28b45c48a02a26715442a98a3c95432a84898c32b065a271a897c4e309de1c82896cd890e6544ae27584ef0c7542d685a89d8a2533eec5035127945e0ecc5025113a226294a892ca8314f62a244ec8a351416448e3638c4ea24310b450c4d619ac22a4288fc203062d447663a8a2115062a244ec89f3141642ec0f286c715960c94621511b877a310c56551198d8e18a288bc9ed1382278447289dc9ac3288c5428a8b13b628dc6b08a0ca22b29d44e98a2f121a27b27bac6a31ee9444e544858714d9325e64b8b74a2232dd40718ca4a21f1b1c6524ceb83ca33aa886c7492132277c5ae8a0ea1cf426487389dea21703b40cb4dc99b923292884c8391caa1d42883cca513c144162d085daa20704c41f2510189d6112287fca1d00f227ba732ce65144543f650d83ad145d43ee1d98a0ea1b7436c3a850f9876633a287bc0d71fe543d67eb81a4802b01040218014a1e727d41988a369cab395451850f1867e0bd2134c269074943be19384f4a1db0abc48450eb86da43a60ab811e84b31bf412c86f48f470dcc3d1836ea1cf0e3450750e5943e275c5408a871466358450450e3987e205a870d007036d41ce83989d0a1bf0b5450444f589ea1cca86eca191596280a86dd0d90d8e281c6b48a1ca1b3286c6b48a04a1af07c40d250d5820a04241ae818ca1a71a8c65a50d183920bd2867ca03085a281a866c42d1461432e65a89e8a193283c1d989f6a18f0e0c1b950c58a9202ce0598030987b30f465250c38752282a63acce318e943061de89fca17f1b8415f906ca17b28442aa8a16a17728841de8a0aa17328641d68a2ca16f28841d68a34a16b06cc4f94ef594422a344ec8a0b146a0cb41d48ef4a1670d5417b50b1852a0a3c13950af93f642b62aa8a00a157280c19389eaa15315444e750a782d6065a852ca1f18d627c256ac32d15a9428e1088a22a143284c52c807913c9427e362863aa13b051c0a482faa1370d0417c416782d6059c05b8084a1330e0c1be89e09deb28845058a83151a3bd44ec509794322dd45165013853a404a84ac769177522c64588a8aa1270104022854aa1230cac399507994f22a3c54690791501423e7a8820ca11b2a3c83f8732a05f0b3c8175071943e2a3c83889d6a10f421c510441989721064222508b94361b1c50e508994422a44843c9d9000227ca842ca1f13e20b3c1b75083819e02da840c2cf06f20dba62fcc5f13bd41fe506832713e941f619e892896331d7458c401b8036005c018507b8a8e15140cb80f708be01124cbc38d132d2a6e1ab82f6952b2a54504832314652a5654a8a9a97e32fc440d872ca0f310b4543507794ae))) (q (ReplayFast.packedGroup 6 0x29aa98ec11f03260dca78dcdcf1e36398a989c6cb26254c6e0f28224a63326dc0cf8208a62f281c19389eea62b047c1b9531383d23e8a988c1fb20754bfe32f86611391260e1b58a8725fe29da1b5c98306d6275a96bd2d5150e29dc32c8a42a5ab4b5c96a8a44a61f29142148a78958729345618a68a5af194c96b530d94d6191c536530b917e072c0344a9f86562a7a0dbc7cb036d46261579188a0570c848158d8882830ff42018fe704e205041d2530994d6193451e5307a5ca2904982c65914e94c0e1bc8800a5df4bbc520865f14fd4c067e787328473012411c5283869601249414f1993123c644c252ff8cb6275297ec9d90d46275297dca7b1d5e276297cca7b17a22a0a97bca95152e27c27f1c6851fc54bd60e582369a570d746954b4b96961cca979c9ef0ca627aa756c79d1d5943a68748372a5e3377c38f52ef8c8e193452152eda59e27ca975d1d325d321b457d52e7838a183a972c6410c9a28fa96ec64725b94b8e06c82fca5c30d5c7de52df87fe09a61348402a5bb197c52052db9ffe18ca96cca7b13e624744ec52d78cbe28fa96ac65514f14b4e544865314f508ae16083fb045609ca968ca8913b230a451a50cba196285a967ca21210228d2966c42715b94b2e32c865b13914b260fc903aa58f22645c3418d831a04fc0a1853ca58b195c7c05115819a14fa67bd115143511163728cf683a32bbc6f181d100ce1112961c1fb069a4b064dd8d06a57f284450e866313894af650e8d85140d4aee1ad8920a37b46f40c652b9987e301a95bcab7003131ce6398750a56b28d41d98a0aa56713ac2778632a5632a2c53e865514914abe148828d0c69180644c860105c620da956c6310e3d4aae7a687529bbb28dc6ee89daa5534a8402f8aed0c69010e02180450c714a9e2318544a54b27ac1668a02a5470ecc62152a18c72269c319407f8dc601fa276c63509da18e294fc6c518954336866907491bf2a145458a37141a27d44ed838d055e079446f529d95062a4451a8a0b13e627649029269059a4a6e0f28c42a19b43345175299859a364a94bc1e524231b1c62147a78f4e484451f4d379a6e2442908d21114e94a563aa80e30e8d4a4e13781d6a523286450d8a23143a10b4510528fa24e44a41d9928ea497492c517528f885a28b2946c15307bd4a2e308826f0c1947c650690cf140937464f689f513e637444f55185a14208448f89184a51324bc4b789a915b94a1e1af8d38a50b03c41a792651bad4a0e15e81f704794a060f289c6a4ff285c5158a0119d6273a93eca21146a27646758a0aa4f71a245d352798e4a1c6c14882c6a4ef00c40758548a4eb0ecc16683231d7548c6166838d07660c8c7338b69176221cc9188748a3d347a450e50fb861636e487d52738a520baa938c54f148549be2a78a3ea4db153c4fd526b9602017c5bb521fa43e29fc4e98663148134761a68d1ca4d30c8c19489c0980f0c8c603526798e645625e4c0f11791499602f831a9887310c3a9440d881a1d228ddc36119d9417e0e6905e9a1b46ec52846bf8d7e3432931c063039e22fa7afc6491ebd49863948ed6a4bf29247608a0c8f171e2c3c88047035e089a92ec34d1a71496e33d8d76a4730b341919239242949664e5832f13fa45241668ed6a4af1a345d35255889a122290ac2cd07660c8c90a5253869e104a928c405051e0ffa867d0cf141546ee8dd8a58a49f1a0c6a8524d8dfa1a9427e524ba19a28b26cac2d51b2949263428fbca48f07347b6823f04760a34104524585ea073c824524386aa1cf2920ceb71a0548fe1ac8d38a47b1d8415f86b50dba1c7291dcd1900f148e675e8ed6a4371a2490d52378e46309e613871ca46b23cc41c523381c635a2918c52d05d548be1b18d1ca45b0b040e589b6a45706042ed4d598a223562914c3ab2101489e35381b515e9398e6e78e62a1ab012486a40f7803a03da7b4c39d1ed13fa628b8fe89337268c4cd4e4d9e3e393275ec03b1d79331604a8cc49a13268c68448df8646237a153c63f054d44ce04a9132a0a733b482945d18c820182000c2df0001173e2e885cea2f719148bd4feb86823faa4d7c2cf135d46be16091aea18f0b3c863504f868a413a496c2031259240e1e58902952b0b7c54a402f84e200ba4dbc35d136d4896049809507c9488e3648abca443028c3d1521fa43e194432489d4a43f290c32589c8a1e307348784f6d838e3db290ec1cd06b23db290dc3630e8148661338724a42f0d8c6764c3d946a2a445449205187a232a8e2ca7114d229ac8e28a72a37746ec5275215906e3b825c1cb831dc1484e1918e66a42319444e840f781ee3bf2907c211143548364f5807914f9482e2a78a4091bf237c43f415587520552904c54f14d9481e87f8a8aa40b2a243638a90a40729dc3638a7ca403131c3614f7f8d463dfa8ffc1cf1c71437686e8a7ca3fb0d6c06a818720a547ee2148a4887b30f643a251219446448450e51f98a9e29c28fbcc41061d47d60cf8042a3e7285c8f8c54f142143068608a12a3df099c1368400a3db0c944f8502d85aa0df47c883a920590a9e15386cb190947ae0e78612a3d329fc5188a0719d627527b3c1cd1ecd1dde1ee83df04ee05343bb51799c4e2802258c4b122f1479e4f585e313d946068c08a26a3cb072c71c51e3925e26a453b8a19145a) (q (ReplayFast.packedGroup 6 0x4ac62d1883890430bb4174813304be2082957c32d03ca316a956c3a716c149965f286d109b218a24c7c72905a20b4c3b9898f0f421b4c31251d58ade12a43a251bd86623b828d7c3751a060944122516f8a221a2c248514d858a1a2c68a4b4383ca1d4c62188f50e522d0a8a2c7a911c22d725fbc67b17ed006e1d98323059a08d200cc019003544fe220867d1aed43261b190939d4a1cf4344876899af14fc261853c904f1654413404580920d5c07780eb19ae0112804ca590b0e2a425f4cbe914420b545055003a46e400c804508381de03ac95b8040984f081495786e1184d412e2a1816d25413ea695992a102da152273dc3771ec9058e1ad8c5d1bae058c8de4033806635fa6d9ce7b1b653e9e02487030e0a124c30589b682730124306860f086a07040e5803100d203ac06480b702720412021caad08c207ec33684ed26223ea40218cfd1f4e442a68cc75f1a312db65b687328017002c0518fe90aba135626a8498a0833f144698f79204f130c2ce4ab98e8a2ae47184c9596f232524cbc6a3132d400e2898067058d3a865b48ea09ee3168c64b4f0791c22ce467f4d759aea2a42764d13f14153ad68a28a369ccb02a46cb4ddf8cde1e22612c9f91ee2282a586ce65229a43224d3ca47085229ea380c57d060d03d64ff83b31451005e00b81c71c79005e3378beb002e269c337931f0e0203d24d3c41724b5219651a857d144d18c68a68d84840b4abc43240f59d6a4c7a00bc66f0086218431880f52542005c4d3845d255e1ad438f871d0eb6377a07ac66f10c248fc9318b0d010e03d4163820516c630947778ddf200518c633780430c6a18e43708fff01ea2d8c61289110c61309609090828c6319bc7838ec8840b03d43188205208205bc5bb4701984a1c046a84f079c6e21840e382f300863c1c950801708ba1b8495792f09e0f03d4783854687a30d3c6fa8dd701e22acc27583d124c930061668c009f8f2a4490287509f1b1d143a484a902523f32725cb8907664ae447a4d2f9402168c4ff4c0186f2392c6004d019a0243243a94bd5a1a201a243ec87d0a8d2e3e5f785448f6b29643da8553151d2e0e3528f8c8f6b119c44c87b525622e0c54847b594b2153c5398a7d0f6a2f5451b8a850cde2d9a5c1ca5908ce47ec53e8a8b171e1a8c5428e312686276a3dacb8308ce296453e87fb11323dac4ed832f03661ed45958af697ab296444c85e30c862bdc0d98f6b13b52e0e1c68a909097212c62e43c9950a192c50681e5064a0b344de89810e8a0f644738c3f07922e0a5c9d2e700d12e0e5068a8503ca027a576c1fb160d1ce60d986570d462de22bac44f08a22afa247cbd514ca29c42ba8a56891b12144bf448b976221cc23482f105a61db41c58790846b0e345c1422b8cee1ce20ebc6772585065e6148c871a01040e5e58aad079a2bb202ec04906ba4d5c162904b136e01740bf810304de098413691e10455040e024804b058a0d7482589b703ea065c0bf806903ae08d48fa8457086a123424591d5080a05ac0a2810289171c449a6423586ba0324697419780ca019c28681d7087e2444956848c81670d7402493190479012e025835d0092042469580cb02fe065c11a80b30a9611548494235832e012c5c94197809601241ae810901b2172c0cb8d810d0a1a2c33c868d20f24d446864197809634ac0bf804906ba042406580b322de012c2a440b3837e409c00c404b809603bc07580b301e20d7402483d505760a6411a91af037e01a4020843101cf12748a940b386ba0354042c1851aad012e07780eb06ba0124025808508aa122c05984b7083902ce1ae80b31aae061481f40b386ba035407d9358810b01040df9027032e116424585011fce0bd2025c0ef01e203ac042835d0092012c07d81850166065c81f8431008206fc81340b381163f1c0108431041246bc034404ba08e039c342804b0d1a0214077868b06ba01246ab80d526b210c405981bf204e065c6869079091e4d462a891c4891f16c4285848b08ca1762073c0ef01ce4d442478459032d123e9a882bb136e06fc07584550a86424a073c08506ba012406c80d501f6335c05980e708aa123a66bc021037e3db45ef801908b2112a073c0b308623f9c03482c126a902161ae80490cf24d5c042819708b612442728bc6810b19e41ae804919ae039c0b5817f010a355c22b80d50922123c25e93599fce476c034535783f20aec11e5355a6a608f41fd831504114d4e0458087057608f402f83faa6a30d740248d570922123c0c284bd207f3f9c81f8068a69f1b8c9504d2f81ce05fc6974d079a0e07ec4dd534d8cd618329a5c4e509de177a9a4c1490a794d1e1aa8d7a9f8b036c1ad8fc502194d1628b8a66a04303ac810534386c6356a9a0ccff01c644327a9c38d055e3d4c1ee4f4b871a0ecc5ae8ee111da1fec61f878705d23d2c76b533f987e3b8299eca15196a279a99dc9f7196a27724d7ca1f135e27c299cca150b46285a54ed30d0aa22a720a7c151029e0c2a99bc555148547ee52c91fb14f94cd69878a54a667073c30753319aa22622997c11f0f453f762b98fdca65b27f4995c55313f54ca62a98a46a64f19b46a85325829a04946674f3b8d523cea991c2af03c2333c1f1489b91360c22990c923133a284c4fe8a9d164d47560bf91d4a63f199c319527fa4fe) (ReplayFast.packedGroup 6 0x1b7400c448b865e06cc32285e317562ec462a85ff12020bb425984250e56122a95bc1db03ca28341a780f106352f761a78dd713662f7495b4f0f9e1e1d129c9c5e30bce07b29c8c753189623cc2be8b6914c2346c52e44238ede108c56d4dc785aa371c6c24d658dc6359294cd29917114d260b780189913130c29f4b9381ae4d2256cc46325661512455c53b1d12110c49a8b931155214e044808b07a502b62f18425085600b461d8517179a1b1c465883722ee1d440cd88f310e215742b480ad09a6214a0cacd5b0a2e1954214820b0dce17bc3af8a35152224fc4dc897d15061b1c2f1939111ea226461d88370bf617fc97c81950d4e1a942278c890afe2e0c56c90e0991310a42f782e3191237429c8c7510ea616841d98df5219d322644c88630bfe14dc0d380b919112bde5218a47147e10b452042e39132218c41b8af705c614da9c7c5a318f54e367fd853d1d12034606880309d5b16a4756534d9e3a2e2c1b7836d02b2093c9a68abca19b0e348664fc79f8e2a0a930ca85146e28344ed8ceb144511ae3348467041625fc5398e2924c20d545d9846b10962802235ca6b0cc630ec233820b12fe079462386290e4e218c820848f149a4e3405c846b0a6d4e365d9835520a60fdc17b526194e638a43348a6b0cc6082c61d8c3f0dce28ac84a8a011f6e0ca49308c46a7171b4c1df87528bbb1d842ee538988361a7a6f7c5e91bdd452e2208fe2853f452c54641ff803207fc7eb86e5053d329e2d98ca6852f07fc14b8634a70f11849c2c5450b62412a554c447155200c2825c549209615127fdcfaf1ff505862d9854702c217629c1c9352703183c30681cf088601a29bfc0db0b2e14f27d4cfa90a894df633592a1a5664a829bdc66d1f7945ae8b58a8aa6cb4d9452e53798b4648ca9bbc5a31ad14dd62d18a4ca6e729f453485a314b94dc64d1892ea6df1b8c9b6c6e500314dae0b58106a6d3478402f53658ca6298266fc16f19bd4d7638884c5898a131c29d50e38ce60b1411b4bd5a01e4002388c3511af63f9c5ea417d82fa1b645398a8f0aaa1c42401cb5f14e512de36c80670d6e1c7c25b936482fb19cc36c8a8f26d2200c0be86b70a1e1c7a0beca8f26d24d8c5068761146e0cac54886730db2438c35086b514fa05f460188e71736424432c87119ce629220bed363141a1d8451b832b0ce62c8c23d81f521c61ae438886d90c663ffc0be81f526b9438e3b08b2303b61b643198a91146e283420d869f14462c3412082d506fa18c4871836c90071d844015365a6ca1a7a9aec94b0bb1200e9b18a0d146e0cac54882a1146e4d8c5068a231006076c9ae53698db219cc31a936326d20b1454782a1141a28dc19581db146e28345488a23100735fc4018630a6d34d8c50686730db22a3c38e87230d421ad435c851114fa2a44524865914464da44738b9b0aa64244399908d14b228dc1908d7aa6d31d1c7c88377146e4d9e162919aa6cb0264591536383f64d763398b22a5d729642be8a668ee31dc452a516f8dc21b7c00c4d6f9296153245ac1e519e5116e22d8d6e8dab2da432d8abd0efa2b6c45a86ad19ca1b543a284ad895a336280dca8d18e62a3a7ecca7b0cae27626b6ca4f0ca6294a09cc3411bad03ae5078fd9144a04e451880eb1ada2aac5588733129e28b4517863d138e40cc5138bc708ba2c1c2a8901b0a8a0a6c4a58a2a9adb35b451b4fd9946e04e451880eb18de283c6b6c139146226544ae891b146a217c5144139945204e451a4a9983b6310a09cc6e701d627e44ca895d146e283c58682d5027228949ae8a990c2e1b6431881db1f4228b431a86590ce61ccc4e388cf03c22ce479e884e827304e47168a2e827327e450782d5161a35b40758ad5138e04e451685e30c823cba09ccb0d141e28dc35a813917f63f644f041398cfa1afc07587331c5a04e4517864f138d35b65078d6d146d2a66075880510162da45d888db15321cca6b6c0eb13f235b479b88ce9d9f45bc6b44d6d9ada1cac07589f90e6618f473392eb144a4d8c5138fab145a19045178ecf162a218482553638a2e28a2975cbb116d228d454cc63d01d619643328a2d138e2a6497589e0a2df383c6dc50f5809245ba54cc63d21e903ae54b80eb01b227e48988cb903923fcc5158a990aaa289287ac65925c228b254cc9f9152e44c41908a9901d7289c2a880eb145530d628b8c66953330d4463cdd301b23de429f84c302921672075c321152e4d844fc9131146a28dc54c8a2910ca03ac2d085b30b6233fc00c88f30dca4b2423d8b6923be28b2075c5450a8e118423180eb01de231c0df81f521e92a661908a9726c2289c51489f922620c8454b8a2f161a28dc51a8a0f05aa145c9b188f511e620dc5b485e31eca28b41bb8a98a6c71d4c3aa8e550b4215142a39361144e154c512868b008b115402253619ef2234c2618010a6bf0b545688e5b0c3e079c6ea87a8a6bb28bc3268a3713f21ccc4678b3915a22c343aa85a1141e320c6dc4da5835a002401182e9026636929adc68525c12bce0248df501e230c40b28af2a6b300e401d809f12a94d5e3a882890ea94d56337867700f12e061ae8b80a69b1f943b7811b0f454c7e3428bd6a63313ec2bc83d8a5e31bb41f24e9994523a644e652c386860bda95cc6a31a514ade3c48163136603c4117848d0a95)))) (q (q (ReplayFast.packedGroup 6 0x33641ec8e55146d065e49a8197268e065c49a86b526fe1da439b86058c0a25ca295c6fb139d065e35a86a1247e065c303873c832f0c841aa8343161a3584832909b222a14ac2be8a61139a192c0cb452ba29214aa0cbca61139a285451486c7032d445682b8a50a1371d1418388e711da395461f878723d21b1c50d8a05112e274a0a4c40502920ffa832ca8324fa31048874ff5874e0ffa696cda11b8a1da24b5c96b190200c2152cf1d054a34b2455c4cd0c5114ae5098a5314b243044fe8a5105aa48421acc8ab13e908be0c585d880ff01fc00c41fd8e4e1d1429585fa8287131c1ff83fd028609ac0344149851e3fd207bc0f1069e25fc07b816320c900760a4801d14a607f45218ee724110526545801d14c2294c544857d14620524750801d14a62984544857d146208bc5038a7f151626c44ba89370b4216ac2d6854701be287488883590da61e821accb7522224d7c470422f94622a2474d801d14a62984545857d0293325c50e401d9516052400e822f1462281c1d989ef06460b344d88975126e399c5b492a0829300741b08a8b0e7a052434190fe803b036429f81fd20d200741ac4aa99f8a01a21acc0d906b632e46e98359039200c421b8b9300d1007600e801f222a46647bc81cd09862aa2834c97f1f773eec029422fa0d208bc46989ee845f41a46d482330ed22a2c8348da904660d3c39e82ff045e28743418242a0d307f47508c88a053036484d4c8981e221f2119d0291be905260fe8ea114fe0d845458a8918ae1a4c644806301ae061429e810d1f5e05241198a6114da47448a189ef074e3b0c8904c8983fa3a84349836120d2036481f8c891ef141a61178a8914c23b9c53689ef15163a8453f93b1224137f62bc938e845f281c6d481fd1d421a4c1b080f1109608bc18d41fd83fa29825edc2cd0bc60c943228dfc83fb07f46cc81fd06c22f6c6768a7697b707f4544875f14da15e48348ea114fe2f6c5038a8b059a0f5c4d88975126e178c99f89d5064a19140d98bd907260e549e18bab16d22ec4439852f1b6236949d153c38c8a07943ed8805114223cc10f8f3d22f64994899533f83fa0d8468b4f2183ca0c943228f20a0d307f41b08a8b13de2f6c5038ea114fe33b473c8a77151229b42f185a32242365428b904714a52f6e0fe83611d4241a44f78da924ae03c44d98dd71dfa0fa45ed50699d823a847f282df03fa148483441fda4ae07f2645c329191505d62f181e506521d2447388ed113230ec3c38757188e2f3c1ef83dd09b605dc0ba526ba67e21fa8efc329059a477a70ace1505e112362b58569024e102c56b41fd95162a2450e807913de0d6c518837d1d421e249ca85b7278603c44d98319175a3bf40fe8cf524d6152c24691e0a787287451883ad13aa29fc4d88975140e47a416a832903ca310c4028c3f0da21b4c40a882f06de4c941ef51df83663552645c38d059a322a750d1692786014c749897f1d423eee1ad8f79208217546344ea1a7861e243348a89151633f45038a53278a3eec750857d14c13a8674989d514620ca45448a77143a3a848ef53c59486294c9e18e7924114f0e9a1920697b32f641744d559dc20e346aa52b388c2412a950ca891c672d74719801a9317262c5ae4ffd8cea11745e38a998c721b1454c4cfd869e37d45598ffd12d633f27fecab308c637d40b7928489db4aa427692b31ff9408e80683cd0c724a847fec3151ff933f6811854319f94f060b792a8a2d319d48b4528f81b238fa866d28f219a4a529dfc7370e7a0d7c3b44ea39d46180a9dec9e1076627d28b4d169178d2a9659c8d0086b30d6455253bb88c218ca115c36304554ee62a78af6a5471b1c9514b438c2e27844e089f51cee0ecc5a153b7876623844768b390f0e2e245c5875307c63c4c2d686cf199d2ae6331842915714ed61668f4b865e3d2a39cc32f15920e3439c88e695731a8c55c53b386be356a9d8c3bd1d85492e9258a34a21f443c54153af853a00629d6c6ab071e3a72590c5e316414eae1de8dc687530ea46e35375a6ea292a9d4ca5f0a2e29429d3ca5d0a2e293a9d2c9cd0a2e272a860d0c114b1359e40488a516e620145d585e303ca359c0d9905108da3aba9d1cdd50f294e864f3851713c94e7e4e282cf13814e7651483ad142902de05b803081e7288c16789f4808303cc0205345a68a29628b4c67508ba2b14277904a9fe326444ac807c9e57062c3b084048d7f19f435f426984d208444e24269938236246c3832104d21d847954269938209a4795c9db0c2b01e44e242698316413430a80190a123cac2b989c113b209a41ff83a713b6271463588e116721d542d08ef884d327640c5904d0c2a00642848f2b0ae60ddc0178269074e0f9c4ed929f20d909a60a4818b04d11856795818b079a0ffc30a84029e57062c8268f2b003203b40c58af11fe1413615f904c9e030d5c8b444cb89963c02766c0d51d993d863318f609cb339642b4539b8c1a10e403440cf819e00c29ccc35b12810b261ff8405051e0b227b0cf61190e32929cbc36d0d8a090434f52c183f619cc960502586964092455c73711561ad449a86bd01ae14f47d78c570ed122ae548860f034e1d344ed8a2318ae28dc19785770ae614f406b80cd11550f2627d83c8a72b1cf439d86870ed147d6010801d23ea18b430746dd8db6) (q (ReplayFast.packedGroup 6 0x2842908ca0f1436178c48b899112b245ac4e29123143a1d6c5108053242a277a890ca1b240e27dc1a78a21224236a4209927b0eb603da904c75b0e81481e1b08a2122421d7439d417982f23f1e33d8f7a82f305e450983610a9e33b45084179943a0d8450d83d7122e26447e38ced1446271495f8a1112fe1b1c27d8fbb1442277c50a85a30af24c643a88bc518e61aa435588f502e604bc56d8c3f18ba1f144fb8c7502f20c940a74fc794360d842738d391f8d47a61b18c1523a31d3494851858d06183a8b5ca1b1ed628843a69120a2131a14923509f865e0b341d9929a8a5f06b42978468a117062c1a38402a06b137413e879ca057195435381b11cad3ffe4d98df503ee252a7e3d12114413d9e7b38fb3142d3d9e2d18a229e0322fc1ce8f009ea716cc0778b9e9e4b1b4c7924add99ca174456e43898d4e0e240da8b2b159d3ca63678f25876a1d4a771c33116d72aac5b58ac89c9b31643a24dc1a57228726a8c5a10a86427c3a84d278cda040c7ca4cdf86962bca643c2d3017e0bb2297c7270e5614ba3b8ce710bfa17ec0d684228de332d42a6cf2922bd01fe03f8a8e85e74d746a8407f8c7a287c543807f25ae2a4c1b5845d178e2bb458386c51412076c56588f5187e349c72d416988ba4e1203fc63d0de22a1c4eb864b1502198c5228c8720e2287c546877102d201fc5044169951a18f41798169053d0bce3628eee82d30ef418386a10c1e18340e7843f209101fe22e8639178e0a6c610807f0d3603e466f860f0c1a153418c82f3086a05a405b46f1990e295450f893b12f22a1c4da86f115021b1c3248a45151a298c3b88517053e2ab44f88dc1059e0e0c47388eb162e31cc6258837141216ac1d385e90bd60d1477183190ede037c7854aad86a24922378cc870c7a287c37886390c662ab40ed86c514122b2c16a83bd11e6310c5b483211f7a3706546877121491bc6643863d143e2a1c222869d151a1dc46e08a090de23ef485288e1167235a42d08ba31ffd1bc631e8dc114122a343b88a6312f226d419092e106ba27c48528a33053e4ec437893b69b830d2c6834c87950e370452292d7143e18f43248a810cc6275c34e8a63151a111472685490a8e11847ff85b302d205bc53780b7190e00c450493b113e13936726900b25b5393604492b31d0d1a760e081f50c1e1a740d24dc18c7a3eac5498dbd962a2b148088bc681bb037405b44e18a2a13842d885449acf11342d08544990f19243318a810086275a600c32926451236014848c81ef33f407b4b57864649aa581c65d1acd2ad61918c0093171cbc01f463185fe18c2492d02b152d048631f922681a718fc989403181a600c206ec121006103260648030819b033401840cb819600c200fc01f01b9237e4e6857d13951fe64328a288f372ac4399864f13a904fe0a089350d6a1a845448a8d1506191c3cd8a35027e295c3fc87330aa2154c46b88cf14e2291c45e8b3911be481496848df830e012461888c39522481484d87528ff30cd4195833113b2282c4f980d51ecd04fe3cd8141126a1aec35a86a112e611045238a8d15122a0c32392050eca04fc538852b190e306209fc5970a7a04fc792479b926a1e6c3fc88498b2e035c29e47f98f36050449a8a71151a38ec4b9479b82822a3483b8a570d6a05045468a891506191c49a8189152248143cd87530aa623d45238b9b0ff22124399479b8f362a42424ca0b065a0c9c4ec935b13e51fe661b8feb009242223cdc3a71bb242ea380c0d70b2e2122303c049156918165338a0d14b228dc2be82cd0646262a295cdf31f8d05063a6814089a3279c03c8a1486b31d44884908a8283050476086b512fe050449a8359030e31721accda90ed2061462e41978282065c49a81230d6a1a84760835914b2299c548857d149227d46da8a910e8a23b43c388e9117a2a2c54289db0c9626f44c085b70a4228dc303838d11860cbc1578f5309a21b2c81a83e486b324d4302835882831fe48dd81408793273494b8a5e828305043fc8197126a1aec35a86a107922d5c2958701150a27d453389db141a29642be82cd064a1d143cd8ae28e0314ac5ab870100f2237c50d470193ce39dc38089e491bf14ac46f86c70039237e3af83070ae6237a1e4c141032e1ad41e4852b952227cc5418a0b13b248148f443c98d6a487c0a087f907ae065c350821107924ce43aa88f511e623dc61f8b69117a14ac4f48a6b1402273c1668dbc8a5734a45308a5f1b8228ea1e4c3c91521050635a8925243e25fc29583a70ff2065c49a86bb0d4200740c283611c9a05041ff82a106ee051458190a3241e3a748444e4d8ebe4612492d1bb0ff114ae8e887f9032e24d409186bb0d6a1a8490f8b572146447449288e911c222f459c90db1a5e057c3a7852b077a45ac755891712b2393450b4b578ebe165c46fc1891e490f2654589f513b629246ba83c914e51fe60cb86b50d421fe490f8b0d253a237c5ab8e55145e27844e389f923d30b34192929a96af007446f8b5713ba270c50286c711852d5e9348b57168627b25abc987071a037c5ab9294a1374ad45484aa5a77a27723fcc6a10d6a065c49a87f9154a481a3fcc4411ca21fe43b44aa59ac241948738b0d21421d1c84d905711c21b1c55251d18d023eaa8ccc5730a81450e2cb938c8df7071c0d246078c96) (ReplayFast.packedGroup 6 0x239c5cd89eb13de270432b8dd1242a27c4837912d0422489e0788e6f162a25fa90ac8ed0f0e2da44f789c1242a31d44ee8897077a08444f0875f0e760c84733521599fa3742908c07913c115362a68c6aa3e72eac5b485fb0e8a107c58951d186ae4a3a6a3c3b71a8d2f7e1c8858d16d9011622a845900920114084810b019606040df8bdf0031267e2d9899ea343189c1438622a33f0edc9464dd38682374a7c2cf850e91448616681b317b64f0a877c0cd0211120622a8433090130de0249283186e05fc6fa8d810031427e0b2801886070c0c43950838ec20b14762c5111d8935362c18d4ca01f11dc7d748339f5e1eda24dc3910ea6312c47d813110650c5618a863a88bf4b9498244378e22240c1a28b55190203e4074801908be10dc24d49458ec245bc4a2900ea03f1d842d885b3201f45bc00c82bf0e393e3e23084632105140e8b7871e87cf3f9c1f385029eab0f2c1e680189dfb403c09c4e3f81b236a47e2875b1c7d39363b08fe707fe0ff40c48e41858601a26f6c4611a8b130c2234be597ca1b447aa49bb93760c5a645c9df02f2287c4fb8c7521dd32261938c5f859a3cf2596c6d1165930061668327072a35145b64ad9876646f246ec5ad076e1d52441c18b0ec22e021e9c38d1ec905e61e989f719fa05e21e9c883142605e446e86751422467c5108c5f05fe2c3451185b715b228740bc88dd0cee271450782af0652220c5098675142219a450c84290c7a0f4c4c88959212e3e0462c88e711d2238447687291bda30fc45e8b390f0e3cf47c78ed71e26300262fc8dd1b32220c50981790cea28443af919e91bb3bf45108ad9143a237450c8c57141e1ce44e283631ab605e246ec883142605e446e8b671b8a47ca46ec3d3141e245c4c889590e9a23744e24ad987a605e448b899112b2288456c8a0f1912005c4ef8a2318be1d349da89c4991305e46448ddf13bd322656c817918be28645078a2107a6322c8904c5f82f219bc5e189f6960319bc5914ad999a605e2441c17919fa05e49a189c51106277c1e989f718ea0c9456c8dc5141e288464590e714322f640d38e4095b328440bc9343138a220c4ef89f7064a31d41e989171322256456c8d9906c23b9c511875d1282285c50e92bf1442286462f8c5909f60f647268bd90d9a1b3c47388e107260e5444c8c3f167238c479e92cc95b3283c4fb81792686271444189df14420f4c48b899112b223769da8a22910705e4270d343091b4aec83443d391ba3224509901f091a05e42b9853b07a6105c2a285490b6216cc8058eff11050f4e5f586690cea14ec6fc853d0686148401884471126080425e8317160205841e9829520161a7a246c1791912284c46e901f03ae27142908a0f1ec628742b989df14421ce450c853b0cd23a24819844315b24e14270848d02c24aa4496831ea03f23746448a130ae6245c4c8895913ee407c3af8a211446283c84f89df188a006a890d3431389427e6448a1320bf15cc7bc501f82f232245098da10e6e19dc83481791912284c46e87370cee271439d8321161e286431e8f63143a15cc4ef8c7518be14f429d80b9083e0bb43fe8ae51c621a8c5104f678cee4efa46ec8dd14413226510857d142912360bc80e901f2080480f423395c61ca46234179891a3224340823316ce05e450b423384661b9c8e889c5141e32242468ec113ee1a0450d8a23213e3bf63c489de846712346448681046628545098a1d1ece28842be8ec118c6288c67dc789268132261198a15142632242be8a209913284411991a1046628545099121191233ec1bb8f65144133ee67d91210686123460d905f038e03c477e4c899446238459c8cfb1912287450d86c70ea645ae1d38138a243322450e8cfb2242283c4ef8a2121ce2d74476878722d627144bf82af065e489a644c48d0cf6322457f8a1699f733ec50b8c899912284267dd121141e45ac4e2848d2492287415789f70652286c0f28a110ca216dc1198a151426245c4c8895914462c3451086c725464edc9d68cfb05b20b5c6558f3b0f22113c3b651e9834e2fda890ca1124223226119854f142508ce90a848d028208cc3408bd6846749ac8f49121191208ca935cda92241492633d8afea44f0f940b98c5ca3d347a489087691b5147a6246867b178644868f49121091a26fc8345121943647a44e289f7224228744ef8a23213e283c90ac48d02f248467738a16a13f1b1c84f5121891a4484220925aa24347a4890906913bd4486510848d0cf6286c8f489c513ee07947bd8a2313ee245c4c88959141e2c345ab448da522286c50a912116321234891c75b1b51123624689c517bb0d34849448d9442285c51185a3141e2864322918b17ba082c5108a170af2283c50c899112b2277c62f90e7221a32641978bd911ce2384356872b05a60b443fd8d9d106a1234178512194324a4450d927b138a19144fb8a1522424a4450d8a231432079489185a10b4615142a38a17089a037c3ad8bcf0e762284453832117b6202c4ef830f1cf22c32891ca1b13ee079489092911446286489180df0a9211345e788a1114a2f6c47b89df19a233fa891d2912246481e3ae8d98a247286c4fb81e51446283c5868cff065247da890ca231426285428b8a1b1432178c9038a0f2242484450b85a323d24a644e289df22461e242a78a1d0d0e))) (q (q (ReplayFast.packedGroup 6 0x2ef415389f5268a04445458a850eb600cc4ed924914fa47ec0d985e31d5e22546d48b7714190a9e0888a8b041f1d6c0294197a1ee3fea088c6e702aa00ce2db89db137a250c4c0846700662a143028a7d032e1d7c3ad8a91146e2a2c15786a30c8a178c0bc837d1f22344c15388e711d223843648899117a204c5c387570bf61bfc0d584ab09fa215c42c87e30f3a2b6c12283ab02220dc20cbc19713ea1cdc3438bbb006639e46b041978e6e1a1c302820f0e6e1a1c2908a0d1516181453e8033150a276c5488f7f032d1816340873700661d7c3ad8ec11ac100ce3028033161d18163028f630cea2d9c1074605a57627d2019c9db1ec62a2c3af8a37055e19d45488941064218144fa8beb141a21b4350803302f121b633a860f038e11746d946059d8219d4548875f146e0e344a0832113b63d8c54582af141a0b340bc8b0d006621b45dc419795220b7c45881970d0239445eb860f0ebe069c3024cb78ebe0842642d24918c61a0451b8c850f1227d2642ca7306460e3492d8bf70882069c8048bd896ef0b343d44b439ca246ec3b44b218cc60aac3558c16963f0d6c7e2928e95cf48145414adf945e25c44d68933140a449c8ef4acf8cd218324cbc4250bfd258e078899f1bea068c2d880189263052417a48e585f2073c49882f68f6b1bd437f825504fa34ca349c0c500124882304c6cd0b5632fa2eac43b0c2511463538ace889f2c54077937d0a890e8e2aa89e886f747dc65842cb93da27044f7864b16850a5e216873913a5083e5488a3714fa2a2c39c89da82ab0404029835b0f1205547bc88d301b217542e4859520a6451a0aac1010f1218f4029835b1dce00740aa85ef0e9a4e648fe897f02f2083c5868d6120ca050458f8297038e073c30491cf00d2127420e844d05961b143638e530d3e274c502837d048243b2165d0651a0223d447988fb18762da43c3928d0c524524165837d25023092165cc4b1eca237c3fc889713fd0a5e00e8ee7020205543a6939923fa25fc0bc820f161a35848328141052e0d6c17a429786ee0e8c0e78e3904c6106434f86c51896237c3fc911511ca4a62107c35b01e22ddc4d9885326d106565488a7d150a47ec53385e302c315f47c0415582021e2431e835b003a05e40aa86931a1a07448f882d502c22a4453e8a49150a299c3518b2082c305e40aa810100a60d6c3c4869303a247c416a8d0d0c7a3b9c00e924b15ee0eb40ca837d02c24e443638a7512e224cc4d68a5f251a445421486a30bce179447092671d462ce4409934c83a32f247ff419594f606545324161875a0df49c886c714ea44546c6415582f204043c48ee7003a19dc67e8155152228dc53e8a0d1eea276a0aac1010f1219dc4bf8cfd00a605e431e835b1dce00740aa8a2d144a271c4fc8a35144e1a8c214820f1132218c61f81d10bf636e43938160841f28d447387f90e89074651384291132218c61f8e570bf6083c3938e5b02c3037c08487f91865055667e8b0d0cee25fc0bc863d003a16dc0aa8161140627ec4e18c25131a255450589fd055e4a5c3518429190a239c47088ed0d9a1b3c44c88130f0e17ec1f08729264a0dba0b0c32913a227244858985129a27644e592fd252e40b42148c9f1a3e239c0ac86cd0d9e226455e88851fbe17ea0aaccfd0cee05e400e815520e629ec5018d7f02c220ba0aac155055e27644e1929711ce058661f816082ab2c342db815506fa30941bd897d1372058461f882f11ea0f8c5c58f1d02a6333a0b0cdb901be2c7a0aac3dd105e20b44158c3f16d2205459c929712fa26e450582d51b72340c79e8acb17163992080c10102c23b9c0e886771ba200740bc8297152229ec51a893f1372291c541910f187a23d4479844d08a2113c61f8c3b102a2acc5e6815523e10a5e08081611dce074433b8dd10c7a439c14b91f1133e37d42d89284852f05e4167801d05fe2c3414b924b0646071473386a316d226a44b7892f14ea38cc9019391149d0a5e1678a3714fa2924542929706461a8c2f188e71e8622643da80b915be17ea0e8c16102021a4c67e801d02f22c3484481d1146e29f44fa899713b5074603c8eec82c304045b3873d174e2f0c0b041c5859a0ecc75d8ac682c30c8400e817918ea2c3484490e702c2474c351920c82c3239c4768b690ff61e1c4b18e671bb904063a6929d0e6e2f0c9519385270e118c5738161020217247d7854701de07148e741018e7a4e1c9c284630a7a040406b80cd0b663fec0e2c019038a0a5a0b0d29d0e9a2f0c9519387270a118c573873716ce074457781c5033e0b2c65b92b302c24aa40ff41018a8e04042ec52b38b32151c5d190a703fd4a8e39e832116ce487c951529d8e9a25fc00e92b30ebe1cd458f80f125392d0e4f089ed13ba49a45a1529d8cd2426288bd09b253942660bc8d61211201e484c9116a56736a46cc86690c7a1d3439d8321254705e46b0807913da2d0c4ee52a18b061e52911c6cb24454a6e0348faf0bae12f429d529993fe15f44fe50a7853a429a94bc6a31f214a3652f8a5124fa28ba573cae70a2949f62be8b74a42b07941d44eed93d627bc351921523a63bb44f7921513d61a8c8e98dd11382195c4c48951121e27c4108927d13ce217c700906ea4fb270432b897f24fa39bc837527d93122544487885f13cd49ae2a989e2a42b) (ReplayFast.packedGroup 6 0x2cbc5304ccd80ee047a60acb6907061d242b98cb50d422ad45d882cf182a29a412186830c1e069c62282ee982b30541218683277d30565b48383165e297255ac78b16d22ad43fc8c6a956b2da4773848f18d520ee39e853d064220ea3c5cb6916ba2b1c3508815075a457c120878b156a305483383d7199a17bc5d882cf05be3a6467c8cf6999b49ec3c54c1587ae19bc36c8b230fba4e2403384b7051a49ec1634ab58f161b9c5b48b5d102a0eb4833812b158e12d41678ee512ee2ec455a8b1b1bd12ad63c58321065e2ad466689d0956b1e2c1908c148f172da45ae8815075a419c0958ac7096a457c1678ee512ee2ec41c1878b0052028c3cc87950f221fac3d787bb018a49f4296811f00ee0684439478b85d60bbc197802b032600743cc8ac90f1525de5d88b6907060b3c667899d12ee26d46b08995158e2d7455a86a10ae626c456489a90a7a02e417582ef065e069c8c28984956b35844ca8ccf133a25dc4da809317622da41c182cf16ba15cc6c689850d1214f405c82eb156a0c844c6920917b93636486832f135247a457d4d6192ee26d49038977136a2da46b0898d136225dc4da8bb116d232d435086a31352363457d81a70c1e1a0c03c89bc9b1b0c943a689849b1710b469c89a89ac30e0c29089a5165e2682689c7e70f4533e62f1856510e525de4d08edf0ae615e44d28977066226541998327130a258c4c64977999e26745d88976999f2da46358cc98afa268205dc5f5017532168cc8b5c9863160c5b64b6b857e1d840c58f2b080600bc809497380ce018c2cf4891936622446eb48038066276c1998a8e8f1b283419689da81370e043d14011951e29cc6c58011208e2a2c008809b0f1a234454886a316d227d465a8a228f1b2a3c3298a73155615542a88a4914b2411c4fa908d066637d40788ab313b611640248c310346427a04dc011151e2a2c53e89730d42200c8da878d263e2a144ed809b17362ac4199904713e9026e6ba84411522239c469809a92e72a3c5398d8b14fa2dac5488a8f151629cc5338d2911ce2e6c2aa8a490a7625cc2ce8c85151e1e345428ab111a627d4306833322a93216032893496632cc437f4b6b951e29cc6c58a8f199229ca008ca8b190a29245488a8f14e6154452c8ccf14fa33e421e8b6b1ef215cc55d832100212dae5b58a3699f328dc4698b6b93ea43cc5b54ccf946e11048198e8b11a62a142b989f521e6191c1c68b6c990b46e45474bdb88a6134c26c85689773179c16dc2db0f51200e4018a8e8f171f3c0dc4451836619841998bb908a2095c754878a97731e643ca88230f1e46241cc46a79aea1d24548457fa23e442c18c44cd819a14fa04dc09b144506c6136814500d1003e00781b118a5132e783909683634aec2db800f1686119c019924b1a1a06c46428bb90ea223d447988f718762da443888bd099624fc4be89b913b229ec5328a831fb24be41578c29094a1bf435286a7099a13f442b88590f3a2b6c2bf81130ab9132e6558f3b17b626a452e8a7513a224bc83993a70afa192c9d686fd099615a25dccd0d15ce1b1c9d4905713a6297c49989ad12e229d43518bb917b53216686803324962984544857d1823325c0bc41b183620072252d17b0da60ed467c41b18b422d0c6868033001e492c2db84671822321482b89d314be24cc4d6897114ea195c2d685ab0d462f6c47388e911c2218c45e883518523364367879d157a215c27e842b094a3fa49d481b0990b2d0c6868033001e1b1c2168a5d0afa492c61ed11102f130465a1800f150605e453d8c3d089a1512007ce79001d2f6e21686a320ae1d12007cb430066490c31e86751a1a47142478b77001e00741eb82df17b626a452e8a7513a225bc49793a70d8e31cc3a8837711ea23cc47b90b310c630ec5b48871117a02e40ef8f3b0ad615a475585371f1a102c6d34bdb885a1a8c9d489d314be24cc4d68971177b1d145dccf0f11c220d42b586a30e8a238459c88e710c61d443aa93570d9a055c55e88510362129c212849883634b1429b80a31ce1003e49f89d914f62a245328a8315ce14ac28b85e311ea23cc47b889910c630ec41b80ad10e222f497d92f903be14dc2b585691c6a06c420784d3014a003a5bbd1c526e62ddc2d18df3085a297a5bbca610b4629b25a1d1bb054d22c60718f868c0b142c21f8492854f26fc15386811ca21da4608845d1ea64d3a153c01d1d82426206ece8701b900ce30282a7116200cc5a148b18c0a22c44fa89bf054d22c65488605054e119c92f82cd190921f62208d768c4f189c95c486d83660cbc1c68b5d19322f6447386af05a60b443fd8e151b39181601990a3054e4aec30282a700660d6c9ca460593b600cc53982a70c0a29f2313d2c711cd18166318a8b15221a8c54285e30c8a119c4a18981256e411c3028a59268a40244a98af90f524b1447386271f46109444c84db170e114c0d588430ede0b740bc46058d4623846948a66895708440bc446d81b223921d5cab318ba37d40b2837189d64a12153c03312fe0a9c52c8fbb214503fe29d853d01fe21f2153ca49006636d2088c28d07f5026e63589f4806700cc153906913ea0a9c0888a8b1ec62a1457f867b14fa178c4ed81b3006629243288a910eb636646d48a37141a0e345ed809b0fb62284790846d18150a9e0888a8b0eb6)) (q (ReplayFast.packedGroup 6 0x2da40028cb507061d2425a80a704ba00ac4bb8815059e1dec55a87c110e61ac41e083ad12ba1de4057800926391ac65b483830e92029c40a915f20ce064c358437396d21a9c0028cb507061d2425a80a704ba00ac1408977102a0b3c51983ad22be419c0c9812b0f3222b41b988730d631594057437384ba1ac2002c281000a029c0158977102a2da41c18cb50e92097425a83731022457c0c98e1f16d232d41c18749096a029c12e802b12ee1e543538979059e2ad460a80af10e52046053802b16d232d41c18749096a09744bb800506e61dec40887b10d4e0f5c5d882cf077a00fc55a833b05d621cc29691b686e71a9c1408a87102a2ec41c182cf05be048c2c6812b1dd229bc1b783210ec2062c1d392de800b0f5c40a8bb116d20e0c16787491b6a00142c6812b1dd20dbc19083a71bae1a4a002cb69196a0e0c3a484b5014e09740158977102a0b3c3bd87990f821fac5c0824304162ad443980050ef202bc004819306da0dcc1e0811e815f029c5b48cb504ba0e0c3a484b512ee00ac3cc87eb0ef61f0440a82cf0f4602bc08f807702ae37ca002c00500e2001c4b68b2f265d2e06053802b16d232d41c18749096a09744bb877b0f821e446da8815059e0b7c2db876103162ed455a8ccd10e609a45c083a722be419c0c980af0aca21e408f80711c3136d6140897500021de45304d5f9dd233361678977014e00ac5b483830e9232d425a8ab510e609743cc87eb0b6e20545d882eb0a5a21e43bc8565000e1e8a5dac0a716d232d412e83830e9212d4015828112ee2ec48eb83331dd237a23bcc0a716d232d412e83830e9212d40158977182a4a82129c18b1e5614246ae87231abe00bc5da40a797620b3c1c182ef00520a044bb8b69196a1d2425a8135014e17bc6f48bb1059e0e0c1778b690e9214cc129469385be0ccc13483271999094e5d882cf07060bbc40a8b69196a094c1b980a3021e3b940ab83a7014e1d2409a86a1199e02e466d82df0d260ccc5f0832704d203143d587bb023e2cbc3bc8ccd9402220c4fc47798ef2289c247880f858a1d8484547798cfe183c30681c1087603a405b469397620b3c1c182ef102a2da465a825306e6028c7728749026a336c3538a8f077a0eb406287ad101e00fc19d40a797620b3c1c182ef16d21d2409a80290d2614b405380c516d20e0c3a48cb5096a25dc40a82cf0f561ec43dd877b08de094c7728a7d06e60f042b2811e8d270b3c4398b69196a2ec41c182ef0e9204d425a8ccf0052336c14086a712ee205416f869314f225bc53e8de9066642ac1298ee504d24d8c1b98a75014617ac2f487750ef21f043d887eb1b6a3d94062469396d20e0c3a48135196a12d40148977102a0b3c23784690ef61e643e087b10fd61a4c3d1857d1999333e14083831762336c3538a87064e281c5f08a31059e0bbc5b487490ae602e429e897b22250a064bb881517622da41c182cf196a1d2446484b5199e148c70a858305020bbc014877b0f321ec43f586928503385440a8b6907061b9c4648749196a12d44bb858300561e643f582810aca1f3c667857317620b3c43980bb041600044018dba9c2b333c2918b6907061d2465a84b5119225dc5d882df1c5638540158e3304160ccc1088ee90b6e21e2719ce1516d232d435183830e92232440a8e349c571a9c5314ccf96d225dc3538e3312761b9c52a8f1b0fc61eec6328a8f199e0e0c3a48cb5102a2ec416780011c560bbc29680bf199a21cc6da836e9c67333c5b486e7196a1a8c46483830e92205470a8e3314b2000471ace2b0256431c14081931eae1f9a715c02b16d232d435183830e9212d44648977102a0b3c3bd8799156a1f043e787eb10e606e414080af1c5538ce70a802b16d232d435183830e9212d44648977102a2ec41678c651e361e643dd87e30f9e0a0466682eb066606e40048e2b832643aa666cb6918ca0e0c3a48cb5102a0b3c29680bf10e6047c0ab8ccc9c2b2da41c18749196a12d44648977102a2ec416782ef005204d43bd87990f821ec43f586930a5a02fc4398ccd14ce36d61df83c103424c52666d15f20ce33340d04ccf96d20e0c3738749196a12d44648977102a2ec41678f650b06296449189650ef61e643ca87b10fd600046678c1596d20e0c3a48583196a12d44bb8815059e30546da4df39d4e457a6eeca611eca294a140c383059e0dbc86382811d4d36d655a88729b67293c6c6c57d14b92afe4bc893b157d358633f8f6e99f3155451d4c158aca37540c990c6956b097480380ba8d4f2ad43c58b69070629f40198cb50d4e1a8c7b58a8a956b2ec45b48ab50e7a0c849748cb4956b1e2c34180328f172ad43c5875f182a1cec1af80788f1730543c58bb116d228c465a86a30d4228b467c83211a7201e267cc2df15f6069c30786832421305655a878b182a33e49248a2c99f32ad43c58c150eb62ec47b589c712720c947274c15956a1d6c6cc4ab58f162ec41c18c15156a28ac3ae8cf914d2363466d8e2b1ac136360d98d6189ce273a67ccc150f162ad47e38a2a956b305455a91e9182a2ad433d838317620c0466d4ab596d20e0c5978a5d16d232d41c18749096a353c5978c15156a1e2c4bb846f124e28a43cc877b0fd61ec467c81b309ce273267cc523102a2ec41c182cf199f1a4c1774c1596d20e0c60a90d314da) (ReplayFast.packedGroup 6 0xb7c197838d244a20bc5f186632512191478c4663871a0cbc912882d16d220bc5f1806b00da013c037804d00a2075446a8bf7034e3984328899916ba15cc7d98e8b091d18be7a9916f1ddd085e2f689a504063fac4cc42038aa618ba0eac20b0406075410b9243136a198c24f46a7812a025c36286d90dfa26c2331c9b502d226644bf8553133a182e1a9818b18d1127e2f689a4842f080c4ca860b136a0cd410b89a9093e26c435a8e37034e1c643328e2d1331127e04a80970cc21b2c4a781a711ae183c45e8d0a842f182c4da89951372025404b8f930cb6235c45e849f042e26c224fc095132a182c4da83350122196c101849f1f25182e30581d504164aec31bc99912fe200a305c20304163d8c4d883010c16195c33189a9054e2662305cf63136226544dc86c103b348941be899083ab07544c4820b101e26f20eac1d503b238f44d4422186660fba0ecc989137207640ed82210fb612e64bb8990844306cc04a8091043a088419783330cba26544da8c63133107661018b2283ab2624101820b00de01b40358051009a013c0d388f10c164a240ea81d9033e019c13784b913621b649c48636897326e41018095012e1a8c32b84b9136a18d436286f911721a9c4c8441b8d6a106c6bb460b841623c44c482030c1620c46bb89b09063262410588f10c16069c10184b9136a2b3c6f0869b0c69182e0d3860b0406106c4d884b9136a082c019880f80f2264225cc3330d95106e36c869f0972106c3ee46cb8cc21b2c4a747198e661b2e5948e608d83080c04a8091105e20c45f188bd1e3e2d44112449f91ae2dcc11281db1645080e360804f00a201ac036806f009a127c944863d012a26e410189a50d9626d43378675136226643518c1711722da495c89a08d97269419a8333132a26242f6c551208e2672101c9b90d820c84027805100d601b4037804d093e4a2410586cb136a0cd41968333132a26344c48f6919e2062c40786a10d4626c433887610e3241344bf8ef9003217b4101912a901f33c431e8095012e203c47488bd0dfe26c433889b30d7225fc10185ec901f1d1c3a283771ba633244ce46cb809e0144035806d00de013424f92890d820c8431e8095012e19bc4d886a30dfe22e45b4873b0d961d7c4c4832f13291b2e73c89951f222642360c04f00a201ac036806f009a127c944863d0416025404980970d8226d43378675136226644bf86cb13721a8c4018e79132a00cc37f88bb117223045f18b690f0e39843a383e3034e0ddc1d98c1b1319200e4d2854f20822672365c20b0d8226d433789b1009e0144035806d00de013424f92890c7a3c645f188bb0d9626e23dac21713711b2e04a8097042d1b0624f863d0416025404886cb11ae2dcc78c82250d82076c3b5c9b313191b2e027805100d601b4037804d093e0fbc94446c1893e18f41058f191cc2069c360863d05f60ddc4c889bd05aa26844dc83bd0e663b645b646c988c218ec2a290110a911b0631e8095012208940ed849f04163c646b280d9133a154c2a88999134a11747a9936d0c7518be06c899c893f18bc3358669136a18f424f8989066626644da8095012215544d285450a9216cc80587330c76235c0ed9004893f18bc33489b50cd626642a9899d01b23de42a2899111ca15cc4dc85a106a626f464b8994840718b410082030196006424f869f0132020c03390628c5f18bc226866b1332199c334863d136a1b041968333131a26cc4c446c1936226d404a8091012e2a9c46b88bd16e6213437f8e6108f21a846c146b19daa0ac2346c0a7066613ca313c0310a7916961a98f2a832b06542c185810f3106563a4874507221ab43cc411380d23ebc5ce40338226495c019412b8c1a183c22181c10396450c0344113822604ac0aa4113806604ac7b38a8502562a2c5398033032a4efc3468a4909f61a0c53e85e315221a8c31e820b128626044de8a671aea4ae431393191f0247cc47086cb0d92109c21088b9106a305c08983d72191044e12a87b505621fb41d0879d0932044c2d2856c832b04ac54586b1150a00cc3a68a7d0c7e0d8c52c8d1703291ac69a18032849f0d8c463412ba4f600ca057c9110d8243da053c6a706e62a3c0578bb107060b3c40182eb014e276c71291d700560a044bb8b69196a37dc3a440af8d4e0dcc54782df041604ac057824f21e63332057c12b04160dcc053802b12ee20545b48383059e29cc5978cb50e92097425a877b156a1f0443986b1015e00240c990e8849f0a041b98a8b058a04ac3538a8f014e25dc40a82cf05be1d84456832120fe203c7aa83a704a6457c8338193049e299c08d876a952b165c45f48ad85020dcc54588ad14fa19fc1c180a7034e2ec416782eb01721d841628a94915b0dcc1c180a7034e0a045458bb1059e0bac45680a301721d84162812b12ee06d40d6876b152b062c1ae888304a608dc9b5805e915b0e0c167828106e62a2c40a836f10230e9c441476b841626040158bab0c7a19fc345867314ce29f45248a850ed637bc6078ad68ef3420c0178af082570a041b98a8b0d4e2a3c40a8bb116d20e0c16782df0e92259c0958ee914e60dbc879907f074e203a1b9c77906e62da41c180050e922ec416f8d8904862ed46af477996d20e0c35380050e9220545d882cf04161de40958ee906de0c847848a948ef3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c3238b3115610bce35a89bd05e6265404889850cfe12e499842f3937a0bcc04889850cfe1a9c328899d015e0bca360c7030bc11a9e3b08091130a024c0ed8301131a07547b786c513220b5488d465185e602444c2867f01260c04037806d00d60144026804f0aa626646ac845d11aa127c38c44b98126076c180898d101e0ecc8ab882e893f0b148a6829b01650bce4d28091130a19fc2a8899d0aaa3eac4cc409383aa02444c2809500de01b40358051009a025c0278651012618f4339866d13624a2455588d7117a1ed2049c6c1012602444c286cb11a2127c4d482f3137212e44c4449f8d96194431a849f1332196446b88bd0d4e1942365c49f13320754037806d00d60144026804f0d964a2432c87328d97194440189a5012226147d484630d82024c1ae849f13320754399865f1362220c162876127824bd441946c1893e1dac4cc4093932a200c4d2849f13321dac180898d10620c044c681d50122261404a809307c620bc4158c3f16721b0406f91c103922622360c54716c226f2328c49f133201bc036806b00a2013402788d50c9a19443658651093e26642a9899d00d601b4027806f009a014446a88030d822692456c50900311b06048898506ba062c180898d03aa26f436089b1058a3cac43f8fe7137226444c48c75014e399a43fc5950dd1194624f899900d601b4027806f009a014446a864d10062694180898d03aa025404b887f136219444de487f874e02444c28883132a20c61d989bc901f0c044c681d5012a024c1d983e29007127c2aa8998893f02444c2849f160e26b224fc49f0e3302444c287190d1626544dc81d5100620bc4158c3f17362ce439989bd0c8226a4180898d012226141d987530c3a1ad443f933090070c044c681d5012a35fc4c84719937226c44018990893f127c4c846f9858a1be224fc091130a26e440189b10d161c64468880f014e1d8424f89888e3302444c289b9100626c434581d50e661c6432089a5135245347d39082901f02444c282c506022634037806d00d60144026804f11a2233c5d580a7167226241a88b3f046e4a240d3864115ea1a847b786c5159626f2401c1d50122261404a80970c8e2ac446888d7014e22f44c486ff0d421a8c5be89a88fb3073417a46cb8d9626523b5c55313391b2e180898d03aa1b2a38cc091130a0b142aa89990df30d744d546c183aa025404b86c08d9742445ca91868ca31b1c32846c18d8e191c328cb3315610f8606b8ffa860326441f08995060226240ea8379244a1944416466383160d143428d210092355c91680ed0c0a01a40a2814726a600642828d81045d194605389b88bdb0d1496043e1812226140788fbf0a9237d42758f54860302444c2833f03a226942f683e083ab02444c2832103aa26941808995065626341f0c55515e62662180c1d5134a0c84048898506022624193898d0aaa15444cc899d01e22f24559804908aa43ba180c1d5093d085e2b984c7193a312a101c6df17a907663b088cf16721d4c1d38bf503061b720e4c0d9197207247f941d5864202444c281d5132a0cac198898d03a226220eac321012226140ea89990aa626744b1898d064e26241018f7926fe165481f41d5812226140ea898d064e012c4c441d5812226140248e6e831b16848b8409183b226d40488335132a0cb44c683331312085c2f6897b13490246035806d009e01bc026805103aa235404a809103b226d432789b90e66235c5b9822503ca26340ed89b313121a344c841659bea31740b2818c83b326e40ec89b100d601b4027806f009a01440ea88d507c22f8c3288301137a10b44d4863799da0552180c3e117c61944180898903b226c4035806d009e01bc026805103aa235410589bd085a26a467686368ca30c044c4806b00da013c037804d00a2075446a81d91362192c04a809106420d0c11281e513190f860ec89b100d601b4027806f009a01440ea88d50c96025404b83e0860307644d8806b00da013c037804d00a2075446a864b012a025c18083e191761bf41d5c6c713790c06035806d009e01bc026805103aa23540ec89b10c962f8c331898d0602082c4bf83aa860307644d883e113521a04035806d009e01bc026805103aa23543258301034e194445d88c117c61e1c331898d19da0c841a48995071a4892328c9b1012a025c63e86fe860307644d883e113521a04035806d009e01bc026805103aa235432583010fb6333c4c84301860239821f0c06b00da013c037804d00a2075446a864b012a025c0d986a3170e314437f41d983b226541f086508cc701ac036804f00de013402881d511aa0254048832526351946631806b00da013c037804d00a2075446a8b19131a07944c482cd064a1d7404a80911332194411287d915f22b4418680df0a921cdc226867b179e4a221f0c1d9132a082c1f0899912fe39e440143e186aa3d120ecc20b012a024c1eb8663131207641908329131a104c4bf8e3f133a26843608f6511da1e1c8b583e08d830ca44c6832103aa082c1bb8c1b112208760cf89b283b30764331898900d601b4027806f009a01440ea88d5012a02444178be30d8218f432289a917ee2fac0d3898d03ca0872360cbe3131201ac036804f00de013402881d511aa0254048822503b607943b5466380d601b4027806f009a01440ea88d50416) (q (ReplayFast.packedGroup 6 0xe9c1d9888312b9113e4aa8321064e44244a8431d807600e418e8071007600dc01e8b73114a2f3c314896f0d8a1ad4390871b054219fc4a6832d04490bce07c8955007600dc01e84f10a22258432683ab16e6213445282f308f22f3c2a9841f12de259435a88d31f5e184c4a891e5034e0c9c111894c8757255401d8039063b2024180ce5b12b10bce3268037007a213423c8553083e14ec4b240f981f20bcc180896d0aa22594559844108aa234c26689511fc6090c4ac430185e603c45d68301133e0062180c0f905e60c741d58e9b06010eae31e86470c9e25d4941894c860301c465f86c50d8e25d4288867d1b6d0bce30b89610c9a15542a9896d12ca37d4559899f0b622fbc18088d30a7625442b9897d16da0e0c4ac40f9807600f44b780f912c215544b68df5133e16c41808cf281f303e41908df5156611646eb816f05e50c7619080f100e22eb418081810b66042c2ef84830a950c06078807100320bcc09c8925063a0a3484542f39eaa017c4ae89b305e509fe2d9922a81f300f401d8cf280e300ec01c830112f209fc4a88071089e260436386cb0d4e229c4528321101623dc3a98751074e16841d5894d12b2396c4aa8b5516f6320407c907a87570cb41d54765865a37d44aa444f80e209fc4a8830112f225d43b0896d0aa2411c4b2439d8aaa25821bdc55512d901d61a887d90cfe07341ce88be80e325f44ae827f12a20c044bc803b007a01c44b2807519e60c8419a832b129a25540e8844e80eb257413f8951060225e43da804d04fe25444b7807512aa01c44b2830112f2257401d803711fa26043b287670d4e0dec39988d111ae2d145b48b73114a32ac8bb87270d6a2fec4b4894d0afa3d947c38223185e0ddc6f481a705f612cc619437b84fe254418089790c9e2534154c33f03a101d6180897904fe254403a863d0c9e4b844a64075860225e401d80390e66235c46788a515a23ee48bb40718602257413f895110060c044bc803d007633cc4b7837b11ae22945b9876b102e09fc4a8807500e600dc00380711efa25343278225044645dc154872903761f243e787e31fe2260475383ad06fa0db2401c95d12f21ed61908335065625344aa81d10ecd1dae1808979007600f461d8b9b0ed625bc3208bce8ed709fc4a8830112f20dec19a832b129a25540e6902886f70c044bc87330c7a19341bd427f84fe2602227c55112d909fe180897904fe25742278327066625544a6895912fa029c45086cb12ea1d844b6876b0c7a193461b89608ed70c044bc803b007a15445e789650aaa25bc4b087198d0a3eaa365c03b007a191c88c444f84fe257435389750ec225b44be844f11a200144ac444f807a00ec180897919e625bc39985510aaa18f44b2837b9f56258213fc37b12da09fc22746a7860225e401d803d0c8e1b1c5928ab084ff0c044bc833107ae25f43b2827f0ca32344308c0a712b109fe01e803b060225e4679896f0d6a1ccc31e864d0c9e35dc3078961129a0704288843504fe03a44cf8bad0031113e01e803b060225e41988cf312de25549ac880510162ec446d90911f8618f44ba86b50c1e25f40d3879286f70c041eb85b70ecd0c06180896f1302113c1bd8974889f113c180896f0eba1d6c4ae8981007600dc01e8611179e229c3f0880b20a232444a68bdd12a91846321864512c2495c4a6444f860225bc01d803d12a2113c4ba875d0eb625744b68611179e190c3228961171a2532308c981114a23dc4ac92b112d1113e4c0830112de0dee216897c860326041bd8301089e12e665b8178889f25444a6895d065e113c4ba867b15fe12aa227c03b006e00f4363864b0c522bac615437b93020c044a6803b006e00f41bd896d0eb61d7c4ba895d0d8e192c31488a7114a1f8447b8c2b0ea60ca41d383ab827225521bdc969007600e42d183ab0e7a2fac190835512aa25741d9837a875700ec01e863d0cf625d43638c9286031a0c180921d12a10c064be89810d060c044b289690afa0eac4ae8b6706be25b4676854f12c10eae4be803919aa49744aa430192fa1a0c01c873d24ba4a1c190895526b225741668cd5100a0e342b98bb110750bce1988950812b02544ba896f129a3154351897c812b25bc31e803b006e1a244a6905112ba1d7474b40938cd611745e3848909ca412a048c3670ea901be5098a211eca2852036c855093101ae308841715dd014695c8a3e809f1a8c534404d8122261404989b506c60bcc04989b5012226148498301012626d4035806d009e01bc0268051012a235404889850eb626f44dc89b11a7210b4944430181261cec4da42f3937a26e40488985012626d41af82f309ce26c2179c093136a01ac036804f00de0134028809511aa02446c58984812b02444c28093268626d2049c04f00a201ac036806f009a025494480930cb2266432089ad08ba18f47d441d58ec2100439181831159024e0ea8733119e2b4404981db060226344c88c5b137902560ea806f00da01ac028804d009e0bcc4d8809511aa191c55888d7117a0eac78f4095812a0bcc4d8809303b60c044c681d5012226140fc81f5264e262416680971332197c39988cf15a20c3406f8555134a252c2a3409585e626c404a865f133212e44d6809788ba113a04ac6a105e626c40ea8095012e2cc439944b98d420bcc4d881d5012a) (ReplayFast.packedGroup 6 0x69c12a82b50fde1f2c0dd839d12aa0c343948c0f15b61d1409b8746873b0014081902912a1040e1bd897500e225c404a897912c213341d5865912de0d244ae839d129a25f408193590c222012266c37b12ea0d244ae839d129a01c44b8809512f20c9c2f68954873b258404a897906662a9c328897c86f725841bd8951012a25e41ce896d0cbe11e41d5c09512f213344be437b92c20e744b6803d06922574002935d12fe182a01ec961007a26041bd89510bf2258401e898107560c84002839d12da0dec4a8937f069225742ca818b01b231a481f897e875702544bc897d073a25b41bd89510bf215cc55d83ab12dd17e67bc8004875700149bf834912ba3fec1cd906086f702544bc839d12da01c44b8865f0dce0eac4b7837b0d8a11e43998cbf119e168456885470a8a4d6423085f901d111e604a8979066611e44a645f980e225c43c2860f12b219b403c437b875625bc1ce896d06f601c44b886e70d9616cc2fc46cb8a8e03bc1d5896f00e225c41ce896d06f61b9c2fcc01925921daa1d5c09512f225f41ce896d0cbe0eac4a68479099b194439944798692257404a8979064e258c4aa403d807a25d21d5c1b30d9500f64b0839d12da00f42d98ba2807b25841ce896d06f600f400c437b80e225c4180c5b1254d00f6038897112c20c041ce896d069225744a28673129a45bc4c08005012a25e44b78659006e00f485f84f10a1e0dec2e3853b083e3c9c23c8eff109a0eaa1bdc005012a25e44b7865912fa00ec01b803d0a8a1d9479383ef0a76234446b857316d22dcc4268745044617e423c430192c202544bc837b00e225c43338301000a183421d8e370dde25841a4895d128a1334034878501a23fca3c2c1a70382071c4a689510d9702544bc803b006e1994199822316522a9a266c34912ba1d84161826d1c8a1eda180c00500e225c4333860d0a7213342b98e37034e1bbc4be834912ba25642bb830112a113361a4895d000a02544bc832111ca254419984cd12991a9e0028071206625c233ac09512f201c4365897089db25bc04a89790cb63c8a1a4c34909da2554002809512f201c44b886a71016236c7c9909112de199433a434986922532353c09512f213b44aa803b00723e641d98980869300143538951069207244b64349800a03641ab807112e20d2419c8fa911a63de44728dec8d97155419c89608d4f02544bc84ed12aa0cac038897126b230fc47a86a712ea19cc4c08fa91f1e1e142a346a7812a25e4276895506564d6440588db000a01c44b88aab212225bc32f8675a0662582276c981012a25e433a894d066a1b2c4b6899f129a01c44b88ab30d4e03c449689b3063e254427686670ed701e44ac46cb812a25e403889710aaa38044b046a7800a02544bc803b006e25bc1f7865b11ae2dcc791822312a2069c814467580e225c432bc0f106962eba179c5b322dd00164b2809512f2001417944cd80e225c4339809512f2040c4aa832712a2073478041038ce607ec4838103204a45ba002c07112e2001419c894c800b02544bc80050cc225d4332896100e238b44b84483a2de3fda227c6bf0603498c8244005812a25e40388971000a0cb4199833512aa25444ae80f11dfa26cc0458463040235bc7008d3e800b02544bc873312ca23445b4830112a200144ae897d07a625a2002c959130200144be43018602255401b803b11ae2dcc11181a711a22da4227895d067a25f44b4896518123d92227c98112b200dc01d88d716e6233c59c807112e2259404a897918560eb44ba87530d8a39cc17943018076233c568898100720c021cec0950aaa25e21a4c09512f201c44b8867907390ce633c8dbc85e7154c4b0409580e225c41798da112c202544b7803b006e00e467e805312aa2544166822b129a0c9432e81b317510bce0388971067225d43ae8ddf130225744a8896905e625b403889710072168c7258cfd12a90ce619c894d05e601c44b886770dce4efa19cc97d00e225c4105833912ba37144b0897f12d201c44b88cfd12aa02544b786570d460bcc4b68d290a9e239c4b28be31f7625441928f2286731b9c179831d87ae1da2179c09512de01c44b8875b0ebe26044ba897d12ba1a8c18e894d05e619d40aa431d80e225c401c81d71d2625544c3895085e702544b787390f12254207cc4ed125a18d4805831e812b02540388cfd12e102564be896912aa025419080f912a24d644028b6917620bcc1b0895c85e72d741e98bf30ae631144b240f986b60256038894112e101c607c807115c203e4038803b007a02542f1896f05e618a44c086c7177e25d204ac0f900e200ec01b91771142229c5d587e105e625bc18e8339129a02548288dbf12b90ce618e9177114e202c07c833906420d349ac433981f201c439d431d92a201c402980f885e7229c40580f900e200ec01c82f312a20c745dd8955061a0b540bc431d80e20ce407c42f3914e202c3f080f900e200ec01b87370e7619ec341832112ea25349ac8c2b0692257207cc979130200ec01c80f912aa0bcc4ba86cb114e202c18042f381f22554179896d063a0c9c195832d12a225744a6804b07390c7601d803d19e625bc2a8855512ca44fc4b042f381f225540388617007600e4179831d0c7a1934327864112c225344b78049089e120c1878c3f11ea1ad48ca871a8907))) (q (ReplayFast.packedGroup 6 0x29ec16a85171b1d03561a982f501aa019c025835301f6074c21f80e7044503ee823803b000e012c1a98021038e067c12a8d0f073a0eac7e785a10e66233c59c854901f603f41bd844a873b11742a4912b1bc909ae0bf80ef020d09560e3803b000e012c2a2844d08ba0a2a06ac0d50a9209ac12a80ef0b6a360407e8d0e84d7151406ac2550076001c02583530e5e113422e845508b20354135818500d2151c07d91cf03860bf2135c35305ee3db414540d586a616d42a1817f02de041c1ff83fb01aa39043b142619eda10d417b4255873a0614034817f0c7a001c02583530e5e1ccc4678b3904c200443b182550b4216d43aa8459074e09ac13383fc84ab095422e847d0fa21a42130c17f0076001c02583530ce219f41618261083a16d41d58254883b116412a826b04de44ba130c00702fe00ec02583530e161c1c20e82550b6a13a413582610d3d09ae13582fc883b19f433883ab889a0a2a1cec3530e5e0e7422a8459090a0bdc085810d01de035400c80690572070c1fd840521621c2c3b1439d8c7a411c0038733119e2ce42a283530b420dee1bd839d074e1d545a0439d87fe1c5c1fd437b8e5e00443b18ff50ea90d267f6806885ef032c148d1cf020d0a2e02680051f9e1ccc46888d7119e229459c8ad118160a2c16a8acb1ad20ef413f8f3d09ba00246cb428b9436286445a89c484ff0134002881505aa2b2c6b483bd1b723bc479e84dd1b2e01f405487eb235d09ae07d854884ab152c07d82f68447032c17b421594ce2a4452c8a8b14fa05262be8aba812b0914048c36d06ea04a475b403b93fe00ec0268a0b012a001c0a48b6d06ee41844fe85170e66233c59c88d110e22da448982df07ae16842b4856b141a02447c6403b93fe00ec5058353012a001c0a48b6d06ee41840c5804b042a25cc1118ef9140e2aec0dd8a02844714442e982c8842b0014026803b0316282c00380950e66244c5788a07141a217c4fb4149941627fc2be904713f900ee01d85731ef23b2201dca0b000e02545b683770075025602589c30c7a196c04a403b940241847134007a08e001c196803b22f102563308a03089e281a01dc18b029200ec83088271fcd00ee003832d13fe0254003832d13fa052401d8761141628342be85ab0b5a085456291f0842b00140268149000e0cb401d8761140e19845058a0d0b6e244c025846703760ddc7f38749094610fc8ae88e711d223840498c3b117a2ce44098a0527161b1c3be807d157a077c755885b0fd62b6c27e81170dfa085464687a28377062c1a982f505ee073c0e380cb209210c422a850b083a12ec2ec4095800e0cb44fe803b0ec2282c50689ff140e244c04a4149800e0cb401d8761140e282c50689130b42411c4fe89ff012b15f40388a03012a0ddc7f38c73087e1b1c0498a04812b0d4c17a82f7039e071c82480cb087e039a038c04d000a15f428b86a3177900ee003832d06a6062c82380710076281a038c0070dce02542d0832d141a0d4c505818b009601c41bb8fe70736142c2f08573098e12ec63986c50d8e281434f80990207117431d407180e2052416483ff216205bc46284e312e6178204ac18b00960d4c2ef90450a163f9c4984071880a09ac164403d831600ee01d8af0800f012c00389cb0aa2273c0c5807113b62bc41a9803d0bb2142c7f38095248a274204ac9d513b210b404a403d809627344e180071396276c4ec85a1007a012c00389cb0aa2273c4ec818b13b627349d288df0b4216cc2d8801902060d4c1fd82910516270c0dd86a11f0e238459c8d6922b906ee34f89c5092a39646b44103874e0a7414a875511e62da443887450ad21a8424a869e80e7062c1a985db04fe358c2d8850b00323f9c92840718096276c02589c3000e272c2a889cf13b20d4c01d8573139a25cc039807111c21d1497e89d105ea0bdc82481c7098612ec8a980ca80e3012c4e18007139615444e78353007627540c5807122ba2ce44e18acb0d8e025656289d280e715cc1bb8fe7005e3d9425d89c511c20b541de8b1710264e5a038c9d9139616842e489cd12e60b2401ec3771eca48cc4e2403b8a223be45b580398b6216cc00c403783162bc2003c0d920c23f9c21e853e800b00dc1a4895d000a001c4b68479208e2542003c005006e001c1a4895d012a25e40388971208e19d47008d86806f25f401c88d116d200dc4b6803b1a5225a201dc0070d4e25bc4be807112e21a8c7168974806f001c353803d129a00e446b8b73012a25e401d803712de196c11282a100e625bc003897d0692257403889710d4625d433886d91a2901ce01c88d716e600f44a684ed12a223445b4897d000a300c7bc403d800e01c44b88679000e01c40b489708073001c04a8979000a01c44b88039007a2534039896d020625d4329903312dd040e003834912ba01c44b882c50ec214448a6916f03061de472285de80e700f433a894c807b00e4003809512f2196c353896e807302543998978800f02544bc834912ba00144b0803d020625449ae894d000e2a9c01e834912ba0014081895106f600e44ba4007807a0d244ae8005020625441bd8975000e00e61908d7b0d71001e02688cf15a2235c5b988d116d22eac04a897912c200f41a4895d000a040c4a8935d129a19941bd86a112fa01cc01d8037000e00e447e8223044a) (q (ReplayFast.packedGroup 6 0x10b46ad8a5e913f3eb43a943c9879228a4943889f12e20f24514875f14b61d745a188e2913f25c41e48a2900661d7444f868302f2258403c89e6913f0f2462b8a2887930f2401946379d8249744bf816501ed0f261eb892714ca1d344e683c914c219ec31b889f002e279c4b98bc313fd25ce7a688090ea6076c3628fa0913f0f24530867b0e9a27345328a5f0f121cf44f3834f12e518de5e180f487930f5c4b886e70ed2227c1e483210c6d227e1eb8a65124e1b143638a5f0cd24e6431a8bc313ce076c4ff80f510110f261eb89710dce1da43a6889f07923b040aa489f8e9a273453283d70cd24e645e189e713fe03d495542a78eb60a9a1e4ca5f0d8e273432589ff01ea07941e4889f0ea525ce1eb892713fe03d40f2880892e325c45878a5e92e348bc4e68d99145200cc4b883b3124e0794532880900a6279a4b8c9ff1a3a00cc5df8bbb09a1238e51d854f149518b620e87d503d5106e333841a8133026434f862d11c525be413826092db0ef40bc49698112021c2248021041125960b78cbc92c30d6c236441399a2104c4aec97f163d25661ad873d087a121c554495583ca252a4a8cf8b10d925363629310929732c46208ed6928b473c08248e581b20d04472493d8cfe24c619f8fbc916f1c441a88443116d24b63ca83de924b2cec56540db81b647ac034491590c245bc661801891fb278c65a8a1091bf15142318fb4835f06bc1c98828918f04dc26648c59f9e31c2269ca8f14fa2cd4542440f9b0e275c8f68a0880db21c45b4848f0e8a1d242b585690d561aa4094840f09a6016c03648c1889e107245fc68315ed22ee0388a7484672be456882328f3321d447388f50ad615a46b48798916b0c8c3658c3f0ef122b62258260914f0ff413048a39b6608520ddc1bb14e9227e47a8729114506564e9842d13a101360268194910b013455f4879809a2ad2436c04d1bd111460268d90800b0134002845090bf00140268ad8909f013482c484d800a01347a3483b809a00144364833800a4482418c005009a488a3b8c04d000a1dc2413c04d000a40d2410c0052785203e002804d17f9202e026800515b92026002804d16ad200e02680051aa91f86002804d276905d6026800502e91f460268b828847013400284228f9701346d247c9800a0134756448b800a01342454575800a01342ba46d5800a013436a47b7809a00144c747b5809a00148de47a1800a0134709401b800a013400d4235800a013411a479d800a01347a54799809a3e323cbc04d10411e56002804d26491e4602690e08f0b013478d477d809a34ca3bdc04d1c111de6002804d24711dd600290428ee7013400291828edf0134799476d800a44ca3b5c005009a46423b2c04d000a2212397c005009a24f238bc04d1d791c2e0268005109d0ee6026800507711c1e002804d1b4d1b2e02680051dc11a9e0028ea88d2301345934675809a001442f4025809a00140124651809a3f3228cc04d0a311846002804d191d182e0028dd48bf3013473145d3800a331201ac00500690c4e02683128b37013444f4599800a39aa2a1c0051c3113b60028e7089c701340028daa899b013443c44c7800a245225dc0051af91226002804d1b2d1216002877488fb00143b74479800a01346e6444f800a1dca225c0050ed910c6002804d15791076002804d0f410ff602680050f390eae002804d0ef90e76002804d0f2d01f6002804d00f90dee026877a869301343cc405b809a016a164c04d0f290a2e0268ada84c301343c84255809a2b02111c04d000a278c523891f139228949da89fa842b013400289eb14064a944978a2d13a23d2c53d41bb93da274c56f8a8282234b2c6fd89d081cf1a7c25d938881ab437c50f4093a1b22a12039c68b091101be5478a1f150229e450485e31b2900ee4fe8a1326ea35a2003c0d500e611747a98353007a411c01d800701ce0ddc7f3850b00de2e7c8a880df0ae6130c0498489042a18f43998b6d119e28845688db880df11742d8937d042a412c31e873311a2233c5b48b3915a2166c03740e781aa01cc22e8f5306a600f48238007158a16842d8937d00320854039845d06a6012c00380d5031605a431e8cbf0d8a18ec6b89037022101ce1a980d5007a0354823803b000e012c12a8fe701ce088c39988cf15a201cc0dd821525220a2c69a8db880e7171c2e6807284473f9c0c5804b06a618f47e78f6d05ee10d4945834881cf03540c5804b06a6088c31e8fcf04c2039a111c0070076411c06a822304aa3f9c02583530e660dec16485a1045e25cc1a4437b8e6623445b4822316da377403792eb01f6445212ac0d50316411c01d800700960d4c285822304aa17642d0837b0e66233c1648b3916da436c975437b9f9e10fc07342c991a2233c4388b3921b6276c5338a23150a4d14975856b05aa0d9c56a4255800e00ec82380d50316142c11180670e5e012c1a985730986039c5b68377059216640dd869124aa0a2a111ca8914422a0c0e9ca9101f70ef459e40e78c7a3f3c7b6848908aa0bda06ad047000e03541bb80fb01aa3f9c02580070076411c073843f0c7a35dc02580070076411c06a8fe701ce10fc0498a9c81fb19843278a7e81cf0ddc07380fd206215446b640fd86ee03ee2478b6d20ed039e716848f1f9e1ccc4688b690e9201bc5328a571506) (ReplayFast.packedGroup 6 0xbf453583c90bc6145c0568a6d24f603dc4e78a011f6e0ca41d4817885fb377c115ca6d01a70f24056ca7301a627a437380ad0ed228ac2be82fd238a29a439c822b139d0bf63738769145624ac91789cf0fc218dc50040d38dce314c056c0d3015a239c51e82fd18ae1a0c23589ce85fb034c05688e710c622641aa857d0a2e1b9c51e8523238a29a456186550d4614dc30180b91d262ecc0d3897f05fa0fdc08640d38afa1b9c51e89e901a647145348ab92686273a069cc570d0612aa056c57d0e8a1a8c53486a1249e1aac3a48f3b139e0d5451e892b0e7a2504714846b14d623d42af875302f20e1c2714025806615142a485a101be326c3ac4017804a005c7d9802524ae02b416f906a815b009400b86870f1227ca00bc02501a6295c00b8a7b15222a242348a711a5a2a0c2958b77091618fc1e4848f11ea276400790b5113202b4757448b804a2e344f9848b14160b342348a7101a6295c00b8a7b150614ac2f183c911ea145c41b448b9fca0092234c02508d23f940128469171a27cc68c8a3501a6295c1e48517002e29ec5488a0b21360b34191848b1ffa2a0a245c5e31b26230a234c0d314ae00941e485171512005c53d89d9001e3f644f9846914160c94166848b15062b9c2f18b5a8917282c0128a911b423ff43af909a88d300948b482ff01a6009400789f3002e29ec85a8a891fb2276452b83c90a2e16dc2338a91127e2a0c57380790f8e2eac23492fb0242223421288ad0916148451a47c78bc6228445c88f317ca45ec3a887530b5a203c1fe8d05055e215c926474191ba4d5c2184025804a0d3c3e3897f01e2375c5598df50636478465e4025804a1d049a189d88e83263410580251522282c0bc8991146a0d840bc82df196e4d543a04991802e29ec0d98325148e197454880d314ae269c1bc890d1b3a1fdc4178ad11082316c54481db16010dc61b8817a931b034c523898d13e600946ef8154804b282c00b80d314ae269c5238a7b15222a0c1e485170a9e29c43e389d9004a27cc42dc0530fe31d6c0aa402583ca178c19293ab00491f1e52380d314ae153c5388f6b02a9078636781e11885104e35385fe86e30e743e3424f89fa016c42d40d38826082c92b8ba71d4a4d0c523863d0d120dc4505899114e21da41eb824f13e60b3400b8a7b1506178c5738a89127e0f2429588f511ee226461d8837117a04840698d250c163d7c3f882b086e3104c5d386891d4a26443b48cf11bea0dc455949918826252e5d3868924ae0552209c4131b52252c844875b20d5252e209834f002e0364814821d1251104e4ec801714f62a44505894b150607942098ee71b3229c43ae8a89179a229447b852a8827252c20980171522264483486872249264651a89d914162a0c0f28a91002e29ec4f9911719221a1c5818a4692971234209866f2111104e50589d9002e29ec5488c570e7a28d484d832106b627cc1668e671762243451040179322267400b89f30cf62bfc5388a9119fa1cf46698a0b064228d416684131296076c36c8fa0933b26744ec89910cf62bfc5388a9115061e2439e8f7b13e60c841a78a3514160b344aa8a64933b49ec4c849998e7a2c3c1b0876893232644523899d14ae26648fc499d932205544c8899d250e25fc4d08a911b3241041b0884b22392686636899d951226445238a91146a266453887690e6e2c3c3418ae713b23d84510499982aa26464c88995a42e2d0a4c8c68115fe26fc92b906a931f24446564207833e081a4c6ca710a9e295a4c4c7e50861121e2438540930b160413048ad817e030445649819f2240b44738567106d25f6518832b140d25e61a992e2821303348e78108810b035c0424977868a07ec80b4433866610ca286c68b0a1a124a042c35d010925d63628bd08a0301241ab804b0a023de2303c04906ae140676691d0887b0d243f944338cb606cc5a54267871a0bc459580b90bfe107c64241f380920d2c040801903ee099c034843d092612fc29d40ed81da181a040c0490696140403480810866099c0f980e921dd099e11d82670479140621e850109252576078868b1ab24a0c303818111c7116400c44978aa2296a1e4c1790066238c4e683c914ba249c532849714524e744ae89e703660b3c197880292bb104c52d8975041e298224bc41314b6125c73c89e6892f25d4530841314b625740bc897514ca0e0c47189cd079229741eb841314b600cc466849692eb25d4373803311c60f2452e8a65085a13442468a5e92eb1b9c01988e312ea1342152c6cf054923360d982cd064a0ba44668bb10d5e2082447c6a3055e223a4bac41314b6238c029875b001e05524aecf6314bd104e2db88e302f208444ae8a6102ea292c2db88e306b6104a4aec175149616dc01988e3139a0f2452e86e714ca10b452f897514521da439c8da112ba279a4bac03311c61b9c268803307922974532842d14be0d5449088e302ea41a452549718d9a10c20bac03314ca148c2db848f12e227fc1e48a5d11c627344938975145203d43f089e712ee377c52f85e30c8a46340ba837d02f125de29188e3001e386a4bac03314ca0f2452e897714c210b42a7897492ef318c70d49759476371452f49718b6e148c532803311c60f2452e8cfd069e36a439e8a5f085a2984343875d01ed238e93d8a6100660d8c1e48a5d14ca)))) (q (q (ReplayFast.packedGroup 6 0xf740a883e485131ee4070417b866a193c0f2873315a63e62013c3351a7a19844a782af11ae233c46d88bd16e62ce43c3802708d612141448efb07c60a2c3e2817b02a64baa144c335055e253c46d8787090a198446b88bd08d62dcc0138d3d05123aac614828b0e861f141f2815102f512161c891028513198419a894f11ae22f423582af16e6009c14483b725d511ae35484ac804f009c015822685130a2419a894f11a22da423583fd04c21aac8be446b8d9a4baa234c45d0ce230849c380e90a910a0646882810cea279a205c32b07660fdc2dc8b8887ef23ec3c38eb8868729ac2aa8cdf14810cbe197834315010cbe10582df07ae3f3c1978bb111a244b21a1c3d7002629ac541857907910cbe10583d705be33da009c013002d0c9603e87f2855b3ebc745408181024a0c00c42a7867a143c2848f551c990a5e4678ad11672234462d81dd04fd088e3b0867f058a34dc7b7421596ba238441a8755076e4d5c1c68741083a1ef4305856b07521034169811c841f072c74a4141848605e2095c033002604ac0a0924b24ba0fda0ddd25d054e39420a0d123025700cc0098a2f041e27e409589c7064a05043739249145a23341c9883282830d34095c013041e00cc7b5812b2495004e01982df0282085453a8013037628147b58a7f0d46261c70790cc8027050410a8a750066004c7f282971f6629fa009c2151266050401982df21fa05543ad80130e7633dc19087fb0d950856197875b1b52252c0a0832f1f661e9c107875b0e761cdc01983c9042a15cc07f4215871a0b7c5ae8223042a239c5b48899068630144e181b305590cbe4a5834c8283083c197812b8d060504095432fa4920d32107c32f041d0dee1d98808865f1d34007832f2492294a197c00f05be1b9c850420f801e34347b5800f149e292c10785810b0600cc5288a27071a248c16f89cb22720cbc252918b06f609843d882e311ea1fec62442e391ba157c1fe42ad865e178c47388e111321fec61d8b391c220ba45f288dd0f6d083e019800f14a2292c513838d12460b7c5ae88e711c2226461d8b3911ba157c10785ef1a1a1d6c7d98a390c860ab400989cb22720cbc5ec8e110f6d0ab60198b5d11ce30fc0078f6b24b1083e0078a4f006629449248a530d8e30f2028c2ad2759003e007805108150286050830a80a30b8c1078050885f006428485b11df10bf617687f70ffe1ea45a385f30a6d0b8e171800f00a21fc46d442e380a23b9c028842f0eb61b9c2358469001e148c0198f6324361e9c0dd88a30792178c28b857d05fa1d2411188e708520b8a235c05108d6003c0aa446b80a227744f084690a461d6c7b1921b13da479c4e09269274248540bc4469801e01449248154885f003c205c15500a10fde03c8178801f014400792491329003e0288fb302f200cc007925700f1003e291800f006605e477693431ba10d360bc80790065003e5c6800e86870b341d9921282eb2e347d9800e815b12143d8406d805a00a429b405180da014458c80510a4602b41a18bdd272a03da056c0ad00da01440ba854f24a6278a0bac0ad0b0e00cc1a683c90b46325c0ba434d815a01b42ad805082eb168c28b858716ba0e3447388e118e6218c59c883526ae23742b4856b09ae10c43de8851075214dc2058ca080db014405680330a4601b41a18175038a345c91f93b8838b0d0c007897f1776212c3b4417599fa0142036c4ab00a202b41a68d17006633f43a693b880a302b40ba805100da19a4234899880db02b42c3803307ee23cc5b487450b46145c438856909521d2412f856b025201442f7806d005a102c02d883f085d01b623483f711ea30ec43188f3015a00cc2d1851700a2071429185870a6e153c014874d13f6290452189c9243e1b1c0368eb088d301440e28033015a161c33d854f0e9a315c3c4822287ef02b401985a3038a11a43a8854f07ee29046cc86c70eba290a234c0ad038a014401986690a9e315c1fb442f8a9e10ba1d4c0a3024e0472028c1c5015a0ea41e4805124da02b401985a30a2e0f5c2c3846911ea23cc5b488710e8a1d242b4856b095204a412f926f0a9e247c52083490bc6208c41b8d95059a0e5a234c033015a168c3a8920724161b1c9384051815a0f241d481c500a211a427384aa88d300cc2d192710a9e247c51f807127662722028c0330b46377c02887550a9e25b44fd405191e62da4938854f00a10ea60e283a90159047e08f87bd08610fde4fd8cb114490ea61e485870066168c2a78c11144908ae4ee8b5d13f107160569257038a08ac34380330792168c2c38c6319f50bf62f1838d072627e44e382cd064a06cc4398820845700cc29183c90b46161c5a1800f23e23744166801d032a0c94115842d0d8e07944aa8c7b125e31cc3a88c430d561aa41ca88f907860f1422884bb1cb908ae49988ba838b38b469640d38fb232a421f8fe6815b02b4069899501a647140698d2d0159034e0568687178602b434380d30f1227a2069c0ad0d0e00cc6318a2b14020ecc39e832112560b3440492571ffa3eda056c0ad240e08aa056c523006602b45008bdd01ed02b605689e9145624ac1d982cd064648c44048803038a1c5c2fa8a6b14d202b40698a6d13d228ac49580330c6e4d0c50089cf076625ca056c2fd079202b4536867b0f110bf6515852314d2) (q (ReplayFast.packedGroup 6 0x28ec33283148407076427883c914c6034c4f38203058a14444e68111062b2994102c68d1429080e52e82a10792298c53093650e66235c45e86ff0d4629920ecc1d9051e00e20ecc3eb07da177a069ca6701a6298453281f30792298c25689ff054e080c39988d116d2081416281d920da169418a8b52840b12b424b89fe8407034c53082a7067a1d841e48a630c7a080c4e686650c9e196c51d8a5f14ba1afc102848f079a3932101c0d314c20f2453182c5062e080c52f80750a5512b60698a6105fe12b439b8a4a8eb329743208a5e8e830f2453186650c9e196c51d8a5f2066297239cc64f0e6b1b6452f45a586ee3f9c3a3850f0d4241b21fcc6ad05150c5e31e80d314c21d8469d8fe70b490c560c486b881a7285418a89ff0792298c5328a6703e60c5c52f80d30e66233c5688b3911a22da449383bd05aa36e45c58f3d01be0d4c0c583f90c0e292a18aca150792298c5328a6703e60c5c52f80d30e66233c59c87350ea61b1409c83cb1eaa40346b28c23062a35ba069c6e70792298c06993648e6b0cf41e48a6303e6249c1d383c12002447c5aa89cd043a253c52588d1119e2da459c86070992442a18bca6514ce0f2453181f30b6e2cf439a89ff067a28541df81f30792298c55888cf1672235c45283168e6b0f245318a6714ca07cc55888cf1672388450a40d38792298c330865f139a28ec1a880d28a1701d44e6431783e60f245318b3d0d8e191c1d383c10ea20c5c25dc76503b6499224bc21d07e3292c1e48a630aa212ec52d421d867a0f5c236821c83e70f245318321010207cc24b8a4b0e6a28a439c89cd065a27fc0c580d908da40a46348f7304da3e744bf8fe71f5e0fc42858d628e7302040f984970392292a39bc18b10fe3f9c83047358792298c19a81c91399125e0f980810976125a303cf1d07fa1e1225dc3c914c6154c2dc8a3a83b31b140ec449783e6020425d8a2883e702041e48a6314b607cc4e68335065a27fc24b8589043b28a406c9029043a41f224bc3c914c6296c04083210aa211b452541f38792296c531858914b60f245318cf90a0202020a6c5e317ca202a076c6071ef102061e48a6313ce0cc41998327139a125c39a89ff1452053404280ed010229840f986790d0a297c31f8a5c83e7021407681f281031a2c04040ed82fe03b20a6c14d14b51cd61e48a63064e27fc19989cd0662258c51446898bfa0b961728746892f0f24531832713fe0ccc4e683311452292c07881a3092e19be01c8df4892f0f2424b8a628cab0b14795463f885a299a317cf4f083917d604782d70611170604781ec8b733fac003455ba6fe47fc7fd427786fa285210cd39d14cd05361e48cf914c5047e2ad811f0792298c1988fc30e66253c52f865f139a0ce451d411f8792298c53383d7273a05346528379066220e45c5811f04320f7a08fc379059e20bc41687fb102a0bac1b69081050605640518127023d08661e48a6314ce0f5c9ce814d171632941bc833102a616e410c882d07ba09f4426421986f20b3c40a836d21020a0c3ca414d86f20b3c19888f511e623ec3fd8b9b102a1e1c5f082eb0e660db484083df1eba0f7410c812d04ee05340518b968b7317042dc45f38fda0aca2dcc3c914c628541bc833107ae16e439985510aaa292c51d85f30fee2ce441c8a668be70b3c1e48a6305d602e47698a5d1d32190419c8a5e8b7328542adc8d1014e29922a4c5eb089d127e1e48a630a46249c39985530c7a28ec024833914be191c3208a6114ba14446ac860508b2299c2a48019250627fc2ad8a29093e1be22adc85f0ff630fc5f985290ef115262d980ef0302176408281470b3d14861e48a6309761ccc31e81d10a422734024833906ae297c923852b8c822972290c3c914c61ccc7c9894f0c9e2974530862f14bd07461e48a6301e226cc09c834103a22eb44e6805f0c9e3d4c52f44bb8792298c1908335065627340e889fe895b0f24531855308d7001c51d402786fa0f2453189270cc20abc19a8b6d0e66009c46888d711b6148c5b488bd0f0e373c23584850999123e8b78fd488430d447de43638bc62f3c8d0862c863b1604247422b884217ea0a0c40d01723b4a080c36302021cd411589dd063a27e43ae81410d06356c8f841418456277418e89f91dce0504506422b820208ac4b084ad091a41a434391f0895b08ac4b08a0301b20d8c08087350c7a1a246ad8a07140a178c7bc853f0ae6107c7c08a0a863b0f5c1b181010e6a0c7434186891a2e280c50384ad14150c761eb836302021cd425d867b1282004c18e44bb93860b7c1b18a0314161ce4503875b09550406080873c86c7014c75284ab00a6277475289c31b3227e439b8017002619bc75086690e72280a1b0c00f002d08ae4fe800f1415085622e8e7c8203282c1b189c306c227e41ad89dd042a281c39c8a0316860d6c10a810106c21dfc10aca0b24f6270c4ff89131ef61cf439b89f906420d6c3ad8a0d13ba280469785790456239c47087fb167220d410a91e90366280a10ac38d17b215dc178872b05a215ac2b48c73024e135c10a44ad8bde1b9c8f889f9001e27f49a1906913861ce44ee448f90ea239c8ea448b8fd2182a1d7c1e9075e0c221f2c3e50b0215f4491828a87cb249c52583b18b1e0a2a0a7c8db0f0e233c56883b1029e0f7a0a8c6ed1062) (ReplayFast.packedGroup 6 0x20451480d3139a047c2db8a65004e2852069c0d30792298c0408a29023e29940f9873311a22da40ec8a5d252e28520ecc1d926b628ea0ecc3c914c6154c0ec40d3823e034c1e4822314c5074620e82dd089d047e533811f14ba29940f983c914c2083c4ff8a6303b2020c52f821911ce2e6c2a987331476193c0e88315139908660408a61041e27fc08f8a5d0106297c35a8a6503e60f240ec8a2914c6249c655821917f6279c5ae8ac70b1e21b413b864d12ba28ea13bcac704ba2d741c6873311a22ec429982f084330f245318a6503e6298408f8a5d0106297c4e6864f0e66236c3c388cf167229940408a2903b232ac0f98523142a4e741be821881071ad436c8fa108360a4c0418e36823f047c4f38a6503e60f24530820f13fe07640698a630aa628ec4d980f108d2076c2a58cef14bd083e530811f041e279a10cc3df0e8e0f743a48f8b07ca174a107ca6703b20f24531855314760204514852111b61e1c4678ad116720cac2db83b30ea62e243628e7314be3c94426815302ba0f8c0bd8f99054227340ed83571355047e040811f1451076653381d913fe034c6fa420393ce047e08f8a1483b329941e48a63010228a41d9832b03b228ec52585b7124e2854107811f05aa0df44f382030e66234410c8b69102a3b92101c3c90406298a10cc8d112922da489d84cc841f0f24531808114520cac0ec8a3b1496285408f837d13ce2db4101c6590e8229747be89cc83b30764101820f14ba297c530863f14c9083e0ec820314c2292c10786bd055a292a107c2ad0882297c0408a290792298c10789cd066a184c0408a290792298c0d381cf13ce3b4c7e18a65017223441c68904841f1a1410742039496080c89f8a5c840729940f983c914c602040ec8a5f145216dc49386410e6623445b482030e8e2db435786ad099a08644a442038102299413b8a2883b3034c56240f5875639a2069c5a1010228a401c8a6714ca03d406988cf167220e450a40d394c207cc1e48a630e66253c55881d901a503d653281f314ce0204514803904061684179863d050227fc07a8b8911ea23cc47d8b9b16d21e1c24d838d13ce127c2908a3a893f07cc1e48a630c9a2a9c52f847b1399126e3a383dd0d420a8424bc71d0b9a1c7a140c08114520a0450a811f0272279a179ca6503e6299c04085a1273a0bca1f9cb850e650a0601c808105020f3a179c3c91976298a140c08114520a6450a811f1366279a101c4ef0406299c14089cd010228a41e48a63066a1b142d08cbf0cc2193c53082f314bd0a060408a290792298c14086c50b4216dc4938a150ea24e7447a88f311f62e6c5b4878714ca07cc24d873306fa2dd468f83dd0d423e2c25a82a10de6133453085531d8a28ea1f6c38d10120b34847428194ce1b142d083c914c61d4447a8b9b050229940f9873307da2974320873487db0f245318a6503e61ccc2e48081145200e43708a5f0c9a193c51d89cd1d16292c2908315893e279a140c6c50792298c53385a10ea223d45cd8081145200e414d80d3212232fc4ff83211d09080e14e934881a729841e48a630cc2197c32389cd14762c1c52f408194ce034c04086c5040629940f98a610792298c4f38927142a1344053828111e61ccc5588acb0c7a297c4bb89fe8447197c3238a3b158a297a101c08104061c0c53283150ae6088c2ee86b88447168453380810406299418a857303e61d8436283c914c61b041118cbe862b07cc04082030e061c1435087610792298c63882230bc24d2c2ef802f1c8a4ebc2004223840602041e48a630312060c488916f0eb1080e1e48a630102080c51d9083139a1ce453280d313ce0fcc1e48a6301a6279c1018a3b2106376c4e64205859a3bc2101c0810792298c06989e70db2299452f81f30c9a0fcc399408181a6279c1e48a630102080c5308a65062a0fb411189cd0d6a081452f864f091d0816040820314c20c541f68223139a29943b080d313ce0f2453186670e36144451d866504090fb606989e714ca29741f6848f87d60fce46880a714290fb61018a610792298c32c865b147645344e6431594ca034c4f38a15014e234418a83eb83e60f243998a62862b080c53083150a2228ec04083c914c619941f6431586ee080c5308761062a1a8401783eb14ba24440c485e087d7080c530808107d60fb644189cc87d729940f983c914c6034c4f3865b0366325218ac3770406298453281f30ec20f24531871b0e4218f41f98b6d0ae61782101ca6501a6249c53382030792298c0f986e715620faa0ecca5f03f22732040c0d303b2020453241d9874e034c4f385b70792298c5338a6503b20c5453085091eaa27fc50a8ce3014e20144798c891de2213218ac3c914c6299c53283a701a6249c37383ec83b3123c53383a70792298c0ec8a61167a0c541f5c3eb14bd123e1e48a6314ce29941d380d3124e1d8453083ed967a297c10183eb94c20f2453187330cbe0fb49b2431594ca034c4938203850228520ecc3c914c629940ec80d320da1c8c350863d0e6623445b4933c83b3299c1e48a6303b20c54530820309e20a841d380d313ce249c5328b3d14be134498889ff07d6197c1f6ceef14750fae166873311a2235c4678b69176222f459c8ad11192300437f8f9717163cf418bc6a9114d0c5606989e70792298c1628511139a))) (q (q (ReplayFast.packedGroup 6 0x3c52a4315801e27c2165c00f0d2d09b60078a808463003c34741d7801e29e20e2c00f0d3106fe00786948377003c54941958a76107c7e4417995aa27da0aac1bf21ad05060078a6f151a29541498587143e3dc4013412b8ad215bc0ac8d9e823f27cc2bc89e8820300c43138d450a7d014e0f38d2519e6136c36b403b99be34fa019c00f151a288453d930313b1007600e8f78804b032405b401d82823ec465c4017801e28dc5178a3113f228cc9258b3d152e44c49ad8f7d1ded004e703869e801f004c080800f1cf20d5401284670e7a03648208cd712fe08c47f38978801f004c0808cd1003a005c029800f149e1a8c0958a4d0066047c67e895301c600ea029c01d025604040128013002e003c4918a4d00a600cc3c4874d0c7a19a44e58a51038a009c9ba86c700760f9447a88f30d5230ec0ef819480a7014c080c02508ce004c0808cd302aa05e4108801319a63d9a080c3d10201058e0788ab31bea13ac7aa83188203058c2db8033004e004c0bc8101002e4ec47c18dfe82c704ac009817918ae36643ae82110d064712012c02502c60d8451c4163802605e40b1868116ce1d345a18b110421058e012801302f2058c2738cd11f6608420b1c0131b8a047e00b800f1a1900960098025208e495c0098c6322d2004c8dd8dd10066047c25c8012823f004c91d8178804b247c0098033025628f40b18cd106aa290c39e80170c7a00945208af70d8e4a1c4e481750ea223d447988f7187622f40ef811f004e06562bc887116d205e46e7896705922cbc305856b06d237bc38341758b46009a012c0130066058c1aa873d0cee00920b2c5a70f91058e095801313c6058c3ae81650e7a05e41219355117d05960bc89e30026005c05388f3100a0f5c1908ecf1b95058e0bc89e30256004c39d835f048504ae7738012804b004c0bc8d9909c232da009c12b002600943b48ea4825749ec012404f814e48d2012c013095600941ad812a804b004c1ad804f00a600943b4404f9bbe004c84a81630cd2377c00b8033009e009c2bc85a30995058e6ef80130efd00960099395004904ae009909281ff029c47940f7905e23d478983e3171623741b8404f8026005c0078a4d01ee013c535848d095503de00990c8809f004c00b800f149a185c07b880524fe0d3c5e180ff009e25fc0b2404f8c7a004c3438ced003a013c18a40ff9786004c58f80d9205225fc9618fb1090d03de009800f149a28ac0bc8b69014e27a41ad8b1f12c21cf44bf8a690d0e4a5c00e402592fe004c0bc8017001e04ac33d8025145e29444e989330e7a00cc07b810101fe0b542b9879d208227b207bc0130c6d009600b8025001e004c0bc8a27149a272c69e8b7511ce30fc67580f7020104ae00b800f12fe004c0bc8025144e29344e58a51149e34f45ba88e70ff630fc4868ceb13ca058c080402592fe004c82084ab0027005c00780250256004c4f28e93002e003c7b5923f1a19004e0958017001e00945139343002504ae00b800f004a05e451389cb02562794019878b105a21045298f63002504ae012817510b50096012875b174a1cec19083ea804b06543a68195037604ac0eb8d5b0cee04045868c750642055422e8bc70d8a00920ddcb8d02a906560aa8017006606ec165834d06422484925801d032a0ca408090291ba603647d8826d12b215021a6c017006606ec1a68921249605e400e837d075a065444782af14ea0f749018dc8869b0d6c165c1bb002e00cc0bc90e721fe04ac4908321069a27044f089eb075a223a095c017025637420ddc017137e40cc09581bb05950fae0aa875b0e760fac1a7810087d71d6c39d8f6b1f663d8c0bc801700660b541de8e6701fe2da42b9906922190f963af8017263229321e4c4ef09ca176218ac9e914d2273c64c8a2a85e700a401582f0855b05e450f429380662a3a140c3311de509fe0d9891d08660ba409987d084ef1d4c1fb8c4a814b02ac2444027804e2852050c0a50141009e0138a6483e708044948b6f019502065c582d504fe00242444027810228a453383ad004e296c0f9822386fa33a43aa83f7192d087633082268283036454d40d385a6113a040c14114be034c0404219836609ea069ca67043a08640b785a1004e29940a08a5f01a6279c50a80a7048623cc0218d6913fd087653280d313ce123c52e821901120f240a08a5f14c618f432d93650cb2273402e8a3a84330f24013814114be298c2da84630432087431e87dd26c9087653280d3091e279a10cc0270b6a13bc0a08a5f01160f245318a5b1faa33e20fdc1fb1aca3d547ca414182822992101c6250c5217a4229414181a6279c0138a5b0792298c0f98a15059e029c1c1855111a2292c1f582030aaa19042b98a3b02822972101c3c9004e296c53183eb0aaa190451d8e8b14b9076669191ce823f13e42bd40d38406034c1f8821d03f626ca069ca6705fe047c0ed8a6503b20fac46b88a514be07cc1e48a6301a629843638629041f359c65f40d394ca07641f588cf1672297c0138a5b013a235c45288d116d20f245318927142a259c78b80d314ba01d410e85888407009c52d83c914c6155423541d994be0f2453181d90c8e29820ecc3c914c6297c320864f0a16297208fc9b313fd034e5b48e8f101502060138a5b0792298c2aa8ac51475009e0408a290406) (ReplayFast.packedGroup 6 0x105c3e4818b01620e9c1fd82bb0b9647c2058c361082e4c5c2ee863713ba282c35180b1252a0e0c4fb40b186c2105c98b863714161a8c05888f316d24cea058c361082e4c5c31b8a0b0d4627740588159205e27da058c361082e4c5c2ee87530d9e2e2c4ee80c90c7e18dc3e48a0b0d4604542db8913081e082c00783d707fa02c445c8b690a0e1d144268395130904561b08659049a11bc1c981b511ce3a8c44c87fb083e10a42fe89fd0e523ebc072cfd305dd02c63a986cf171610743dc83fd0fda10c43518659056e1bfc27b828b072a1d1c47388eb1132213407284730bf63a8c393872909da0b9c08a80b084b316a42d3874f0dfa096476a8325056d105e064863f06c20c84118800f081e0b1479590ac84630d8431b89dd081e003c1bb856f0462281c3398a050bc612445008693074e177450584170ae61d2462588e10da631d44fb8b3910261ea43aa836f02b2159c42644178316277420b85a10e29105e1d3875507eb105c4794231819218fc1b0823121590fa62a98626846315bc06486e7046218dc37380c9001e0d8431f83770a0e154c4fe85dd0602238459c8a0b081e18ac1f490550a290fa6180818b22a2329c2f0803907ea0fa40fc8e4303fe40646a880cd1fdd18ae207800f005e3ebc16082630ece17242a2862b01cd1d9e064800f0316177446f92ad0ecd15be3e191f1081e003c162836113ba282c2488a010d26062c3b083a70bba27dc2b780a711e644143aa47c38f861f262488a008f8f15541b047c3881e003c19085cb057607e411b8fc10f8a1f0c3b347c5810e022c95447c3801e103c15d808701160fa40ff45cb80720c048ee456f86ee15cc0178a0b253e1c72283cd1b141512461b080c90477155431f40c9881e08ec1b084910192280420785070c6e1a147d5822e8a0f185c2f791f08a07103c0078085045d1246007840f0642032434586f900920b1411f819f140201241b0855113fa12040844417814e27da11ec68b058a022c2838503016508be2a886268193283406485050c96103c024800f0b960c84117833901de281400c82bb047908be207800f0c96032428280490b9640f40fc81f123e2105c8e740c98c96103c024800f0b960c842ee80c9045e07e40f88a05239e433c20bc4550add08be01c8049031604341178147067208248f8914b18fd0326064823b86722812064c0490316043411e82c1219e1a1430284910476124c03481c1082e032211ec23d0d0a433a325c40f001e1da48b890f512ca1be2199c64b0c8e0fc2134c2df066609a23d3c34f15062a241a58b98857b19fc15e871c8f4300648b78efe8eeb199c90c8e3685b70b6c3ba4721830645ba14dc2bf05361c823cec51119451676051853688773f9c2878ef8827b0b340d3818b0a7614fc7d780b923de0bb41d387f715a22b8a012c8d30876234c7bc84c30b3a427409e81c700491e5655991011be91bce1a08f6d0de51e4618c83eb0a9e025c1a6478b86ba438a3c4c43b0c191dfe3368d5283b307642a341f3868204e414c89b301e233d40f947778cae0fc23b9c57d100d1dc697f89d50cca290a274c4e909411c06380898e8a1727a418a85510aaa142a3b4c883081d1d9e1908ed08ec7145c6f88f6486532a7c1b0832907e11d7e1ae8405028a041a3aec201137512be37b84af0df91d6e01c8f8900310a664d9829902711d6629086b1801e12fe0fb8d88856f1ac415b400385a2000a095c72b0255085e25f821686af0ecc45a404586ae0112001c0030f950c1657c8304840b0c9c10241e1878607823a6c9a30ee1002e2be800a8e83022c613473da3461dca1f3c5791ee1094e3b0825287130fa41f3433186620e2239dd2d9069d1ce68f181d68e6b40e41b047178e2e0dea391c58918151c1633f930a8e0700a4456469386621a4a379c34111211b7e3458c36884700b4211405d8cf2017236bc02d0f411b0601587908d7b41dc1a7469d8cf225da191c32317e51a6601588788d2f0cf48b64143805e050a34ac66d0d39116e36f845a8d1f1a14916425d92fa0d7a05dc25d01751a1e35e933288bf119c22f4683a5e60c52340d30907d519ee98683ea8cef472c1564669a5a60d3a31fd165069918de85581d68c4f458c18c45dfa2ce0ab22eed07f0525173685e82ac8b4b382c1a745899ae60a4a2bdcaa3062903ae07583d084d309a41f8456f886a1f0a295d16f120d148629083310a5615a65128555145514ae6c48cdf001d14864f48d89001e337c630431b8d161a146e841f79bea00e40fb831a8a17279465689e2869727cc1a7833114690c6e078834b063513e63238624863f06643bb4025a39e0092147c28f063d0dce6b4837311e5003e00792f6881f003c20744ef801e260a269c00f09a50046007801081ab003c06a44e7801e2212037c00f00dd01fe007807e853f003c14f417d801e05f2272c00f2035138600792d689a3003c4d744cb801e4cd225cc00f261d12b600792d486d7003c1b544ab801e476224fc00f226d126e007914e891f003c83c448d801e4212243c00f1de911ae00790a488d3003c8724365801e0d92231c00f20e1114e0078eda807f003c01f43f7801e38ba1f8c00f13ad0fae0078a6e87cb003c49d43d1801e28ca1b0c00f14110d7e0078a8686b7003c3b14355801e1d9a1a7c00f15190d360078a448633)) (q (ReplayFast.packedGroup 6 0x9be072840f01620c9c4fa89f300ca003c19082c50462192c3b4876103163cac1d38c4b0ae62e4c29d85db074a00e4131829d057a37e434f4231881e003c16280b1064e27a42aa863f0d161be40428e2d090226dc059819f010e473c06690d48427003c20780b1064e189c19085530c7e062c6ab8d2106723e6c0a282131ba1039600780b1064e08bc4f4818b081e039431383210aa618fc6908d5706723e6c6e8831b03ff084c0a240e58c4e02c41938e750c4e192c11840658162103c007832100ca039416281a503fe18fc19384b913d21d84138826f07d112e60ff840f001e03940328321058a069411d43c98bf6180c2f3825b0d8107fe0ff85dd07d60d3c18a86a1016203240ba929505df0e0c15642e5819a09aa0ffc321001e103c032863701ca02c418a82cd03fe1d84138826f0c4e0b14795802f0ec2220c0c581a5069a1a847d285e102de1c341ea87c5004e09b428b85e30c8623ba137c18b10fe212403441ff8642103c03280e5001e0b140d2841f099607fc3b0818b1e5609c443f802f1b5e01a211fcfa91f1e151a0ffc0e5083e0194190840f001e0b140d284cb069e0fac35080b10d72177406b80c90a8215cc01387450b463afa0d2c0490d16331c137823e81cb003c20784df0bba019427081a5069a0c5431b80b105ca107c26584b908e60d3c24781ff07d60fd41a78315059a0d7c350820b07ae22e44798c190dfe3e5c6a486cd0d120ff447387ed0ff60adc1268393036a03920ffc34f09c20d7c350820b07ae16dc28183010ab21c9c177886f09821fd445c88f30dfe07fc15b824d24010b962ee806509be13840d2834d06be0c5431b86a10162103c105800f07ae1a0c39385e304da0f241f584fb069e17247cb8d4905ca22e460c86890dfe1b3447383fd11321fb42b7860285cb2eac17245c991ea23cc44c82e596d20b9430143c98bba019426f81a5062a18dc35080b1001e0d3c281862706020f244798b691f0e009a1e4c34f03160d7c17785c9240217642d083c88a070d3c281835e8d07019426f84e1034a02c418a82cd06be18dc350834f0d0623ba344c35f062a0f941eb84fb0dfe0d3c23791a31a9e1df20ffc3010316329c2ec85410032168415d81f90eaa1b241d381ff01991a0e39385fb15ca23a4315d0d30559172e28b80268a07140c2e4c6a1049a032415680a70706434c81786f111e64a544738f97171605644238989048915be0da82b681cb480407245078d9e0ac2282c54f07d5140e26286c289bf103c03281a509930ce424744c197562da434441a580ca02c42078327034a099619c8dd0834b0c84007840f00ca4c5c058832713ea27cc341863f0aaa27a40c581a504ca37442608acb13bd13060588327001e103c35080650c7e27cc2aa89e911e623dc5b488bd0aa61bd431384f106021304653936c84cb1a842b9802f24020c1c1d391da834b003c0588327081e019431f89f30aaa27a40c58dd106421b142a9862706020bbc26088e116721324017920104de099413891db0b9215142a3846102d6473c02f81a4899327d42ec85a11ad2277a260c3010d421d142b98ca7003207e480c8491912614ea0dbc2570efa0adc60784270fde179c0db8602831f15547f989e880cb019431380b1031e0c9c207800f126a021431f8555109227a2032c18f081e019400783210a4624d40c285530c7e1a140a2c0491a560c9408680191f3605149a9418f8d6a063a20bc3f511e5063e18a834f0162103c1fa88f306be177415683bd031d0fd605382ac831f1d543a985a10d8a1b1c0c7432581de34aa177c4c10a2909c6160827123350196058840f0bba01941778325069a1a147d586270d420d3c55788e1167205d41e4cd6905590c9605882ef0d6a0d7c03285dd0d42003c49a834f02ea13ec09184c907ae0c9436783c90e8a23844758b391116352426385c4879315e401343259bfa009a177c065047624d428180658162019419389e905de212449a42ef8642003c20780b100ca0c9c4f4818b0c4e24d410982318aa618fa109c0490d0a14146ab8d811a81019649a83eb01620c5435a85dd081e0194150834f06be1a8434d807f055a0ef41c192951d3a16840c7c2e704d9019600780b100ca0c542ee80c900c6048c16686b506be0f94350840f04160f5c1a7818f0c7a1a145c8834d04da1b1c3a988f511e623dc61f8c3b16d222f446486f70dea13dc3be81e90c520c4422680df0b62152a0c7c00f01621774064840f011616c40c786e305cd063e0c580b304da0d3432486c70ea6470c18340c9877a0ab2058ca0d019218fc1b0855506c2282c20780b1031e281c00789dd14021a4c3b083a713ee029c47987530d8a1ad46b0418f86c2032431f90ad141a063c10987530d8a1b1c1188a0485cf19b49dd903b03ea4732118c0b1081e4b242e5421394160fd44ee418f819218fc1b090ad14160e9c373818f06c2003c0c580b1019218fc4ee840f0642154c4fe81970bba476c13889f70efe029c47990da831f0d84007818b14160e9c064863f0dce02c42f789dd081e082c19085a102be154c4fe85dd032e093403381cb23b60ddc138826318ea27dc2ea83bf23ca04542b980270a7231ac2d5810711ce238403e839d239e1fec40987cf0fd61ec40c781b904261e8a08ac5d90a2a137c1e4869e8163103c00783210462) (ReplayFast.packedGroup 6 0x8ae1c587d0839714840e5823718ea2c3467f88f511e623ec3fd8c3f173620543c381150e6617342aa84ad0222278c51f89fb04160a041bc9081235a0bac7408d310f660aca0e5c5210b4624ac8d58a2b14d2285c4f481cb04560de439988d1119e236c40a8b390f0e0dbc8d683df0236159c2e984ed1b3508de5158a1707e608ae53486591479085622f822a839728ac53983ad142d06c623f8602822f0cac85741158ad20f42070c32915420f42058c18b10fd02362d18cbe810b11743708671277635c493b40778cd60852032c57d1869007e11e840f001e045416280b1010a019419085dd069e092c136826f0caa220c1bb801f0c6e0234836850f0a12009c1a686430bc60c5415680a711422cb440283a7059a0f940d880e1102e206440d8899106e21744768c0f0a2e0c6408b80770da6072a08bc51d022e08dc0a585ad00320a5434f84951bf22c4c2b6423784aa10741448e5a822f046408b856508621d2c357828a81c30c5415680a711422cb440283e5091a457c08c824103961a7c36984a1083a101c3dc825501c2396a0d8c51f02362fc2046c8830caa0b1436e86db214e16cc135854b1df241540d889690e1208da00fc8830ec2062c12582c50cfe3584046923d04a61b74853803904d6152c3af801f089109be04285dd04de02c2138c3c30da607a444f408d8cfe0232137c3eb069e08bc18a424b858a19cc12582658fba12dc6d68c76849719cc16288831e06094c8b790a716c508f60078115010a0c540588321007a0fac2ee822f069d08ee0538e6c845f0ab49d88026828b1a2c347913f00d206140a24115810a0454149417f82fe0c9208ac085069e103c0648065022a08bc3428bd70c4e08c62be8026845f021420784c90191045606480850162103c19c834f06be0c5413686c70229086e0248bc11a5507d62a7834c83973494312862303d215d2072c60b0436113a064c085069e0d7c0588315059a0f94032840f0bba03242db80e50d8a1b1c36786cd04da072c31b86a3055a0ef4053838321a640bc479929502b2239a0d0c4450c6a07d40d04213877a1bc20e5c66d03961a7c34a877f088a092a0e5c60d0832072c3bf8fae839714f43bf83e081cb1774042834f062a105c04280e5016106f67cb8751006a1d4a0d0c039270e47320b5c7ef11020ac403b812580f616ba072cacb055903260078085062a17741f580b101ca05d40644115a2b60ab2064c35f069a0fac27d834f07ca0454092858b02d60a2c1c986ab01924a520b5c35f07d60d3c20b816a831f1b3c4b8416b9f2e35244b88750824b04542e28bc51112221c36786cd16d22ce446487451a920c5a08acd4f0b1a0a8a072c3eb069e03941ca8d4f024a23844098d03055903961f5834f06be0f941eb80e50b7a16a42d384c70d9e0f0c18386a90d561142072c3eb06be0d3c1eb85c305de1d2427288e10d9e1b3459c8d49098d02363c48ce7019a0a42042c0b1064e277c2078085022a02341f4405d80ba022411e408d81ca02c4207832713ea0ef4042808d06ee0194007816b13d2063c3a98d690d8a168419c830105ce15142a3824708c203bc8e782bb037a3f5c7d78012831f02c4193816b13d2003c0c59317011a27cc1c3840f010a0ddc105832111ea23cc44c8b6906720c0431f82470cbe0aec0fc83fb053a4b2480c863712b61a8c2b9853b083e111c25183c882d7103c0d08084822b0ce431f408581620c9c08a8dd1081e02c4193800f02d6072c0348213010a035c0c7421381620c9c20781150425072e20780b1064e04540e582138c4e15442a989e90c7e1a1410941cb81620c9c207816b0e32110c31f853b0aaa3ebc4f4416b881e02c41938115011a0ddc032800f06420b0434781cb0c7e09cc0de85530c4e1754066855502d6062c4f4416b880a0fec14a83d502d63fbc1ad4115881e02c4193808d06ee0c8400782c51e5627a411780e5881e02341bb8321001e0b147958230811b02c419389f501ca0454046823b046239da11dc0b1064e02344f4840f03430ce411d408d881e02c419389f5001e019408a86c5011a3c0c73b8301088a091a046c0b1064e103c132868b0c7e15544f480e5022a103c13286730d16003c16281a10d8a0194190818b20da3cac43f8b9300d2098c34f8df9011a14ec2e3854484cb068431b811501620c9c487840f13ea4c5c73b86cf0d9a19e431f83a30b6e27cc351874711ce238459c881318ea277c1de8d031ad205660ac8431109a046c2b384ed106d091e01c91dc8343045420780b1064e27d40d0867f0cda39da0d0c0e5022a02c4193840f13ea01943c48ce7019a068473b90330efe063e0c7863e83430394032840f022a1b1400782c50e3a1d8411841158e62039420780b1064e09bc08a89e90aaa18fc19c87191ba1045613780e5081e02c419389f3048e045431f8e8b04c90456058832701ca27cc123826f262e119c08a803910920682123c27113e90456007818b00ca17642788d110d4618dc0cb8e890a7a019c066824702290686058832713ea27cc0d082718ae62c5c4ef41a181ca02c419389f513e6119c007818b04de4c5c0d08067032e18dc35187471a2223842788b3916e217620d0c2750116243c0348515049a176463a89df0b42009c1de8d69162e4a542c1858111e6098440a87e31a060db40d085651981))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc3348a891522282c39982cd0672234446b88cf0f52276485a807917562ec45b98b2b111a10cc64380c100090bb64fa926b00e627cc176801f02fe3bb44ef42ed93d606964f9807313de08c455d407385da01cc0d2822f82820f420d2c07305da0fac18c81f505da0c54039834f07d60a4c0d2822f06c1069636f82430559017634e81a500b90bb60398d3f00e60bb4290801f06520bf44f2432980e60bb4290801f1cea0bf636f826885db01cc17689e5149e295c7168a510c821ccc46880a70ced0bb6039917500e639d417e855114e615444958a71230208844e78339007629ac8bc85e3059a0bb400d42fd80e639d417e855114d6178c3208551125629c45a087330442234446b88cf139e2da44528b3915a21b7c2378c6517ca45e462f880a85fb01cc73a8551067229c40c6c92b0442273a039c18d062a01cc190801f054608de3b0818b209a19ba039c18d03ae0bf413685e306320c541a783e500e60d342658643046e0f4426f82cd06c207dc01383f10afa20ea11bc31904da178c18a876109ca14541f8888326ce0e9c1bb8329100a08dc05c82eb0fee172c3d442379fde25ec06f830b06c101ce27d823700e5137e18a834f07a2126c17682eb081a1fdc29287a885db14cc2949144846f063417e826d03ae0c642e5864507e2178c26f407389f614440c682fd03ae09b42f18319062a0d3c281841f0a4e14d429888730f52228447087f716ba0bb41e881b307e2453411b80728a0713ec17e818d03ae09b42f18319062a0d3c28a83f10a06069484145158bc606cc7578713112a14a43d44503893613fe3b1802689f7063418a84e5859e0ab20d2c2c506ba069226fc319062a0d3c3d488e10fee137c24d87470bee0ba226fd0830d42019401344c1872a1644060840c86470e4c0da8c94831b0bf40c68a4f14a2279419184938eb2007c232c96304d10c8e32084c114ad0b061ca8b6d026a13d20c6c3231e0a0c8c53d8a7d05fa29d4497818d0a220b0431e8fcf009243d4249845508ca00dc51683f3100a25745018779095b14a400d43f387e629ea160ca7b05821ccc245c8d107e7029c50c432385fa063419193072652122c3998759003e09a43b083f2891723441adc0a70bbd0c8e0c682fd0a220d6c256863d1f9e190432d804921ea257454289330916124c22a8a050ff6107c2328037145e1e4c19185f70be214a430044ad85fa06341ad82c1095a132639984c791a212fe0538a22895b0b0417e873311a2235c4678b9b17562da429788a516722b445ff846f18ca088424585e319ca17445f2834904c2202c3eb8543191207ac4398cf3089a43d49cf448b8a22274c345804921ea25742498455140a119442f8037145d0d6e54185e30c820b0439988d106b6104e2e5887286b70b3c51042c18eb209a48b890f50df2259444142718bc624fc4ec90b506b5097e2888d6b0bc2173c01c418da4d627ac4fa82fd058227b44f9890f0826007c4ee873304e223444678b9b16d2339459c80270afa145c7b28f8704be063465582e304c1063648789f313c206343cc441393da0b048f389f513d6243c4f9802703ee12b44f084bf0afa1ccc46288d111ae233c3578b69114a2ce45f288dd1956202a17ec41306320c540eb8e2d0996131c00f81a103ae38b42638361059a0d341f881b305fa1c9c2948e1d1c2d0bf60eb8e2d069a0b341f881b3099219741a782310bca179c1a782cd091606cc17e8e31113a2d3449c82ac85fb1ab438182fc89931e9470b44c7869a0d3c1f2865707e225fc013865d1cde15f441d83d0891706cc357839319b9104e20989e5149e295c2458e2d14721964260c7330973234425bc0a71425104e25b848b0aa638b40d08a47147e247c4e482218cb606cc11088d117562da45d8852f08de31946d88c8704c21b5c20941a18db219cc0d04219840a08644e1448b8eb2007c2458268896f154c257ce2d13c5122e3b082c5068a122c29544ad868e00f2251c6450cba09b4716834c835706ac10f4495800e34fa246c5e70bf9122e0c183cd080511fe1a991c688a3003431642078532081c4d941a39eaa15fa0bfc0f1156605fc0d188e2888f155451f44458cf2379a0b1c34702c5105e19c8a3e87f7294c2a9833914850a4614884e087e7062c827866e87d337bc2a48872867f0cfc9bd43e3959a13fa1f0d179065646021d2c0cb05f10c0e28c8302805b00b4014802b1eee243a1d1ca2b14d619ec8488327140200ec4e7435b932e1eda0cec2cf06f206745f04335a1fa286c4f6870b0ea609f48d64329976249cc4394327866a1efa192cb3915a20c6c6808b8b11ba3c9487d8309083a079c310861f0c3a122c182431b96722b4446e83179de21c2a177cc75003e399a160cf9f13d50af63358168857701244a242b1a252281c4ea905d14fd0a8e22981f707e10a7646e855f1e5218b214ac1f7138909be13782950dca00e214ac26f202a2e7a137c45d1dfe09ba148c63d02d206ea144c3e316120f7a140c44d0b42152a13fc6791a0d093e257824e845710c41fe828b0fa210ac626408f955623445d88bab07fa09fc316808f04563d42137c0391589093e12786fc84d727240fb89fa84ab0c24439889b2726082c0e2425389da063a125cf111485034e16880d2847b0464914409b859e182c38387e701360b2211bc44d12e9) (q (ReplayFast.packedGroup 6 0x45320dbc3d7121e27cc30b873318e223442c0858316d21d1c0db821d8e66233c5688b3911a22eac145876f0fa60b541de8c5b1de217d40f6411f818e0b141eb8673018227744fa89eb121e27cc35086ad18ee1b642788f0313d2047c2d1821d0cb211144f1421d8e662db446788d91672222c6b485c5025e1942063c0c113ba27d44f5890f13e6001429189c10cb60fbc46888d7119e2da445e8b39018e1a8c55d821d0e8e04dc138917f19b22e242dd884e84e327cc55d89c107de23445b486a30e8e04dc48789f5043a233c59c8f9715a2235c45e88151756196c02c85b70b163c346a48211083a1dbc41e825b1642342202cc1370d4609c439485e71e7a08843de87e5103e21dc2c98059048a0e5c1de80911b71031e063802682cb0ef479e8316818f27ac4e083ef119e2ce432d80c113ea185c06389e1154a09fc46e8301048e09d438540c793d627041f788d116d2196c06089dd13ea243c4f983d7018e31c43a385810b0605940dbce8f13bd059614b876e818f27ac4e083ef0cb603044ee89f513e6001435786ad018e2db41eb890f13e605941c389de82cb0a5c32840c79382277448789f30a461d0c2c182c90f5e031c14b8c8a818327d44f589f3000a148c06086a315762aac46888d7119e2eac5b488bd16721d1c14e830321ce27cc35187470ca6243c4ef8f1d036e0594786873d0ea906de4ef8f1d13e60e141eb820b026e1a8c487884f0dfe1a740db89e28607243c4f982ab8cea277a14ec9f5018200144f589c10a4627cc4878027043b2aec3518aab11a22da43a38137119e2ce432986090cea4ae42c0821d0ede098479488dd07f9087655588d716e622f44688bab0ca6096c15586030dfe087423a899a818327ac4f780c10cb64d8c4e040c193de4d8c0608dfe84ff1ccc4678b3913d2351c46c888b13e6047c2d1808d16b22db49ab80f507b63a42060c0c10e66233c0138b3913c227d430b88dd0602267c00c82750e160eb44ef40c193de27ac2f689c10cb637fc4f789f3018231c42b980371e6109c609b85fd0962096c266416b857e0062060c9ef0ec21a8436c8f3100e71444338871a800b01cc002848f000a0c6406083eb0a9e0d340b58e01003d05ae002807301820c641f5854f069a05ac19c84ee82d7001414981d7069e01cc1af86a301820c641f585870e8a238459c88e9117a239c4318899062a0f94138816b06c20b346a4831282d700141a781d7062a01cc1af86a301820c641f585870e8a239c138854f069a0a740b58aed07e105ae3fd88990366123413f40c1818205ac00f8005062a07ae229877682d7001400f807303f6118a060c0730522001414981d7069e01cc1af86a306320c541f2816b105a22e447981eb07a2126c5648c9511ce06b40da889910c6030417ecf29233e0882060c59905fa164406084c10a6e0b4c212847c85fb0ec4145874d08560c0a0f5c16b11e622e440280050526075c1a7807306be1a8c18c831507ca07ac473889910c609c417e8361059a3cf4189cf9709820884145874d0b1e10ac28d8303817e14da17ec00503ae01cc1af834f0d462c14268429d869e1a8c18a80c109a109fe0d98e31190e1b5a138c393036a2de2110c431031e2edc6a141eb8c560d3a0b5c005069e0fd418a400580e605ac0028d0c831b145c1f4400580e605ac002935082d705ac0029175000a39d40c682211a7d06360f580051cea34fc2a88339031907ae35e800580e60014686800502d7293c4f2807314a605ac00f865704d105ae52b89e509722aaa090c4330932028c2d68570800b01cc002812114f641d43ac816b037636345b641a58e5e0a2c5f28bb724ca1f4c2f58ccb03d505ae53b8a7b14ba15f45b684ef0cbe105a090c073000a16dc0b581bb1ba21d6439988d111ae233c5cd8bab114a2ce45ff8121034a3b8c9258a36834b2da42378a31151629fc67285e317ca1daa090c1bb1ba21d6439988d117562ffc4678b3911ae22942978ae715122a4454181210f4e2cd43a985e31e4a2f941d983b70eca023c14e820b04e105ae039800502d6069413f84ef05db0ce4270427f8eb21ccc4688b6904fe3b8c3fc8aba84ff28c4127c3d3004d0696002816b0eb2185c039893f0cd22a245488a350e6623444678bab176214bc59c8ad106623ca40d28a0b21360b346488c891716391c1fe807d04c21f5c44681ec834b09bc994416b800a0694064c01f0cae3622002c16b1e0a05ac00282ed00e609fc23280c882d701cc00281bb05da0f5c2db846705fa1ccc13f88d111ae233c4978a7b14ee29f453a8b69117a229459c80a718ca232479d9203167a0a2c3a8815f104a01ec1e38313006a4a2431486fd0abe07940b5407b80f63b5412742fd85da007c0bf826884ff06ec1eb873311a20484115c0a7252104860dd873311a22eac5ff88cf1672235c4528bb115ce2a245488a83166a1d4c97c87510bc60484030815f09b208ac1818e49101d001600282ed00e609fc06481fb04d109fe039800509c20bb439988d106b64ca2002c2ed00e6119c110800514f629dc53e827f14064a9426082fd0e66105c27742fd94f624bc46888cf16d22ce456888c91e763e5c644828b2512063c3a885ab004d09fe23386171d950886190801f04fe09a2002c2ed00e6009c28b826f000a15f455d893707f608844ea400588ce) (ReplayFast.packedGroup 6 0x1b9c3348a71011a1b140db8ba11bd503e600186e700b204cc270873311a2072c0538a1901f2082c00186e7026613840e581ed00b21ccc4688b691192353405388cf15a22ce446b88bd17563b8c35189a305161fbc15b86f7031e322450781fb13ed03e60e580030dce04cc2708059000a071407c8ee303b903e600186e70266071427081cb03da016439988d116d223246a688cf15a22ce4304892f13a20984180904b01f2280c95281e11e7a0ff20f6c6a90b0231c20eec73311a22da44648d4d119e2b4459c88d7117a2eac30485b70a461a8c55d819b1346160414582610fde048415b86f70602412c0c780f91912270a090c3a10e6623445d589a3119e2ce446b8b7310e206cc48e827b1c221c9c39486a702420ff20e5c0030dce04cc2708733119e2b4459c80590396077451a81ed07662e2470791c083db195c50541dd80061b9c09984e10e66072c46781fb03ab282c79b8a208397000c0dbc6e7210d03e64cf80f88337194c0cd4133826605a633c81688363182c439413388ce16dc00186e700b20014291836b00f204cc50c819b8e6623445b488c91a9a235c45e8bab0c123b8c3518abb134616041a4828b05921fcc42c883d09fa34246a186ff0366141a099c00306d61ccc4678b3911ae2dcc304846714f6276485a81331e520abc46e841d044e1e3c023413394f6000c1b5873311a22eac02c89d9216a233c59c8871102a2ec43738079000a066c39d8e3116ca1c9c39485e70bca107c21980b9026615042b98faf049a0e640db881d094e1eec48c419b927e1a943cb82cd04de282a0beca2b14020ecc365415d96720ecc5c4875317160574244413b87660fb208fc8d116d2432a019c3bd18b62e2c2fa862e805b1ccc46880a71439000e0138003005a29dc0d08a691c5a111a016c003005a05f4545402d80060164019802d0e66196408f813b067228f451285790cae2d7493a89fa827700b439982910342000a08fc02d0e66196431e80330006001408f82ed058a38b451e805d1bfa0d7411f8fa90d8a13ac2308c7905ca16d208fc73303420a42016c03300060164002852311a2029c0168a1d03424d8c71681ca818f289442f89fa805b00cc02c8003005a031c5368445266d031e1628673005a23445b48e2d00ba34a4865405d8d420992016c8d116d200b432c8291006e1d142b9827111f900b64688b6908de353446780a717622eac0168a1d16720b143b080370e8a1d1c2c0837705160c0402e85a10b5616b42a384310f0209d400c405d858a19cc65f87550d8a0e9c7818c7903aa4a4c0fc878a806f19cc35086d91e0500ce0018033146a2a2401b865903d900de339803680672a2400185ed141600140198a711bd601745444033951200cc7f08a890ce609c49c38490806f00dc2d0823e806f1ccc4678b39197e2e243628907141500ce33990831e06291c36286590e662494510400380b2000c53b813b14f627443468a188007016400185891522276c3468a2280070164002811f0066066c001402f806e031c7d7802f058634548b787811629000e30b85230e66234405389c518e2160c39988d11756268c2c08b6908de0d243f987d704c20a2c56388cf15a22ce446b8b7310e22ec40d9891d000609ec39386a719122fb421880a30b563cfc65f4033823e016454485a513b242d439d873303621ca42f385e511a210cc5b281ef0066169439988cf1672234440a89d907ae07740db41ef884e07b67168a4683bb0dfc51041b7826624fc1a482610fd6208c22583990146262c1ba87530506091208fc059000a148c08f81b703361ab435786170e6623444678b9b17562da45d88871014e2ce46a6802d051609843dd81dd071a1b2c46e83b5086216ac65f84d7138a06cc61682e907521cac2b841dd8d5e1ab439988d116d235341a487f30fae233c5688b3911ae2dcc5d889c7000608140ee41b7823e0164019c0331469047e02c8617000a148c1eb819b0e66047c46888d7119e2eac5d88b7316722b4401681b7014e08644e281dd8d5e1ccc4688b691a9a1ab41a487f3056a0b243eb828b119e2b4459c88d716e62ec40d98003043e20a464481dd0e8610c430585ab0c2106de5058733119e2ce45688c89040a185c85d870a833713bc09dce2d0221047e17f83d700b2185c00285230e66234446b88cf17562da45d88b73167200b408f8d4d0d5e1ab405383490fae1fcc4e28003836609ec15a821f000607ba08fd06b15121a8479880c78ec219c401b85111d3e3eba060c135026e0bc202cc617000a148c4f9890f13d627d406089dd018e082c08f86a3155623445b4874700b20f5c873405983362aec3518aab11a22da43a38137119e2ce47cb8ad111ae22f440a8bab0ca601642aa858b1a920874110825b027634220cdcabb0d462aac4688b690e8e04dc4678b391f2e235c45e86530c1216040cd828b043a2374110419b9576160455588cf16723e5c56888d7117a234443886a30ca6096c12b8ae90dee1c9c39485e51e7a088420e885109da1f5424c939306120c343a78da2823f009c4f780c7041603044f5811f03361964257419b954a27844ee89f5121e27cc30b873311a2233c5b48b3915a245fc5c48753009a16843eb854701be3e641858287033607b208fc0c7041603044ee89f513d6047c0db865900ba278a138caf10e42))) (q (q (ReplayFast.packedGroup 6 0x243208733119e2ce446b88a500c2178c5f28d4707fa1fb4218887b11b61e1c4688bab00aa015c1c581770f3e1acc62a40098c821ccc4678b3911ae229403085e317ca351c21887ad11a22ec45d5852300123f2c61c89008013190439988cf1672235c45280610bc62f946a384310f5a23445d8852300b60024062802280b7190439988cf1672235c45280610bc62f9421887ad083a2b4446c88d10a46016c39591b7086603041d98753014a4702060c1b71415016e1458bab10e60b3416980d314161d342118ab30952113420a40478dce011c320873311a22ec45b48d4f072a28ac5b6815303660302023c6410e6623445b485e3175607744678b3911ae22945cd814d008e28ac1db87b4808f190439988d116d2178c5d581dd119e2ce446b88a5029a029c6a38a0e80030004023810900b61904264419d9a9607a4269417f8d5a055e2c58c7080b7190439988d1014e178c5d58b6903ba000c5ff88cf1672235c452887100b200142918ce517ca05fc6a7814d0592016c2d48d490f5e21543aa83a702ae067410289f703ce2712102c72b236e10ca0f3c34512d6101c24c80270af215b20cec0590c821ccc00188d117562ffc2f18b6903ba233c59c88d7114a05fc6a7814d0b5221cc3aa83a71bb231d20bfc6410e6623440538a16825716342d1851d0ada171424c855507c5042602c89e9008e1904001873311a22eac5ff8b69000204244b389de821327a44fa86410bc61ccc4688bab16d207744678b3911ae22940a68f1713bd011e0008005000627b4023863d1f9e02ce9838095858a05fc1ae86f90902012405981f10211011e0ce8732801b1554023400180b2000c00289f31522000454186410e6623445d58bb1011e1cac7e588d7114a233c59c80610bc62f94568881514e2288478b839d00fa1f043f5800d141642ec62d8db916b2079c04a400d9506190439988cf1672178c46b88a517ca01845388f17073a2344047820b0dce148c17f812b001a06de78a836282571474095408f9506190439988d10bc6366c51040598006023c02c8dd1036306ec399822b11a101660478059000606dc0d886410e6623445d58bff040a083e25f89f4840b190439988d10dce082c0a989e103df029c50741538c821ccc4678b3911ae229403088d119ca178c5d58b6903ba236c3c381ef02a60edc4a4843d051107be32085e317ca01840a6807d07221fcc8d38b6c8363000c0db808f150a06c4517882d13da0e34479919f0dce0cd20dbc02703de27d44a181b70bc6190402c82c50ec2023c00284bf100a048c524896326ce062c0588883141a31d41bb83a71446470418480df03ce3fbc3af80b900d20bac12687fd0fee2b9440987a9181e026e28e809a83df06dc3208059011e000c39988d117562ffc01386410bc61ccc4688bab16d207744678b3911ae22945f281ef1a9a202c2d688110ea907be0e589de83bb1abc3a3825b0bf9072e3208733119e2ce446b88a511a206fc1c38c30837f2da474786410bc62f94672880b09c63d020dbc059037e06dc46841bf800600143998123260d06de04781b18006066c4f6412b97622eac2f18641127e0eac20e88af01a621cc7e5860b035a46a457a408f80062a0c54889f300b2001404786410e66233c59c88d7114a23440138a350bc619045f28061102a2ec44f9811f91ba01f43f5811e811f2a0c32087331522235c452808f15122b9c10788ca811f048c52380270dce2a0c2f186410e66233c59c88d7114a2f940308ad111a22ec45d5812b15ea17fc70884b3011e16b43aa83c11441023e49f83ab083a22bc069808e82571b9c4388bab1506178c320893f035a06dc1ce841d03621f043058057084e12c44398d9b025612a42fd41b7991207dc50541b1836a06b45d58a830bc624fc1d5841d115e182c3598873042a034a091c76104be3f84841408f9f961aca02cc08f0002000c02c84c7260101660018001011e4c04468822b00064c044688fcf014e001402c89c516d2029c5d88bab0366099c5074059a60223445b4846f1f9e2eac5ff88cf1672235c45285b70a4606dc2f18be519ca072c36e8059037e05ac35086b918e22bd43a38123099a06b417081b10591072e5b4846f0296202c6a6802682d71d8436e871b0e3a14240b541b7a6020676468819b814e286a047c08f13bd04ce39988cf16720b8c13083911861023e00089f50006479c7e789ed0e66235c45288cf16722f942e889c111a22eac3ab88db0f0e2b4445e890f1ba24abc4ee808f13c2439c60683ad233e252436a408f800a267c36e8f3100b31d8412f8fe10a22403c12f400180062a0c2f18a91216a27644f9893f1f9e4c0439d88d111ae233c5d58bb1114a2ce4757806117ca0164544800115ce307c59e8bcd132632fc204815f0f6e023c40740599506276485a8eaf096627cc3738a21127e0164712877a8243076c3c5402f8ce200ba07cc2cf169d01661c088008007016400180f9152229f42638aaa81f303e4013411f946a288485b819c81f3000c02c80050a4603e40998121023e29a42aa8445147d047e3518abb155615e408f412186d61ccc30481ed11a22eac5b48d4d119206dc35189a32572066c1308121139d06de39988d91116233c59c88d103da24bc534828b0af2168c0468ff9031e1bac8c9419ba572066a099c0f90006) (ReplayFast.packedGroup 6 0x244415f879c81a3168474640c5869e029c479882d07060b3c1e884c1075a32948cf83df17161b4c1b840c1941e286c19389c481174ca452b403f8c9e19344e440338d6a05aa00ac03f002a00143c88032807f001401986170bde022c06089e914e224ac5398a2b004e00fc52683d311ce23b469f87fb0f0e380409d8a00818300cc0028095006600148198b5f000a00cc8198deb000a00cc81986ef004e022c1aa866710c21d0428980c120061b146fe86a10eea49e2060c5790b46199c873934118e61b145e5408b8116001401980a5883623c471e408b8066022c0028095812e34fa045c0050066199c37787051f520d740c280d71f1e041a019c03304220ab40198211142e00540198211239100ce00a8033045e0014162831907d619fc2a7834d06ba1be44db80490dbe067c104808b028a10fc2864033802a2d0400a8033012a29ac4f48a2b125629c4526803b1402026e2568356812b0054019808f8aa2460401d89e514ae248c528838d13fa0ecc1bd840b04ee18745b64061896e295a019c03314d627a45388a17014e2344399868100b21b7c5004033800a005435a850b0cee388c2a880a714a2234439980591a7e1b7c4fe4015800a00fc18a801504220ab200ac3eb052600541e882ad069e029c4798032802b0a4c1f582ad0cfe1ad43c48175002900fe01f8211000a1ad465685cc80bb37ac538403f807e27a4630913f000900fe01f80050cfe29c471d8d76807f00fc002405b814e234439986810aaa2924520804780b227ea01fc03f0cfe1ad46bb860f19ce1e2422181a70e0a03442e68eb30aed00fe33f887c805f0b3435190d3014e084c11d8373077a239c47982830d9a05648174005808e1b9c004800105260c540eb834f07ca00141e8849b00b50016011800103ae0014017803f055900be3b083f1005e19741a64047800209b40048293062a075c1a783e5008e0d84166805d07a2127c1bd88030c3a17dc3a980e3158d0176000800904da008c00281d70c860d34322812307e1011e01180010012075c1368643069a191418a829307e20ab428886e7069e0f94053838311e6011c1e88761229a420c1a286c50ea21d4c2d083a70286175a004c0010526002402e8001069e0c541e8835f03ae1a8c191849b192a06b456488e1167223b43c388e9117a0bf43f282ad1e520eb412286f080bb00041f2834f03ae0c54149800907a2126c373805b855a011e16780a7075a20b447987551e921d4c401919f104e09f40d981b50be500fe000834f062a029c40280230ce617b41b08db918b6037c0ed85470f1600e480f8ab725250026000829303ae0024247835f05260c541a782ad08c6434c0fd88e11e6e0d82004c0090046000418a81d7004e0ab41a783e5070600fc64a826d036606841f8403f8bc60b3c0538383196a22844798c9511ce23845f28061036a06b444c88371026011c258809a8013008c000831503ae0d3c1f286a306be009c02d81a107e20ab40d980a70aee00fc3ed88f30b061d543a98b8b001216b472f843080b700041a781d7004e1ab4357831504da178c02d8315069e0f94156846b059e15dc47388e1035a20dc409809a80b7075c136834f0d5a1abc1f2858300120ab42f180a7114223cc5f2806109c63d042184047859e319c30584791a25008e0008315008e23cc011404787ea0d3a011c00107d6008c1e88293062a0ab4019cd47069e0f9416780a7194a0eb441c880509ba08d41fb80a10911008e0008023091e00cc277844509c100ce00081d70046123c18a83eb055a0d3c1af90d3014e255c473880511e60fc444c81fb05260d3c21686a306c23c5c78e80328047000400281d70046016c1368293008e0ab4000831503ae0d3c0538805196a239c3fd8afb1272069c1f885ed06c2048462d404783ae38b4251804707e1016e31e86170c8619141a6809507e1016605388050476187462d4015869e029c479875506e60e9c00a83608047000400281d7004609b41498315069e0ab40538805042219cc2f68b2306c2076c62d4047858a19cc02e402385260fac29185e3062a0d3c1f282ad059e029c1c188a111e62f940308f17083a01f421887af0fd6008c3a384d1192a239c4708ea7106e204c8638127236d008e1c182cf0d5e00246a7858d11c210345ec8813024e4692004c6af07f100060008a7b13d6000c53a800914ee122c5584009800a00040048a2d004616dc53e800314ea148c02388d111e61ccc792845f004e0b8c4338556808f00041f989ea8047000453d8a7d000629d44f58a69001228b483a80270af22d745b68b691f9e4b945168a6914f623cc66f8a0321f244d2004c001000629d400280090c7a3f3c04a92e48013000453d8733091627aa000c003000206ec6e8873311a200241158a8280130164001800103761ccc46b88a5119e2ce400885e317ca01848e280050a4637440d89205197e16a41ce808d151213e43a9906b2522082c04783bd08a1000602c8003000200245418a6b13da2a14517838d00463f3c983804711e6337c502912719d22e22023c19b1505008e5418a2f071a29ac5b6832f0816274c1a18a048013000402c8003000a190439988d117562ffc004820f152100263208733119e2ce446b88a511a22da45d585e3001227cc4f489e103ba351c5ef814c80131b9c0238a71146a)) (q (ReplayFast.packedGroup 6 0xa4c2d980591df203bc08f85db0a1e0b143af859e80b316cc0c1876104da0a4c4cf887f0bb60d842cb8dc30e0a0fc2024c033004e0054002805900c62a1454889f5144603cc51b90e7014e234439983270c9a276c524870114b215f40c080ef00923814206406380b200cc0a5802700c6022449f89f3150628d485b82cf015a291c326873311a2233c5d888151bde2ce45f080f9259e4e2c2af819302362302056c08913e6018c02c8a3506f20b3c85b8a83127e00cc0138015000a1c0452b8517020e16cc1ee83df030203bc090864f13b237d402483cf020a02d40b8408980c601640138015000a17bc37390e70112243c4f689e1075a02b44f1864d0e66201c46888db129216045b4878712a2474a056c3ad000a144433e870113ca15f47b2911111da1b143c386b51e5a0f72044c06300b200cc0a58027002a00142f78089133e029c4168b0d008e24cc5178a050d961fec09d4047814e234402387328113439c2db86e708ce022405388f3105a0cd45174089814e23cc167938b0abe0e7443585570afa3d9420688e711d600a4072406380b200cc01380151442277c48b8a0f00c605ac3998b9b133e2c34365406381ae277a02cc03301120054002876100b22a144fa80d11492154c52c80b10b6603bc4cf8197015e152c506806308922fbc38285d5027a276a02cc033002a01644ef80ad13ca034493540ad93da060c3b080050e02278c3268733119e16cc4cf8ad110fe176c4ee8597255e1c144e04059806600540138005018a02b402c8a5701a24ca202cc05901a3060c3b080d0815b060c3b085230e02038c54185b310fe176c2cb8faf05861c1405683770f02151a056c97f015a2762071c0a711a21ccc31e83830e020b3c0c187610b66176c2b9840d0172051a062c1830ec203142ef80d18a222c2a062ca211436060c3b080050e0205ac39985b311a2176c5b485731f5e048c3a44033804e00542db800501a20d3c1f28315052609b415682cf014e0e0c41688f300660e7c1e880c5075a20e446e8ca5063208d4401901d07ba3d6c05c81a7025a0a8441382610d6a3fcc139858104821532019c005002a0c54071834f014e2014167826d0526047c33f8032823f0fc44bf8dc31cde0d82071c26d052616dc33e8701063200cc06240d1804e005400280e301a22a4408f89f2815b0b3c49f8e6f14164abc4028bb1102a37bc66d82eb1a0606a408d80ad1d01047e5418a470c9a288439988d1119e2ec440a8b392716157c0a2811f146905165418a470c9a1ccc4678ad1144200cc33f897f13b24abc77540d181c603442b98015000a05144fa89ed13be278c3268c710e66201c35088cf13c22b443b086dd0aa635844f289c11f5e4abc23b89dd0b8e37d20a2c0e301a215cc0a28a85144629241c1864d16d9051607180d10ae60054002814521ce2db431e816b0aee069c54a805882d7286c3268a10828b15cc0028145059e0e0c2068b6d017218f40a3914112f6011e3268046828f1d842cb8faf0a7e244416187251aba171c5c741458ae6286c50885df0c9a3ebc5b6812385860ddc3b0818b23363cac20089c5068e0e9c63a817881c70014068857301c62a444fa81231445038e00a80050e0219f4068802701c624fc4f98a831442295c167851701a628d485b8379020e0f7c1ee81730542048432789d921ea012422c84550c0a00642cf8147057607c40e082388243145c167873309ea234446780bf1b3637bc59c85eb08fa174a071c015000a1c040688573004e04844f689df13ca145c07190e713c244345b6911111ce193c30c88371382257463a4121800a0484091c577034e1cfa072c0a711e64e2c20e88690f720e0c1678afd0aae3c2c3b185eb01c9048600280d301ad03460688027000a17bc37381210246243c4fa89f313da277c4f189e10c9a0eb4399880711a2236c4a48581024f2da43c389511f21048e0688123150a2a445118a49014e19342794123824203440138123127e2a0c51a8a21216e291c167864d0e662344467881516724bb411e855f271620e42b3811b07d21072091c12101a2005409185df00b3450405388d10e661934327805904d5048e8738027002a001429e80b9021231d458682eb081a1fdc5a68b39102633fc2b1856120ce1cb450d8917141e1c5c4fb41098a76110c744853d1bea16c45f781088243034400a80050ec2048c4f181212339048e0688015000a048c52381270287154c52b41278ec20482091c01501a2001409185df014e2344399863d0065048e3b08005024314f429d8e890fbe2fbc221810989421ad436e869f1fae4312071c00501a719f401940d1802a00143808511004e034c07189f513e6277c4f289e121ce15f41d68c9701a23e12071c005002a034c380802701c62a145488a2301e6296451b90e7014e15f43b18807100a186c327863113b6257450640e3800a0054069802701ae038c16787010cfa14445418a35216e295c1bc8517020e46b41ef82a102e6176435a86dd092d041e417882b173620dc59c87330c323292071c015004e001406980d7059e1c0487380a711a223cc39980e30b4220e43a88a2f144e18643b140e38cfa14442ec81871222076497386bf00d1035e00287011442286c48b8a13141e439c2be851716da0d5c32789f712ba2712069c5110ec22bc42eb81890072) (ReplayFast.packedGroup 6 0x11e001826d00060a4c011801f062a021c013402f8d5213dc1ec40238046011c002800305260c5423182ad069e029c402866d1a4e0d8411d8b5118b5008e00183e5069e00141af800906d6008c1498047062a138457683610b6e075c01782ac808f008c001800505260d7c13686c7062a0d3c23182ad0476258c1b04023800a000c23180030046011c18a8d2706c20a4c1a7811f0559011e001800d852600141af826d0d8e0c541a782ad014e08ec47983f70ea1000e09e800501f6422400280fb151200340238003057a291c32f8733119e2a4469381d4828f0f047a040fb81f604f6190801f001a011c18081a2824b047c5084123859a1ccc16088d1119e2da45d88b3915a22324015813c81f7048c0068003008e009c15e80fb121e27d44f1865f05561cca07dc00d008e000c15e8027024603ec092812d9492197c2644125800a00340238003057a049409687710e6623444678b6917622ce456888c91a9a00ac996813d9f2e3224083412d867204b40a5813c828b15f428b87330c1223444678b4516d22ce4568806d01ca051209ec2cd027a28442be84c10cbe051a0a5c23b06e61b142d082e6828f1ccc0f6860916da233c1c1839316722b4448b828b028b3e5c6448430827b248c5098a390cea31ba096c33926590496023800d000600148198301032e091c1268275024a1dc403c89f718ea245c39982c1119e041c59c8ad11e79049615c835d0cda07e497a4123800a03ec5458005140e27bc090c11f143903ee0068047000603e66939226808f003407c801f008e29c46f5800314e240cc71140f9808e29c46f58e010019034e69487450afa2932023c0470422034c07c89e9001a000c04b8c6081f3003400180470422001400880f90e66025c3b840f9801a000c46888cf16d22ec459c8ad1024600ac04b80f901f63e5c6448121142d048e0068e010b99011e006804703f6007a023c00d008e27a419c8c60824323246a781059e1a10c4741828a808f00340018d27000a004419c81050e66011c32f89fb0b9a047e16680a7077a399a082c00d11a2029c08241078c1207b445341058672173207dca010f8e27ea07cc005008f4cdc536400d800a011c844804714420034002804715122a0c4b1801f03a6282a079c5f90ad6046c2254047801a011c00f80af83ee39bc078897f175a3d546ec402b805200ac5f6891280f7209403d405b967a191c3638cbf02be2ac44688b691192233c59c88d7114a22f45d88f3b18ca016c16683c316361d9405781e524c9016e489805b01cb232479d8c650515016e0af8825110204941e3404780b6011c4fa80050af61ccc06bc90f13be027e33a802680b7011c006805b018a234446b88cf16d22ec405388bd16e6229459c8ad111922c7450d89c50c8e009c6a681ed0516035c63a89f703ca2b5404f8a2302b6157c0f0843081af191c0f6828b104a16dc1eb82ff144601ee32386c7167a32fc2d683c717a6078c03d878308e218a2062c94f1562274a02dc001008e00341058027018a035c50d80a711a21ccc96e871900b5035e63a83d70c8e2ac40f682c111a2235c4678b691762029c45e8b3911922c744fb8a23015f191c3638f97015d03160008047001a031450d80a711a21ccc33192dc818b2ac446880a704160a5202dc35d0316016a023c00513de035c002800d008e124c4f74047800a2a2c002800d0002258c4f78a7f018a1c640238a1c818b00141ae818b0496016e34281ff0435003600680c51416016c4f9826913b20014541879b11ae229454482cd119e2b440f2830d01be0ccc0088ae7197e0a04314400d80b60f5c062840f000a0844008800d13d224ac7018a6b14da19ec50089cf1f6e32fc3cd8b3d059a06bc0af88d7119e0f0c16088a5167218a4932859b03da1d92006c40f000a003473b857b13da27bc65f906f167a235c07288ce801b103c00680f3140a274c166894f0cc2078416088cf035e2ce46a48f0d11aa1aa40ab40f3881e0014199879b0d8e2cf446b88cf197e039645e88a51672169c2d486c70aaa16fc5e98259083a203c0f280e3908a080a006c40f000a29fc50389d50f36193c16681e515aa235c46781af078a0f0c5b988a51672499420e876d0f1e003411240d794fe28744ea864f0d19031602d8211018a034e13489de818b0014008805b21fe483c7638b3c80b7058c02d40af85161df40de86fc80b70014008801f015e016c85d80b5950602c659e8a88815f007c056c00513da27744f780fb13bd016e002801100b6380c50b823b1401016e0028011003e00042a88555015a1c6402d8a10815b45e433b89470475029650c8dc1142d01862aa8a70800b001400f8061014a0c541518005003e0c8411b40a580c2001400f8321046e1ac2044c3870b061d22043c3eb069e0bfc1eb82ad04863b0c053820b077e0f04479833b013a0ff44064061800a007c1908df5156613ac2da816f1bad00ce5b489671e2e053200acb691eca01844f24005800a00cc00a866710c2022404382468113199c430801908f60292031c8b10ea101663508c70809303440694033804e0054373803300920d3c1f28315052609b415682cf014e0e0c402882d11e601641e88ca5075a200c36983dd1eb60b8c3f682b3133e12aa02cc049055a0c540198015000a03440c18761069e029c40282cf04da)))) (q (q (ReplayFast.packedGroup 6 0xd3c006931100861b141d382ad01fe1d4a000c00d00060324000800d000a27bc007865f13c6198419c89c0801f0014399800113ea27bc06b89f28003003c5488005001e2a2400680010cc2197c4ec8339148d000600780151416000c51a83b3001a008c52b875900021ccc4678b390ea61b147779328802b003c0028a89001a00a400a8a908053198432f89d915da291a00ac00f00061d640008733119e2ce400a4023801e008c50582cd00061d640028a89000200348198a470cbe1ccc46d8787119e2b444688815176228d42f786171442430c5f483791cfe2f840c8836c8047003c001875900020014544800d2066291c32f8733119e2ce45488015800628d400680051442421c4a68ca4801f008c00a800e804700340018759012e000200ac02b004600540018759000200340148b0d0cbe025415e89fb1422029c177402b800a00ac5454023804600340018759000240cc007c015001e0014016ca8b128629245068a230cbe1a42011c0030eb200040069033004500ae00a800f071a000c3ac80010bde003430b8005126e44a450386cb059a006c1bd87fb187e3d441068c070142011a011c01500061d6401180290cbe04944fd4029802a31d40018b0d001e0e343ac873309ea2e6c01486ca804700140908a06802b00b40018759001e0e34013802b00461ccc00a88d0805b00ac00680051c02092a015c0030eb200040069033005a04b4015402d80061d64000800d2066009c002802b005a1dc432f931100861b141d3875301fe2842016c00f071a000c3ac873316da234446788db0b062da45d88b390f0e2324179919f1e52041a015c0030eb200040069033000a00ac32b87708057001400187590059008e330802b0046276a015c6570019008e0028614801f000c00680051462003c330865f138e0ce4512400f80061d6439981ef11a1003600680050006008c00780010bde00ac54889f5150a2a2c4a18a37141a191c7e1838d059a234446b88cf11b6053c5b6882905822da445e88a515a21e1c4648ac7075e1aa402782c9051634943e68431037207944558cca8057000c011800f005616dc05680b500f201ec02d807b00f2008c001800f016a02b400085ef005616dc01a893314a2281489382cd10be006c3fd8c3f017e04ec603804782ba20aa01ac38d0006003c36386471f86014459e8047197e2db446888d707660ed42c7859116d22ec445e88a512260b24145859b158e1f3401a8623199602ec595405b8006003c0028a2f13f2395451386470476051402d407b80f2008c001800f016a02b40028a7f126e28c4529809b140d01e603d85230046000c00780b5015a000401585b700f2011c4998a0510be006c5cd80b90e663b4c96e4047871a000c00786471f86014459e8b6d11a2235c46788db07662da44528b390f0e244c02386a9158d01ee0118003001e02d40568001000a24dc15880fb0e322e6c977873280f3008c001800f016a02b40028a2f146227e43238123004d008e002800300462a444fa8a85151628dc2638fc2809f4bc40a881310515008e0118a8300060d2c002804e804700ac00186b100460bfc03c80050006243c2bd89ed13c227bc73b89e50e66014459e83b511a2235c4678b69117a229459c8f3b1956069203cc0230056000c04380c7018a234446b88cf11b62e6c5b488bd16721e1c4648079126628bc52889d30d960e348cf8f3b01ca0abc330872f031e2edc37e407991a22da446488db0f0e233c59c88d7114a22f45d882ff0b6e1b1c3238b3d00f20e345ae8ac705e612d4023872f19562edc5f28ccb011d01e6002800311a22da446488cf1672235c4528b73117a01e417f85b71236271c5138c6501ca01ec01340c783ee00aa047c6991655021e015800514fe021c0fb879a810f00140018a310046294c4688b69049d013e54490b71679011e1c6919f1e521b1c3238133008e13341578484808f04cc26682c10e520b4427c8be50c59008e0018759010e000c3ac8001000a1c64011402b800a000c008802b069e0f9418a83d109360d7c13686c7008e0d8424f83570036312c05c852d0ae614f418c4047800a004401582ff069e000c1e8831507ee013c156402b800a00440018521008e02b405a80c7005624ac1d18b9b02f900ae00280110006148402380b5018e023c01540b58006001484d80b4818f031c015c0050022000c2908047015a0ac406288d1119e2e6c5b48bb116722324015915902fa353c2d481051f2e3ca44fc40c7800a00440018521008e02b400087190006011c00280110a424bbc39988d117622e6c015817d0aaa031a07dc003000a44a43658a30808f03ec0018521000a004404390770006148400280470af639dc09e4047800a42a407e80030a42001439988d111ae2e6c5b488bd20b6047c46486a9008e24ac5158e03149a332c65f84cf0ed5011e39988d116d2011c09ece9b197d011e0018005008e3952043c001000600146fa85a1010e04f457387a6810f37d455984eb0f2a2fbc0108086827b000400280031d1615cc7d5863d197e2db472a838d1ced047e001800514da28c47ac8a5281f7000c29080050022337c011d2ef0e66233c59c8022808f3d644a34023800a000c6fa85a106b1000e00280470046007c001896308c5011e02380050046007c001865708c5021e00282cb1bc5) (q (ReplayFast.packedGroup 6 0x19040028733231605ec46888d7119e25244528b391e6a053200fc02900122a0c5108a9114f6007c52b8a0b0bc619042db82d50e66234446788730a2e00aa011c029008616dc0118a7514fa28644978a0300ae23444678b3915a20034015405780021ccc003930680570ef416a8b3915a200ac6b44023805200240118a8514b2288c50685e30c820b54399841311a1008e014800900460004003914080573bc45c5802a8047015c320873311a22eac5ff802280b727f486082d51e7a213202bc0290012014e00080070bbd010e000802900121252015cf3d0ec900a60158a7b150619042f1800914ae2a44510893f00521ccc46888d7119e2eac4528b3927162f940218a35216e014c7e48425004e145c0a38bb903a221ca029c00314f62a0c3208733119e2ce459e85e311ae22945f2938b11b61e1c4688b451756295c49f8f8b004e145c0a382e3177221cc21887ab11520b7423e86b3084a015c2588ce08087000453d8a830c821ccc4678b39152200d45738b350ea6076c1d3918e8057000401480090056010c53a8a7d145a286449790b9149e013c1548fce809f2cf4399880711a2236c4a4858f024d010e015800900862a1452c8a23146e19041188806808700ac0148009008624cc50d8a2f21fa294402381bb1f9e2574983404786fa1ccc40388d1119e236c4a4858f16d22ce43c38e8f107232948cf896f07b9010e320873311a22eac5ff80230056178c320873311ae22944678b390ba223445d58b6903ba2ffc6728a0f0266009a015c001005216dc023802b14ea29f450c892f0e66235c46788a516724e2c01a8a77240619d459e8751074e0f0425d918e805700a4023802b1436010c542404783763f3c983890301a21d6a021c9330e6600d404f8a7e806b000419e82368057000419e80290b6e0024320873311a22eac5ff803514b2288c01586a3046e2a2a015c5e30c821ccc4688bab22e631c42be802a806b190439988d117562ffc014802300020cf411b92908057190439988d11756178c5b481dd119e31c43a38fc9070e231c212826103fa0b6a014c00920ee00248df8009168200ac7e7930111a22eac5ff8009005219da015c009007600ac0dd86df260d00ae0048b41001246fc00486770e6623445d58bff00530a14011c1cb004d002601480091506288454889d9001e282c85d916080371d84000937f133e006c7aa83cb0b621f7c83d929b0b2a070c831401b80020a9c19e937f231e393403384c525360a6c01c400980523f3c39988d111ae233c5d58b73114a2b445ff803500122a149308a0d144629f44ed872300360f5c16a85e303ca1d5c571819d061a311c43983bb09b61044055876d083a06ac2274009806a00a47e7873311a22eac5ff88cf15a22ce440a8b69001233fc013802b001a008c502919706fa158c6814009806a00a47e7873311a22eac5ff88cf15a22ce40048027008619d40a3800d140a024c16a8acb0b563bc407a404380021cdc94840358052003a015cfcf11a22eac5ff88cf1672235c4528a1b138a28645078ce50ba21d5c0994029800207240044023923628bc0e58a2c80372aec35185730329005639b8000801b051c0e58a0321ba0ef404040098006003400f801b26023f3c46888d7119e23645cd8bab16d221c44528b3911162ffc01180092522286c4fb8a23138a285c50c86e70abe33943ab8d49165e32c42bc85a3101604bc094801480473f3c98088d117562ffc4678ad111ae22945b4802300522a145068a7314ba276c39185e305aa05fc4b38757188e2b8c14584db077100a67e7930111a22eac5ff88cf15a22ce446b88a5005229d44e892af140500a65b48e8f005229ac502809302fe259c78b82d51de2169c453402996d23a3c01989cf255e2802011c0011f9e4c044688bab17fe233c59c88d7114a286c4fb8a23138a285c50c87571a920274405858d16da0ddc1c89061141d007e5418a21152229ec5388a0b2176190439988d1119e2ce456887531e2e020200dc20b0036001400f80010a024c1a00fc00120be201a00dc00d0036007c01380090c7a02cc0dd40098e66233c59c800914fa29a49bb8a0280131ccc4688bab17fe233c5688b3911ae22940048385070e008c5428a0d002229cc2f182d50dce05fc0ce887305920d2430588b300a5008e0e58a6b0b46024a00fc001001a28bc5168a37123627e43208f7905aa15cc00f838716d9007e39988d116d23a3c4678ad11672235c4528033029a3cf4500401b80064a4450d891713ee288c50b8a190dce178c320873302fe234446b88cf11b22e6c5d58b6910e2229459c888b03ba2f946a4880b0b1a2db40978129004e168c00ac12b0f3100360068a8314f629c4320800f1522288439988cf1672005401392b1146900560008733119e2ce4548802716b20e9c21b400d801a003e000820720510036000800d260e009c2e6800906ee374a006c501000100263998b6d11a2235c46785790b06229459c8a6b125629cc0df8a68800b4a4450d891714462864373815280070b7c000c003001a000418a800503d6007a002c00105260004002807f000a00041af800307a20c541f2834f001a185c0078361093e0024166801b0d9617bc3fd8c3f027620b44158b6916722b1c5ae88c91e522e2c79e86a9026a229a007c009000a00042318001062a) (ReplayFast.packedGroup 6 0xcf405287610312393460983cd0e1e245203cc0270dce0014014800d0142044405380a50e66233c59c8ad100ee014c03c91b280ef001430b8a59142601dc4fe40a7800200a419e8237014b003469f40a18ce60b140d08264805b00b451b409f98b2000c3a28747026e138450e8a111426286479d84290791027603b8a0680bf000409c89b30402017c065816681273da4000407785aa0592006c005001a19ac81980510126117477786390d8a4dbc043809d00ee47d43508f530022460468f8676813b0004777869b264d026e6128734801b0014049800d161a014422e8ac5162a3ea406f816d0c7a03ac9b787390e66040c46888cf03b62da45688f99257a4a5c4fb400d804e0144049800515da13bc39988d116d209bc006408f94b2023c50940978292296204aca1318b23e1a03fc07f0cea0cdc6dc40938002021c003408f8cea294a043ce010009021662c86a30cea29f202ccac5010a00e2020c0010ce20cf43ae87dd08b6120c22b80410d2d0146716800480874c84513403f9ef20002015cb7d0001008e50e88071461007e00080d9169241f2006d097014a15e45368a2b252e29a2004cc711f222192002c009001a2a0c54890b701620004006800914420014011801f1522295c51a8a83009e27641939077119e2ce465286c5027e4ca4000867d0a2235dc343860f0e3e10d40e382c7051a03a41474023800200340048005011a007e5fc8486801b00240028027001a007c5428943144628dc54586470d22201c506857d011a296200fc001001a009c002801f1266286c53f86750e6603149ad92ee803f00040068027001200142f7801f00460eb459e893700864bbc327935b13a9008e48b8a1d0c8e2cf40f68051076a04ca00fca0f123628c433a8ab0801b00040138009000a00345428a2300b228dc0468a590afa201c31e864f010e276a006c6e7004e0024002801f161a003450d8a2f140a00ac1be82d5004629447b2831b11c1008e16a8701148200043738bf90636274c4678aa6801b002400f8b0d004e0014011808f000200fc1be86e70bde2fe400683271386272c16a8f65064a2382047c001000a002400f8b0d004600fc5fc8092807f023c00040238012007c5868005012a025c00085ef0d6a2fe4656803f0e66008c46b8913123e242c5b98b7e812f000400f89f7122e02540048b0d004e001435a8bf9195a03044e2803f1422233c56a817b04662ce4394872b05ae0b6418286d311ba15d204ac0010012007c5868005011f283c4fc82d515aa2fe44e3401f8002009c0048005003e286c517802b011e29442be88070c7a021c379408f800228bc49e8701007e201c2b9899f0211021e4988000803f00043738027001200142f786b517f2021c0478093001a1ccc31e82070c1d00361d6837d11a2236c0068b690f0e3d947c88b751246007a049c0270012245c50980c1138a15f428b88d1119e2e6c3278b6d18e22d1459c838f0722157c46e8f2502660e7418e84b30f82167408e408f941e246c51389c710ca145c3278b6d18e21ccc1c2838711a2233c5cd886d16720c742af81472716046c1b4818d083902364728000810f0004472800480b3283458682d515aa2fe44ed404f97f20002021c3ad004500ae50d8a2f21fa088c535400980122a0c548802700562b9c5448647167a023485d80af14e100ae0048005009e295c83b85530092291a004c00500862a144a18a23004e021c0088a8b1562191c46881ed16d221c46e7802b14b215f428b878500120e8416480af141a0b546f78f2f031a17ac08d80f309aa3fa2015ca851516191c008804700024dfc9c1805900560b2a043c043000a013c5a08a59009246ca03dc0011fce32ba02dc00103160d4c08540598886019c35d811300024e0430981cd0595010e000804300b24bbc2dc804300b218f400292ef1f562a7202cc001008618f40028075007e3eac02d804900b1016e00080430c7a001403a86f280b31254000403f807e290433289d28087010c39988cf1672009c0a3805b00f6016403fc9130cea281a03dc0430e66233c59c802700b602bc03d83a71bb20ef486d85a3140101ee3a98b591c05016e013804f0e66010c002805b006a01e60008733119e2ce40a38353007a0164996405b800223445b484950002034c350807500020cf409c8efd040e1b6c1c482f480b3233c5688b3911a20ef40408aca805700042208e8b00563b4a02bcbe70001013e0198004808f22dc0004043800a010c0008a1b0c9e191c4e280751439010e002873311a22da40148a13004e3d941bb805300020cf4878820705e900ce000835308d900ae06d857300b100a6823800080472cf4399880711a2236c0068b690f0e3e4400fcf8b096a21b2006c3ad129100262c88584800b00a4004801f00462c340028a7514fa28b450c892f149e2cf40278a770c7a3f3c983855114d200ac00040058052007c0118b0d001200145428a59144628dc50685e30c820df416a87630e66234446788db12922eac5b488151dba2b443c381dd06da0dbc18f8d84800b0004014801f00462c340048005001a24cc5178a51008e18f40dd8fcf260e0a14015c04521e90036014801f0046001458680090c821ccc46888d7119e2eac5b488a516722b445ff8e8f0ba20034019805b0056011c4fc4005961a286c48b8a0f13ee))) (q (q (ReplayFast.packedGroup 6 0x14c1fd805f11ea23cc47b889916d222f401380611f0e154c3518a3e80c3000c6e780791472293c35187450e8e0e1c2c083c908e61bd437f86cf0ef9017e0008009001a008c1fd801100a63c74025805f0aa6247c51f89fb0d460b541de8acb004e051c0328f87031e179c27688e10fca046c40991ae80bf0004006800900460fec00880531e3a012c27086170416248c86089fd149e1d543a98b8b05aa1a8c2d08027028e063c03e87d700be239c44c8c3f0b82320c188405f9d1e1d140448581051500c6000803f1f5e0e6c868400d800a00340188321008b00040e6818b00f61aec30984bd098610e42ec83a5007209240aa40318002008c0048d0d0096154c57b8a48804701340064011815e0036000800d0cae004200fcaad00010046000816300223df424a4011800200240258011238a155457b4009803e0024018401f800200240028321003e1e34003897f008a017c3b0818b0045017e0008009092a0176000800506424d82022c9d9065a282a004c00102c600240028321003b375c14c885319ea03c45b7805e8013002400e8031800a00c4550804d1542011402acef706564cb2022c00121ea1a2c022404d83920002018c0310099014651a832b141501361f08004806300040028aa101da045c08a402d80020a64337401d8012004e0008299027233d46fa400f803a0002004c013001e291c004801300ba003e00085b90d7a0004025800f000d004e00080130ec20014190801f00321e34003818b12fe008e08580ef085e0afc202840306ee3f9c1d382170dd1007e00980050642006400dc0010316220c32a801b02de0f547f3850f16d61ba200dc0010876195200cc0af0027000400281630026001c6bc40138002003624a8f7911a6130c38840098002154c39b8a56800b002451080051522003454480130032006c50590bb004e291c32f8a911966291c32f87331e3a1d4c3628b59119e2e6c5688c5b1b72076c81d89d912fe007c51a82af01ed007e06f805b14e1006e0008019001200345448013148e2a445108005067e2764013801b146a42dc63782af119e2ce478e8b59173603da00dca4701f2018200cc009001a2a240098a470cbe2a44510893f000a29ec39988d1119e205459c8ad11e3a006450590bb05aa35a45658c5b1b723cf45c586c5073a01f420e87c10fae1fac00d82550ace182c0cc837480370b540488199048a094402a9240803300245488a21001a2a240098a470cbe1ccc4678b39003228d474d8838803300340098005010a07ec0e2401380122a445108005002619ac0438a0b21760b5422e8a991ddd004e004800d15122a44510800514f62aac4678b3915a2021c5058acb18b61b140ed8102801b0014041800900a2291c0a180091442003451a8a9114f6014452386590e66233c59c800500323cdc0098a0a80332a4441c817514e10036004800d14ae4ca400080050082001a006c00914f62a44510800500a2291c32c8733119e00340138b3916b229c400d8f371415003600083a721763e548c7801f16a9002600c8009001a0014016804d014223445b4802700623d9475a8001000a0034004802d009a02844688b69004e00c42be874500321a84993877100462d1428b806d012d00b6006802d009a002403b877118e215cc01f40779efa0002016c001001a013400480050d424c9c3b8873311b61e1c4678ad116722e6c4688027003211b41a08b0d005a01dc04d8d0119fe2d647cb86ed0b5a03dc0408a0e803300140068009009a01fc05088d116d2025435087450032009a050c0010e6618f43b8809f9f520734035409d800219b42104095800201fc0268009001a001499387710e66025401380310bbe00040068009000a4c9c3b8873311a215f45a2851700da233c5688b3900ee19d48d94095815e025204bc6750bbd0256006807f1a7d023e2ad800080ff00cc004404d8012020c00240198afa00c2004c00d0032002401384e10e6623445b490970ae615f401f80319246023a004c019004e0034018804d0222177c0048a370ee62962004c0270032003402681110e6623445b480310bbe002446d8787119e2ce437380050c2e01fc5ba8ef680ff051c2be88650e86441c1d6883907ba137413e80f4809b00c400281a1014900c600280190dce009c006861700fe2c3401881110e66234446788db16d2205459c8ad10f0e03ac04a8943144629f44ed8a0d1f220df4357804d05aa36143f5836d04f23ce204acd0119fe2e2c46e85a101ea151c143827d01be0c3c61283dc8063000436c8673034221845918c7927760d5491b8031045a08a417c407f80020064002936303e5004e00086d906024dfc4cf86b90f4211840808fd701ce004a03ccb3726e100660028019001a01e40e2808509c21ccc4688b69004e00a403f8094810b000419e875d20462d542bf80e90dc64eea03cc005001a0064270873311a22da45d5820b03f601e404f807f801a138439988cf15a22ce4013807700fe025c53e407f919e2b4403f4079801a00642708733119e2b4459c800503f6009c03b803f0ae62aec638892f010901de00286171516027450e4019800a1b9c013800d005201e435080a1003204443998c71119e15f459c8ad100ed006600086b90db219cc23d886118f24eec00c80cf01b9028600080790d6e3f9c35c8029000a) (ReplayFast.packedGroup 6 0x9c28b857d1f0e006c47388e10e5217942f38071054a226443188130b5616b48158e570a6e0ff403e84e7014602f413087eb005e3a9c3a7837480270054002807b00060a4c007831903ae1a8c0138f8711c22ce4156801306c2257c6b440138006001400a807f00f60c640eb800b07e209bc1f585a300e1003e03d8015000a000c156829303ae002c1f8802907a20eb41be888f000e0382005c07b000a000c0098079013a0f441b080170cda0a4c00582ad004e003c7068d1f07d61b14319816900d5004e002801500fe01ec01381d70526002c15680130632145c7c388e711c22ce4409801d06c203541de802b1f2e2b2c6b48bb900762e2c0c781590fca340c1ba83850489004e00282ad004e075c149800b003a0d8406a801f07a2004c015803107d500ae00a807b26f24ae200fc07b002a01fc68f902d193e046408d82531301007632b80028017005403d8003000a1a84351805d03ad000e019800d00f60014015800308d2001400a807f00f6007435080170c26107c35486ab04da007c1a68649005a0c64015836100060f44149849f0d8e1d4c47a88f310c630ec5b488711a4a32ac13082c90742150c3d780270afa002c29b4033802a01ec002800307a209b414986c71a3e0ab2016c00500f60034015800308d201dc00e402b802a0014149826d000600b418c86c7005500b6046801c803f001400a801f063209b414986c7000600ae03d8005004e15f414f401f80ae00760068005091d006e002807b002a075c18c84cb02c1000e0068005091e000c1a6801b059625fc01983190a9e0fac008c0090021006e0028013008e0c642a7804507d5000e00a800d000a01ec136801b06c2123c00f83f103ca0ccc0138003003a0c642be846705261b1c0158f8700c60c1c47385ab0b5a0f0c61d80e3083900ae03d8015000a0034001826d091e007c19983f1004e007418c857d0a2e006c2338293000a005403d807f0d521aac1b081e50d8e0ab406a8e21162e2d6c47a88f3070e17a461d8871051618a44218bda803b1104047401b815e000e006801500f6001413682930d8e123c1eb83eb004e168c2bc8dfd0ea21a8435586a911ea23cc61d887100560fc41998c7303be000c02b83188007005403f86c70a2e1574094800306ce1c1c1b485e919810056006800506bd003600a8083000a003400d8293003a005401683d1004e068407080350b5616b4002807b001a006c1e88361003a0c64013857d002a185c37382ad01aa0a7c5ba80f511ce30fc6a54035800a01ec18c857d192e0ab2016c005007a006e002807b006a003400e8319004e15f428b8015001200b43b080590316132c00d80b90a6e218c473874b06ee3cac1ff8655057e25fc8f0842e8037062c00a80590012043400d897e806b001400a802d006e1b6435082ad0ec201cc4bf8293001a0d84013801d0632016c02180ef03b610bc6b2863b204242fc7eb850f2711003601a8015000f00340034035800a007400a8041069a0c6401a8504807b0f4400e8140805b001400e831907d607d47168014803b00540418005001e00a414983d1055a00741b080d501c201ec1d6803f1fba399a00ec00f005201b400a400f8052003a00ac00500f6009c00a82ad003a0c642be803d07a22dd4027814111ce0fc461f802d095500f6002801500d20fc4013801d06320ab4149826d007a00d4024836112fe0794021c07b0ec200240c5805b01be03bc72d842f100a0afc5b48e7b080900f60028015003a0c641f581f50cfa1afc0308050803b00141568293003a00f41e88ca511ea30fc00283d1002a013c1f884ab004a010c4cf86dc803b00f400a804f0d6a1b14012819700ce00742ea804300aa098c34f93890099010e00a86b5032e00742ea8e3900ce32b44cf81090a72010c13180e70d3e01362748544807b00cc00ac005009a00f42db82ad002a075c149802d00f600141e8826d07e212941d6837d06c203842558c4f100a30fc3688815105e24b4681404d800a01ec0268319007a00541e882ad06fa09b40eb85e303ee035427f404d809a00f600a800500f60ab41e8829307d60f9c0134015800a01bc1f88027002a0c6428b82ad00a609b40eb85e3052602bc1b080d5077a07944398dc7100a0c8472d80df007a25fc02d406f80a6004c057801a802b0054029c005004e0fac14985a300a60c6428b816300dd014e029803f0126409a03fc00507c901ee002834e807716b41e287548017002c01d400188fe000203cc33f000101d67ed800080db07cc0004025804a0002034c0750001019617b800080c31a1c000405f8df6000202ed3270001000e001876e80ab0d94000405391a60002028d0490001012e17a800080870bec000403b8006030a00ec1cf000100660e38000802f0734000401386a20002006c341000100261a98000800f00740004005800a001c00480131541002602e8009000a001c006833900a900260008005000e00340288b0d0012097400b832b23e23df49ad932b0085003600082a9001a001c01d400d801e001e000805d001a001400c80070096154c4e4832d13f5012e89e89ca804700047f38069039e0bd2008c00103161a1c7b6847f05ee24d49cd400d8002012c011808b0002012c011800d002219b404f40118002012c01191b10002002402584e1001a008c008820b07ae)) (q (ReplayFast.packedGroup 3 0x1c1b080d5077a00041e880e106fa0abc44b81e1121220bc416882b048230fc5b4881516723f4460e8ed71a062e2c79e80df03b6043c054860700be139c18c8407019a02da000c00f0026002c4bf800d000224d4001800f0052004c008800b12fe00340c5800900b60004077936f0046005c010801900ea012c47f8419097a454434f82490071005e001806701de4dbc00580652042127404c4011801625fc008800c8027000c15e800c801f001400683eb001e0d342a780250631003e0028003001a40cc3c840078006058c003400d801a001403f807b002a0a4c0eb86a3001613bc1f882ad001e0c64009834d0996) (ReplayFast.packedGroup 0 0x2a01ec03f8005055a003400583f10526)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470580 : (runProg 6 (evenMask 217) (s2470580,get4 s2470580 0) p2470580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h107 h117 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z939,Z4069,Z939,Z939⟩,Z1637,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z302 71),Z3752,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1124 7),Z4155,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1831,Z2687⟩,⟨⟨(R u76 Z559 76),Z3897,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1328,Z2038,Z2887⟩,⟨⟨(R u76 Z772 76),(R Z3977 u127 127),(R u76 Z772 76),(R u76 Z772 76)⟩,Z1487,Z2337,Z3333⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R (R Z4088 u93 93) u126 126),Z974,Z974⟩,Z1696,Z2613⟩,⟨⟨(R u1 Z370 1),Z3786,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R (R Z1900 u69 69) u109 109),Z2753⟩,⟨⟨Z607,Z3916,Z607,Z607⟩,Z1375,(R Z2086 u43 43),Z2909⟩,⟨⟨(R u65 Z824 65),(R Z3997 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1530 u93 93) u126 126),Z2382,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,Z1733,Z2649⟩,⟨⟨Z440,Z3832,Z440,Z440⟩,Z1200,(R u70 Z1947 70),Z2792⟩,⟨⟨(R u70 Z673 70),(R Z3936 u126 126),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1404 76),(R (R Z2169 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z875,Z4032,Z875,Z875⟩,Z1550,(R u44 Z2442 44),Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3708,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),(R Z4136 u109 109),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1786 107),Z2665⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3873,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,Z1274,(R u71 Z1991 71),Z2839⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1420 76),Z2277,Z3310⟩,⟨⟨Z903,Z4050,Z903,Z903⟩,(R Z1611 u64 64),(R Z2487 u108 108),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z4074,Z950,Z950⟩,(R u1 Z1644 1),Z2583⟩,⟨⟨(R u71 Z312 71),Z3759,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),(R Z4163 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1846 u108 108),Z2691⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3902,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R Z1344 u59 59),Z2045,Z2891⟩,⟨⟨Z781,Z3983,Z781,Z781⟩,Z1492,Z2342,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,(R Z4093 u109 109),Z978,Z978⟩,Z1707,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z379 1),Z3810,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,(R u6 Z1915 6),Z2767⟩,⟨⟨(R u6 Z641 6),(R Z3922 u109 109),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1380,(R u44 Z2121 44),(R u57 Z2927 57)⟩,⟨⟨Z847,Z4001,Z847,Z847⟩,Z1535,Z2392,Z3408⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3653,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u117 Z1043 117),(R Z4112 u127 127),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1743,Z2653⟩,⟨⟨(R u76 Z448 76),Z3839,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1212,Z1958,Z2812⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4036,Z882,Z882⟩,Z1558,Z2464,Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3727,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,Z2675⟩,⟨⟨(R u76 Z503 76),Z3877,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2860⟩,⟨⟨(R u71 Z727 71),(R Z3961 u109 109),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,(R Z2297 u61 61),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z916,Z4055,Z916,Z916⟩,Z1617,(R u57 Z2502 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z4078 u93 93),Z954,Z954⟩,(R u1 Z1655 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3769,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),(R (R Z4167 u126 126) u127 127),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u108 108),Z2695⟩,⟨⟨Z583,Z3908,Z583,Z583⟩,(R Z1348 u59 59),Z2054,Z2899⟩,⟨⟨(R u1 Z795 1),(R Z3987 u93 93),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2348,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4098,Z993,Z993⟩,Z1720,Z2639⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,Z1184,(R u6 Z1923 6),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z648 6),Z3926,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u44 Z2128 44),(R u44 Z3072 44)⟩,⟨⟨Z858,Z4007,Z858,Z858⟩,Z1540,(R u107 Z2413 107),Z3417⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3663,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1065 6),Z4117,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,Z2657⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,(R u57 Z1225 57),(R u7 Z1968 7),Z2823⟩,⟨⟨(R u7 Z694 7),Z3947,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,(R u44 Z2235 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z892,Z4041,Z892,Z892⟩,(R (R Z1583 u93 93) u127 127),Z2471,Z3498⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3733,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1103 70),(R Z4145 u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1806,Z2679⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3881,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,(R Z1295 u58 58),Z2011,Z2866⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,(R Z1452 u61 61),(R Z2302 u61 61),Z3320⟩,⟨⟨Z925,Z4060,Z925,Z925⟩,Z1626,Z2545,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,(R Z4083 u93 93),Z964,Z964⟩,(R u65 Z1673 65),Z2595⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3778,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R (R Z1875 u5 5) u53 53),Z2699⟩,⟨⟨Z596,(R Z3912 u93 93),Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2072 57),Z2904⟩,⟨⟨(R u1 Z804 1),Z3991,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1505,(R (R Z2376 u109 109) u126 126),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z4102,Z1000,Z1000⟩,Z1725,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z421,Z3827,Z421,Z421⟩,Z1191,(R u70 Z1938 70),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1399 u12 12),Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z868,(R Z4011 u126 126),Z868,Z868⟩,Z1545,(R u44 Z2436 44),Z3425⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3690,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),(R Z4122 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1777 107),Z2661⟩,⟨⟨(R u76 Z463 76),Z3863,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u57 Z1232 57),(R u7 Z1976 7),(R u117 Z2833 117)⟩,⟨⟨(R u7 Z701 7),(R Z3951 u93 93),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R u44 (R (R Z2246 u12 12) u43 43) 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z897,(R Z4046 u126 126),Z897,Z897⟩,Z1589,(R Z2483 u108 108),Z3508⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3742,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1116 7),Z4150,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1822,Z2683⟩,⟨⟨(R u107 Z519 107),Z3885,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1319 u89 89) u122 122),Z2025,Z2882⟩,⟨⟨(R Z760 u12 12),Z3973,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1482,Z2332,Z3325⟩,⟨⟨Z931,Z4064,Z931,Z931⟩,Z1633,Z2560,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z4070,Z942,Z942⟩,Z1638,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z303 71),Z3756,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1126 7),(R Z4156 u126 126),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1832,Z2688⟩,⟨⟨(R u76 Z574 76),Z3899,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1333,Z2040,Z2888⟩,⟨⟨Z775,(R Z3978 u127 127),Z775,Z775⟩,Z1488,Z2339,Z3335⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z975,(R (R Z4089 u93 93) u127 127),Z975,Z975⟩,Z1699,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3787,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,Z1905,Z2764⟩,⟨⟨Z633,Z3917,Z633,Z633⟩,Z1376,Z2117,Z2910⟩,⟨⟨(R u65 Z830 65),(R Z3998 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1531 u93 93) u126 126),Z2385,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,Z4109,Z1009,Z1009⟩,Z1736,Z2650⟩,⟨⟨(R Z442 u12 12),Z3833,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1204,(R u70 Z1949 70),(R Z2805 u126 126)⟩,⟨⟨(R u70 Z674 70),(R Z3937 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R u107 Z2214 107),Z3178⟩,⟨⟨Z876,Z4033,Z876,Z876⟩,Z1552,(R u44 Z2448 44),Z3469⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),(R Z4137 u109 109),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 Z1789 107),Z2666⟩,⟨⟨(R (R Z498 u12 12) u43 43),Z3874,(R (R Z498 u12 12) u43 43),(R (R Z498 u12 12) u43 43)⟩,Z1277,(R u71 Z1993 71),(R u117 Z2844 117)⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u76 Z1421 76),Z2280,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z905,Z4051,Z905,Z905⟩,(R Z1612 u64 64),(R u57 Z2490 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,(R Z4075 u126 126),Z951,Z951⟩,(R u1 Z1647 1),Z2586⟩,⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),(R Z4164 u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1847 u108 108),Z2692⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3905,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R Z1345 u59 59),Z2048,Z2896⟩,⟨⟨(R u76 Z784 76),Z3984,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1493,Z2343,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z979,Z4094,Z979,Z979⟩,Z1710,Z2626⟩,⟨⟨(R u1 Z383 1),Z3811,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1176,(R u6 Z1918 6),Z2768⟩,⟨⟨(R u6 Z642 6),Z3923,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1382,Z2122,(R u57 Z2928 57)⟩,⟨⟨Z849,Z4002,Z849,Z849⟩,Z1537,Z2396,Z3412⟩⟩,⟨⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z4114 u109 109),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1744,Z2654⟩,⟨⟨(R u76 Z450 76),Z3841,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1215,(R u7 Z1962 7),Z2813⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,(R u76 Z1409 76),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z884,Z4037,Z884,Z884⟩,Z1565,Z2465,Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3729,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1801 44),Z2676⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3878,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2862⟩,⟨⟨(R u71 Z729 71),(R Z3962 u109 109),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R Z2299 u61 61),Z3317⟩,⟨⟨Z919,Z4056,Z919,Z919⟩,Z1621,(R u57 Z2503 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z955,(R Z4079 u93 93),Z955,Z955⟩,(R u1 Z1659 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3771,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R Z1851 u108 108),Z2696⟩,⟨⟨Z584,Z3909,Z584,Z584⟩,Z1356,Z2059,Z2901⟩,⟨⟨(R u1 Z798 1),(R Z3988 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2351,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3619,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z996,Z4099,Z996,Z996⟩,Z1721,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3824,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1186,(R u6 Z1924 6),(R Z2777 u53 53)⟩,⟨⟨(R u6 Z650 6),Z3927,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u44 Z2130 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z860,Z4008,Z860,Z860⟩,Z1541,(R u107 Z2415 107),Z3418⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3665,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1067 6),Z4119,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u43 43),Z2658⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,(R u57 Z1226 57),(R u7 Z1971 7),Z2824⟩,⟨⟨(R u7 Z695 7),Z3948,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u76 Z1413 76),(R u44 Z2237 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z894,Z4042,Z894,Z894⟩,(R (R Z1584 u93 93) u127 127),Z2475,Z3500⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3735,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1105,(R Z4146 u127 127),Z1105,Z1105⟩,(R u44 Z1810 44),Z2680⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,Z1309,Z2017,Z2872⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,(R Z1453 u61 61),Z2329,Z3321⟩,⟨⟨Z926,(R Z4061 u126 126),Z926,Z926⟩,Z1627,Z2547,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z4084 u93 93),Z966,Z966⟩,(R u65 Z1679 65),Z2598⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3780,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),Z1879,(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2074 57),Z2906⟩,⟨⟨(R u1 Z806 1),Z3992,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,(R (R Z2378 u109 109) u126 126),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,(R Z4104 u109 109),Z1001,Z1001⟩,Z1727,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z427,Z3828,Z427,Z427⟩,Z1194,(R u70 Z1940 70),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u12 12),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z870,(R Z4012 u126 126),Z870,Z870⟩,Z1546,Z2437,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3696,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),(R Z4132 u109 109),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2662⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R u117 Z2835 117)⟩,⟨⟨(R u7 Z703 7),(R Z3952 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u76 Z1417 76),(R u44 (R (R Z2247 u12 12) u43 43) 44),Z3307⟩,⟨⟨Z898,(R Z4047 u127 127),Z898,Z898⟩,Z1590,(R Z2484 u108 108),Z3509⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3743,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),(R Z4151 u126 126),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,Z2684⟩,⟨⟨(R u76 Z554 76),Z3886,(R u76 Z554 76),(R u76 Z554 76)⟩,(R (R Z1320 u89 89) u122 122),Z2028,(R Z2883 u64 64)⟩,⟨⟨(R Z761 u12 12),Z3974,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1484,Z2333,Z3327⟩,⟨⟨Z933,Z4065,Z933,Z933⟩,Z1634,(R Z2562 u58 58),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z945,Z4071,Z945,Z945⟩,Z1639,Z2579⟩,⟨⟨(R u71 Z308 71),Z3757,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1127 7),(R Z4157 u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1835,Z2689⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3900,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,Z1336,Z2042,Z2889⟩,⟨⟨(R u76 Z777 76),Z3981,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1490,Z2340,Z3337⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z976,Z4090,Z976,Z976⟩,Z1701,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3789,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1170,(R u6 Z1909 6),Z2765⟩,⟨⟨(R u6 Z635 6),Z3918,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R u44 Z2118 44),Z2911⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3999,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1532 u93 93) u126 126),Z2386,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4110,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1741,Z2651⟩,⟨⟨(R Z443 u12 12),Z3835,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1207,(R u70 Z1950 70),Z2806⟩,⟨⟨(R u70 Z676 70),(R Z3938 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z878,(R Z4034 u93 93),Z878,Z878⟩,Z1553,(R Z2459 u64 64),Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),(R (R Z4138 u109 109) u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,Z2667⟩,⟨⟨(R (R Z499 u12 12) u43 43),Z3875,(R (R Z499 u12 12) u43 43),(R (R Z499 u12 12) u43 43)⟩,Z1280,(R u71 Z1994 71),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z721 71),Z3957,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1423,Z2283,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z907,Z4052,Z907,Z907⟩,(R Z1613 u64 64),(R u57 Z2496 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,(R Z4076 u127 127),Z952,Z952⟩,(R u1 Z1650 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),(R Z4165 u126 126),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2693⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3906,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,(R Z1346 u59 59),Z2049,Z2897⟩,⟨⟨Z789,Z3985,Z789,Z789⟩,Z1494,Z2345,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z982,Z4095,Z982,Z982⟩,Z1715,Z2627⟩,⟨⟨(R u1 Z385 1),Z3816,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1178,(R u6 Z1920 6),Z2770⟩,⟨⟨(R u6 Z644 6),Z3924,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1384,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z854,Z4003,Z854,Z854⟩,Z1538,Z2398,Z3413⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3656,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,Z1746,Z2655⟩,⟨⟨(R u76 Z451 76),Z3854,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u57 Z1220 57),(R u7 Z1965 7),Z2814⟩,⟨⟨(R u7 Z688 7),Z3945,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z886,(R Z4039 u109 109),Z886,Z886⟩,Z1566,Z2469,Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3730,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4143,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1803,Z2677⟩,⟨⟨(R u76 Z506 76),Z3879,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2863⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),(R Z2300 u61 61),Z3318⟩,⟨⟨Z921,Z4057,Z921,Z921⟩,Z1622,(R Z2511 u53 53),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R (R Z4081 u93 93) u109 109),Z956,Z956⟩,Z1661,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3775,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),Z1852,Z2697⟩,⟨⟨Z587,Z3910,Z587,Z587⟩,Z1365,Z2060,Z2902⟩,⟨⟨(R u1 Z800 1),Z3989,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,Z2366,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3620,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,(R Z4100 u126 126),Z998,Z998⟩,Z1722,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3825,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1187,(R u6 Z1925 6),(R u117 Z2780 117)⟩,⟨⟨(R u6 Z651 6),Z3928,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R u44 Z2132 44),Z3096⟩,⟨⟨Z863,Z4009,Z863,Z863⟩,Z1543,(R (R Z2432 u109 109) u127 127),Z3422⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3670,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4120,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1774 107),Z2659⟩,⟨⟨(R u76 Z459 76),Z3861,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u57 Z1229 57),(R u7 Z1973 7),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,(R u44 Z2240 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z895,Z4044,Z895,Z895⟩,(R (R Z1586 u93 93) u127 127),Z2477,Z3501⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3737,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1110,Z4147,Z1110,Z1110⟩,Z1812,Z2681⟩,⟨⟨(R u107 Z513 107),Z3883,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1317 u89 89) u122 122),Z2019,(R Z2880 u64 64)⟩,⟨⟨Z749,Z3971,Z749,Z749⟩,(R Z1454 u61 61),Z2330,Z3323⟩,⟨⟨Z928,(R Z4062 u127 127),Z928,Z928⟩,Z1628,Z2548,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z4086 u93 93),Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),Z2601⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3783,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u117 Z1884 117),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨(R Z601 u5 5),Z3914,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R u57 Z2081 57),Z2907⟩,⟨⟨(R u1 Z811 1),Z3993,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R (R Z2379 u109 109) u126 126),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1730,Z2647⟩,⟨⟨Z428,Z3829,Z428,Z428⟩,Z1196,(R u70 Z1944 70),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z872,(R Z4013 u127 127),Z872,Z872⟩,Z1547,Z2439,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3703,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),(R Z4133 u109 109),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1780 107),Z2663⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R u117 Z2836 117)⟩,⟨⟨(R u7 Z704 7),Z3953,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u76 Z1418 76),(R u44 (R (R Z2248 u12 12) u43 43) 44),Z3308⟩,⟨⟨Z900,Z4048,Z900,Z900⟩,(R Z1609 u64 64),Z2485,Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3746,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),(R Z4152 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2685⟩,⟨⟨(R u76 Z555 76),Z3895,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1321 u122 122),Z2033,(R Z2884 u64 64)⟩,⟨⟨Z769,(R Z3975 u126 126),Z769,Z769⟩,Z1485,Z2335,Z3328⟩,⟨⟨Z935,Z4066,Z935,Z935⟩,Z1635,(R Z2563 u58 58),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z947,Z4073,Z947,Z947⟩,Z1640,Z2580⟩,⟨⟨(R u71 Z311 71),Z3758,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4162,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2690⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3901,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,Z1339,Z2043,Z2890⟩,⟨⟨(R u76 Z778 76),Z3982,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1491,Z2341,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3610,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z4091,Z977,Z977⟩,Z1705,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z377 1),Z3792,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1172,(R u6 Z1912 6),Z2766⟩,⟨⟨(R u6 Z638 6),(R Z3921 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u44 Z2119 44),(R u57 Z2926 57)⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1534,Z2390,Z3390⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3651,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1037 117),(R Z4111 u126 126),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1742,Z2652⟩,⟨⟨(R Z447 u12 12),Z3837,(R Z447 u12 12),(R Z447 u12 12)⟩,Z1210,(R u70 Z1951 70),Z2811⟩,⟨⟨(R u70 Z677 70),Z3939,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1407 76),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z880,Z4035,Z880,Z880⟩,Z1555,Z2463,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3725,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),(R (R Z4139 u109 109) u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2674⟩,⟨⟨(R u76 Z501 76),Z3876,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1283,(R u71 Z1997 71),Z2859⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,Z2289,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z913,(R Z4054 u109 109),Z913,Z913⟩,Z1615,(R u57 Z2497 57),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3582,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z953,(R Z4077 u93 93),Z953,Z953⟩,(R u1 Z1653 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z315,Z3765,Z315,Z315⟩,⟨(R u71 Z1144 71),(R Z4166 u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u108 108),Z2694⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R Z1347 u59 59),Z2051,Z2898⟩,⟨⟨Z792,Z3986,Z792,Z792⟩,Z1496,Z2346,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4096,Z987,Z987⟩,Z1716,Z2630⟩,⟨⟨(R u1 Z386 1),Z3817,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1181,(R u6 Z1921 6),Z2771⟩,⟨⟨(R u6 Z647 6),Z3925,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,Z2126,Z3052⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,Z1539,(R Z2404 u43 43),Z3415⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3661,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1749,Z2656⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,(R u57 Z1223 57),(R u7 Z1967 7),Z2815⟩,⟨⟨(R u7 Z691 7),Z3946,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1411 76),(R u44 Z2234 44),Z3231⟩,⟨⟨Z889,Z4040,Z889,Z889⟩,(R (R Z1582 u93 93) u127 127),Z2470,Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3732,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4144,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1804 44),Z2678⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3880,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2865⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),(R Z2301 u61 61),Z3319⟩,⟨⟨Z924,Z4059,Z924,Z924⟩,Z1623,Z2541,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R Z4082 u93 93),Z962,Z962⟩,(R u65 Z1670 65),Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3776,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),Z1857,Z2698⟩,⟨⟨Z590,(R Z3911 u93 93),Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2070 57),Z2903⟩,⟨⟨(R u1 Z802 1),Z3990,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1502,Z2368,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3629,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R Z4101 u127 127),Z999,Z999⟩,Z1724,(R Z2643 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3826,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1189,(R u70 Z1935 70),(R u117 Z2782 117)⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1398 u12 12),(R Z2142 u58 58),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z866,Z4010,Z866,Z866⟩,Z1544,Z2435,Z3424⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3689,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),(R Z4121 u126 126),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2660⟩,⟨⟨(R u76 Z460 76),Z3862,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u57 Z1231 57),(R u7 Z1974 7),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u76 Z1415 76),(R u44 (R (R Z2245 u12 12) u43 43) 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z896,Z4045,Z896,Z896⟩,Z1587,(R Z2482 u108 108),Z3505⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3739,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4149,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1817 44),Z2682⟩,⟨⟨(R u107 Z516 107),Z3884,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1318 u89 89) u122 122),Z2023,(R Z2881 u64 64)⟩,⟨⟨Z755,Z3972,Z755,Z755⟩,Z1481,Z2331,Z3324⟩,⟨⟨Z929,(R Z4063 u93 93),Z929,Z929⟩,Z1629,Z2554,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z4087 u93 93),Z973,Z973⟩,Z1693,Z2607⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3784,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R u117 Z1890 117),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R Z602 u5 5),Z3915,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),Z2908⟩,⟨⟨(R u65 Z821 65),Z3994,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1529 u93 93) u126 126),(R (R Z2380 u109 109) u126 126),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1731,Z2648⟩,⟨⟨Z431,Z3830,Z431,Z431⟩,Z1198,(R u70 Z1946 70),Z2791⟩,⟨⟨(R u70 Z670 70),(R Z3935 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z873,(R Z4014 u127 127),Z873,Z873⟩,Z1549,(R u44 Z2440 44),Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3707,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),(R Z4134 u109 109),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1783 107),Z2664⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,Z1269,(R u71 Z1988 71),Z2838⟩,⟨⟨(R u7 Z706 7),Z3954,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R u44 (R Z2249 u12 12) 44),Z3309⟩,⟨⟨Z902,(R Z4049 u93 93),Z902,Z902⟩,(R Z1610 u64 64),(R Z2486 u108 108),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3749,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1122 7),Z4154,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1829,Z2686⟩,⟨⟨(R u76 Z556 76),Z3896,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1322,Z2034,(R Z2885 u64 64)⟩,⟨⟨(R u76 Z771 76),(R Z3976 u126 126),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1486,Z2336,Z3331⟩,⟨⟨Z937,(R Z4068 u109 109),Z937,Z937⟩,Z1636,(R Z2565 u58 58),Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470580 ok2470580)
