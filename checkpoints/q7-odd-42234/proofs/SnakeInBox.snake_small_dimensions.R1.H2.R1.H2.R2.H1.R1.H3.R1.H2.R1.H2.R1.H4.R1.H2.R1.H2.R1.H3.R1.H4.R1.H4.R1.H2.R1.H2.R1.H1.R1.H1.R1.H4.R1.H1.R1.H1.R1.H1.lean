import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419347121) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 123158187999296) (lf 100617059360931) (lf 100617059360931)) (lf 35738356211743) (lf 119311441666201)) (node (node (lf 47830836371475) (lf 141304224751857) (lf 47830836371475) (lf 47830836371475)) (lf 12685025453) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 120409073868947) (lf 3244331) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524872212) (lf 114912455614661) (lf 13060754226330580041762)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (lf 9150418326558640242840) (lf 14966972615) (lf 136905372803273))) (node (node (node (lf 368669) (lf 2039989) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 1753174) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405471) (lf 52232909905947)) (node (node (lf 819742003801809042) (lf 3195139) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702699) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (lf 104465954168982) (lf 1663051) (lf 61029808365607)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 123709085573321) (lf 1941613))) (node (node (node (lf 1204243) (lf 8389492796) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751548574) (lf 1810525)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (lf 11216124826914795126824) (lf 56630151028807) (lf 1843297)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 7315497035) (lf 57731273498665)) (node (node (lf 95119098552483) (lf 131953475846196) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 12470404365078690807826) (lf 15906676909))) (node (node (node (lf 1243008891927830546) (lf 17181958366) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 139103053766813)) (node (node (lf 32437539397651) (lf 3195163) (lf 32437539397651) (lf 32437539397651)) (lf 3959857203) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 15906480325) (lf 66527500509225)) (node (node (lf 30239724216359) (lf 139650191573046) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 122060220711062) (lf 13503584177088541343790)))) (node (node (node (node (lf 1597587) (lf 1153054011597586640) (lf 1597587) (lf 1597587)) (node (lf 819750800968704162) (lf 136352327729216) (lf 819750800968704162) (lf 819750800968704162)) (lf 34638576148527) (lf 136904298930329)) (node (node (lf 10256777031044749778962) (lf 141304224555201) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 15906349229) (lf 1597507) (lf 52232909938719)) (node (node (lf 981886983952621714) (lf 3211569) (lf 981886983952621714) (lf 981886983952621714)) (lf 1499191) (lf 114912455614601) (lf 59930162274341)) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638710399019) (lf 53331750412361) (lf 9150666052579048063176))) (node (node (node (lf 1417373) (lf 138555109966004) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 1884262) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 414381199000682522)) (node (node (lf 963870386419851410) (lf 3285391) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819226795) (lf 1459221259950268482) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 120410416455883) (lf 468430992672604198)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 5570207763) (lf 17249050845) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 68725718605901)) (node (node (lf 88520954912905) (lf 3260687) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 6375596055) (lf 3195229) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 6241755205) (lf 66527500755017)) (node (node (lf 125906229436579) (lf 102266795671606) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 47834326425623) (lf 132507057823917))) (node (node (node (lf 99516339626131) (lf 140754602934462) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 138553901154406) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 1008927827197264028)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (lf 3691405347) (lf 1035945575462789314) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297241) (lf 5436465223) (lf 128108608659625)) (node (node (lf 56628003266595) (lf 117660227125306) (lf 56628003266595) (lf 56628003266595)) (lf 7084401006900703232156) (lf 53332287348761) (lf 62129856946257)))) (node (node (node (node (lf 40134926082057) (lf 1153054011328954544) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652258) (lf 117661166649416) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823216705567) (lf 1117015867454570648)) (node (node (lf 118207768879251) (lf 141303419248833) (lf 118207768879251) (lf 118207768879251)) (lf 3288719399) (lf 5033746499) (lf 69825364418591)) (node (node (lf 4093878299) (lf 3211577) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 128107132035209) (lf 486445941139210276)) (node (node (lf 1008911880453062808) (lf 100066832859176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 279256166205636634) (lf 62127843418185) (lf 9150666052578913616040))) (node (node (node (lf 385055) (lf 17249018041) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 2080894) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 121510733373595)) (node (node (lf 18143619751945) (lf 3178761) (lf 18143619751945) (lf 18143619751945)) (lf 35737416622121) (lf 112163609419970) (lf 140202699579599)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (lf 66524279136309) (lf 14698520779) (lf 127558852591782)) (node (node (lf 55528088969251) (lf 105565196386356) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 1080978823360118984) (lf 13429734148748914294828))) (node (node (node (lf 5570256915) (lf 1153060608667254972) (lf 5570256915) (lf 5570256915)) (node (lf 11745468587) (lf 126458870415456) (lf 11745468587) (lf 11745468587)) (lf 35738221944865) (lf 12839366271999406604316)) (node (node (lf 101715631349897) (lf 3195157) (lf 101715631349897) (lf 101715631349897)) (lf 106114751766697) (lf 113812943986883) (lf 436900846807679008)) (node (node (lf 12819112095) (lf 3277151) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 14027432139) (lf 62129454227529)) (node (node (lf 810742502202319010) (lf 117659958689846) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557187741) (lf 396364601467912214) (lf 69826572574823))) (node (node (node (lf 98966516703378) (lf 141304359002337) (lf 98966516703378) (lf 98966516703378)) (node (lf 4094009381) (lf 139654083887216) (lf 4094009381) (lf 4094009381)) (lf 141300197728441) (lf 1826911)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 40136939708425) (lf 9445746397716005126304)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 101716973658265) (lf 6375989319) (lf 136904835915977)) (node (node (lf 10847144907794660253730) (lf 131953878499386) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298010295745849426076) (lf 66526963769417) (lf 508967238281003088)))) (node (node (node (node (lf 110512261243017) (lf 679987) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (lf 96114251527134608856825886) (lf 52233044189267)) (node (node (lf 100615985488019) (lf 9482770504547611443392) (lf 100615985488019) (lf 100615985488019)) (lf 7449468971) (lf 13624713411) (lf 140202833862875)) (node (node (lf 6241394717) (lf 3195197) (lf 6241394717) (lf 6241394717)) (lf 279253416822489110) (lf 8560226109437932765320) (lf 15906676901)) (node (node (lf 6644080675) (lf 1376296) (lf 6644080675) (lf 6644080675)) (lf 103916399583387) (lf 12396716465226540220488) (lf 15839346858))) (node (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 126458199326806) (lf 128105521225897) (lf 128105521225897)) (lf 140200551833775) (lf 122060556427418)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 62125695672361) (lf 1630279) (lf 9371954918371161194654)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 14698504387) (lf 1908841)) (node (node (lf 55528894308389) (lf 119858847760436) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 5839151171) (lf 16175177933))) (node (node (node (lf 84672462880915) (lf 8523726910) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082649251) (lf 139653010145376) (lf 102816082649251) (lf 102816082649251)) (lf 292768064398032928) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864788446912544936) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 14966579355) (lf 3195245) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 14027432133) (lf 57731139051561)) (node (node (lf 1026919682631073957) (lf 126456051843126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021045) (lf 122060287959238) (lf 69826572574767))) (node (node (node (lf 47830433718291) (lf 141304358969537) (lf 47830433718291) (lf 47830433718291)) (lf 11611234469) (lf 141300197695665) (lf 53332690034719)) (node (node (lf 120409073885339) (lf 3227943) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986916) (lf 3837283095438648967176) (lf 6778806339)) (node (node (lf 106113677910173) (lf 109961363914776) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184537) (lf 14027448519) (lf 132506789388489)) (node (node (lf 127004935774371) (lf 109964048269376) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244527) (lf 123709622509769) (lf 141303419347177))))) (node (node (node (node (node (lf 548883) (lf 141303419314385) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 125357211287616) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956087) (lf 136903762043033)) (node (node (lf 47832446984211) (lf 141304224751809) (lf 47832446984211) (lf 47832446984211)) (lf 15906250925) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 837756402579759250) (lf 3260715) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996881045) (lf 119310502125765) (lf 1876069)) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433495704) (lf 999913480378728646) (lf 136905372803241))) (node (node (node (lf 630813) (lf 2072805) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 1785946) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117051) (lf 423388948615282762)) (node (node (lf 963857191877664914) (lf 3219847) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879702695) (lf 55530505150531) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (lf 101167352037526) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 3615787041520735256611) (lf 126455112319016) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103366643761306) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 1543675923) (lf 8389361724) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 123159932829786) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 88520954929289) (lf 3162383) (lf 88520954929289) (lf 88520954929289)) (lf 11216124835161333678124) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 4228112411) (lf 3293521) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 5436448837) (lf 66528037642343)) (node (node (lf 99517145063587) (lf 136351522422836) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 1761367) (lf 16980484301))) (node (node (node (lf 1243022086335799314) (lf 17181958334) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 139103322218701)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (lf 3557187619) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 136902151184567) (lf 15906611405) (lf 132506789404901)) (node (node (lf 56628003282983) (lf 105565599039546) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 1777753) (lf 13503584176538181550126)))) (node (node (node (node (lf 1597603) (lf 1153054011597586608) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 138551351017536) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 34638576148511) (lf 136903761928345)) (node (node (lf 10256777044239291965458) (lf 141303956250849) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8707709976289488486564) (lf 4765294659) (lf 69825364451407)) (node (node (lf 1286173) (lf 3244337) (lf 1286173) (lf 1286173)) (lf 34638441930775) (lf 128107668906183) (lf 486445941139456068)) (node (node (lf 1008894837821505688) (lf 138548666662936) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638710399003) (lf 62127843434569) (lf 9150666052579048063144))) (node (node (node (lf 1679517) (lf 2039929) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 1966192) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 423388398255423514)) (node (node (lf 1253401) (lf 3293443) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 13893214411) (lf 495453140528185382)) (node (node (lf 93469629776035) (lf 139649252048936) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026797) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 1812127763) (lf 141304224653533) (lf 1812127763) (lf 1812127763)) (node (lf 1342097980676988962) (lf 138553095848026) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 35738356260897) (lf 68725718605853)) (node (node (lf 119307817394325) (lf 3293455) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783081) (lf 12027664488512367419458) (lf 436900847076180048)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 7315497029) (lf 66527500754985)) (node (node (lf 99517413531813) (lf 105565330604086) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 52232641372183) (lf 139104396091597))) (node (node (node (lf 99516339658901) (lf 17114579134) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 1135030266232520860)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405331) (lf 1035945575865442498) (lf 9445746397716005191888)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703145) (lf 6376005711) (lf 136905372803303)) (node (node (lf 56628540137507) (lf 123157785346106) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401697964) (lf 66526426882121) (lf 62129856946225)))) (node (node (node (node (lf 145138219417609) (lf 9445818463007429755056) (lf 145138219417609) (lf 145138219417609)) (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 1117012018962432152)) (node (node (lf 100615985504407) (lf 9482770506747171700960) (lf 100615985504407) (lf 100615985504407)) (lf 4228259887) (lf 5570617411) (lf 105784551419033653416149022)) (node (node (lf 6241361947) (lf 3277113) (lf 6241361947) (lf 6241361947)) (lf 279253966913945622) (lf 128107668906121) (lf 15906709733)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 270248416591036442) (lf 62128917192781) (lf 15906463915))) (node (node (node (lf 647199) (lf 16712016089) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 119861129461846) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866551) (lf 122610245001371)) (node (node (lf 3246879176145877778452) (lf 3211529) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 62125695688745) (lf 125357748953282) (lf 140202699579551)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (lf 35737953558569) (lf 120410416439491) (lf 127558852591782)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 1080987069898670284) (lf 13429788193594314162220))) (node (node (node (lf 10134659219) (lf 2089087) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 292768064666533936) (lf 12839492374438441861148)) (node (node (lf 6789122479188201341064) (lf 3227925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 118210990497987) (lf 436899747296051232)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 94298575369917379513745432) (lf 13758980293) (lf 62129454227497)) (node (node (lf 1026915284316102818) (lf 119858981978166) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472891) (lf 423386749323493398) (lf 62129856897103))) (node (node (node (lf 98966516727957) (lf 141304359002305) (lf 98966516727957) (lf 98966516727957)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834789) (lf 44535120453641) (lf 9445746397715736690848)) (node (node (lf 10625612834976808796184) (lf 100065759117336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136901614280857) (lf 7449731143) (lf 136904835915945)) (node (node (lf 10847144912193109418018) (lf 136351925076026) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9298023808193998979228) (lf 53332287234073) (lf 508967238281003056)))) (node (node (node (node (lf 11275534473) (lf 6577340466) (lf 11275534473) (lf 11275534473)) (node (lf 3837174995301750325284) (lf 136352864600136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 96114251522628260181950494) (lf 52233044189211)) (node (node (lf 118208171532435) (lf 9482761497348356702400) (lf 118208171532435) (lf 118208171532435)) (lf 4228243495) (lf 13624729795) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 101717107859607) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 2886000675) (lf 117659019165736) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 12396716473473078771788) (lf 15839346858))) (node (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 131955757547606) (lf 128104984289417) (lf 128104984289417)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (lf 62126769446957) (lf 47833655337027) (lf 9371954918371161129118)) (node (node (lf 2214846487) (lf 3195211) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 5839151123) (lf 16175177901))) (node (node (node (lf 1220629) (lf 8523595838) (lf 1220629) (lf 1220629)) (node (lf 11745452195) (lf 126459138850916) (lf 11745452195) (lf 11745452195)) (lf 292766964886405152) (lf 139103322218715)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1080961229026328744) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 14832771277) (lf 66528037642313)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 122060287959190) (lf 69826438291535))) (node (node (node (lf 30238650343447) (lf 141304358904033) (lf 30238650343447) (lf 30238650343447)) (lf 12684992683) (lf 141300197630113) (lf 53332690001999)) (node (node (lf 102815008776339) (lf 3309863) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986900) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 106113677910169) (lf 1245208) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 14966989007) (lf 132506789388457)) (node (node (lf 100617059377319) (lf 1572928) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 136904298930391) (lf 132507057856721))))) (node (node (node (node (node (lf 141841429446674) (lf 141303419314353) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 47832447049751) (lf 141304224686305) (lf 47832447049751) (lf 47832447049751)) (lf 12684992677) (lf 9445602264933327044768) (lf 52232909938767)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148056213) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 126454038577176) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405299277976) (lf 1712209) (lf 132506789159081))) (node (node (node (lf 630829) (lf 2072757) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 1835104) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 423388948615282714)) (node (node (lf 963870386017198226) (lf 3227907) (lf 963870386017198226) (lf 963870386017198226)) (lf 12819243183) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 1486237360290619458) (lf 495453140528414790)) (node (node (lf 11208532131) (lf 131952670539816) (lf 11208532131) (lf 11208532131)) (lf 104466155389082) (lf 132506252353743) (lf 62129722662989))) (node (node (node (lf 1812111379) (lf 68726725247036) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 125358956118106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588483047582) (lf 68725987057755)) (node (node (lf 119307817394327) (lf 3211535) (lf 119307817394327) (lf 119307817394327)) (lf 11216124835161333661736) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 6241787981) (lf 62129454243913)) (node (node (lf 125905424130211) (lf 138550545711156) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 52232641470535) (lf 16980484269))) (node (node (node (lf 86321931657363) (lf 140754602934462) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 131956831289446) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 139103322218653)) (node (node (lf 50029859659795) (lf 3277083) (lf 50029859659795) (lf 50029859659795)) (lf 3557187603) (lf 963883583378350274) (lf 123709890896033)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 101717107875993) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 56628540153895) (lf 109963645616186) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 53332287348809) (lf 1974385)))) (node (node (node (node (lf 13020446866) (lf 1085497268139327664) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981128999074) (lf 139650862661696) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 69823216705591) (lf 1117015867454570696)) (node (node (lf 87421443301523) (lf 141303956250817) (lf 87421443301523) (lf 87421443301523)) (lf 1433647) (lf 5033730115) (lf 69825364451359)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 128106595147913) (lf 486445941139456036)) (node (node (lf 1008911880453079196) (lf 139648178307096) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064487963) (lf 62128917192783) (lf 9150634525732254580904))) (node (node (node (lf 1679533) (lf 17249018089) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 2031736) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117023) (lf 122610379350219)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (lf 855780697969082534) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3293509) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 120410282221763) (lf 15571148998)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (lf 35738222026781) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 3422740499) (lf 16980484317) (lf 3422740499) (lf 3422740499)) (node (lf 1342104577880981547) (lf 139652607492186) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 35738356228129) (lf 68725987057741)) (node (node (lf 101715094446217) (lf 3326223) (lf 101715094446217) (lf 101715094446217)) (lf 132503030849705) (lf 12027736546106405347394) (lf 436900847076180000)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 7315628109) (lf 57731273269289)) (node (node (lf 125905692598437) (lf 109963377180726) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 423386749323591750) (lf 139104396091565))) (node (node (node (lf 85772108734610) (lf 141304359002361) (lf 85772108734610) (lf 85772108734610)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 10404368998033204142098) (lf 3293473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 106115288703129) (lf 7449747535) (lf 132506789404873)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697948) (lf 48934106505241) (lf 62129856716849)))) (node (node (node (node (lf 145140366901257) (lf 811091) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 1117015867454455960)) (node (node (lf 118208171548823) (lf 9482770506747171700928) (lf 118208171548823) (lf 118208171548823)) (lf 7449485359) (lf 6644359235) (lf 123710025195735)) (node (node (lf 2214830101) (lf 3309881) (lf 2214830101) (lf 2214830101)) (lf 252231819058266134) (lf 8560262142083443769540) (lf 15638241477)) (node (node (lf 2885984291) (lf 105564391079976) (lf 2885984291) (lf 2885984291)) (lf 279255615845777434) (lf 62128917192777) (lf 1933514))) (node (node (node (lf 647215) (lf 16712016057) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 122060556427466)) (node (node (lf 3246879172297385738248) (lf 3227913) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 62126769446959) (lf 125358017388738) (lf 9371954918371161194702)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558553) (lf 13893198019) (lf 127558852591782)) (node (node (lf 29140078370853) (lf 1474612) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 1080987069898670280) (lf 16175177957))) (node (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 11611234467) (lf 136354475212896) (lf 11611234467) (lf 11611234467)) (lf 292768064666533920) (lf 12839492372788972978204)) (node (node (lf 7969714099905612644488) (lf 3277077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607917) (lf 127007083520195) (lf 123710025212113)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 94300641436780481776779288) (lf 14832738507) (lf 66527500738633)) (node (node (lf 1026919682362613922) (lf 123157516910646) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665325) (lf 119311441649815) (lf 62129856897071))) (node (node (node (lf 1237015) (lf 141304358969585) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (lf 141300197728433) (lf 53332690034767)) (node (node (lf 102814874558611) (lf 3162407) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 44535120437257) (lf 9445746396616225063072)) (node (node (lf 10625756950164884652056) (lf 102264782405656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288604825) (lf 7449862223) (lf 128108608430249)) (node (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 66526963769369) (lf 508967238012370992)))) (node (node (node (node (lf 13423018121) (lf 2072825) (lf 13423018121) (lf 13423018121)) (node (lf 3837174991453258285064) (lf 138551887888456) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691405495) (lf 51133398278219)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (lf 7449468967) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3211583) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 104466222637226) (lf 114912858317001) (lf 15839346858))) (node (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 128105521160329) (lf 136353804124246) (lf 128105521160329) (lf 128105521160329)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 84122774184073) (lf 3260685) (lf 84122774184073) (lf 84122774184073)) (lf 62126769446953) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 1679437) (lf 66527500755045)) (node (node (lf 10773132750418941878306) (lf 125356405981236) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738221977629) (lf 6107586627) (lf 16980484325))) (node (node (node (lf 29138736029715) (lf 69826371108926) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550791339) (lf 131956697071716) (lf 12550791339) (lf 12550791339)) (lf 106115691421873) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1080969475564880044) (lf 118211393151171) (lf 141302345490593)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 136901614297269) (lf 15906513101) (lf 66528037642281)) (node (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 118761685827734) (lf 69826438291503))) (node (node (node (lf 47830836387863) (lf 141304358904001) (lf 47830836387863) (lf 47830836387863)) (lf 15906218155) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 120407194820755) (lf 3162411) (lf 120407194820755) (lf 120407194820755)) (lf 252230719546621972) (lf 3837319128084159971336) (lf 6913024067)) (node (node (lf 123705863954585) (lf 117657945423896) (lf 123705863954585) (lf 123705863954585)) (lf 9150449853405433594024) (lf 13893198023) (lf 136904835899561)) (node (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 123709622509721) (lf 132507057856689))))) (node (node (node (node (node (lf 1335443) (lf 132506789224625) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 10256632915856673923090) (lf 141304224686273) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 15906218149) (lf 9445602263833815416992) (lf 69825364451415)) (node (node (lf 981886983952629915) (lf 3178801) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 128107132035271) (lf 55531981545509)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 1531963) (lf 53331750412365) (lf 136904835670185))) (node (node (node (lf 147339658756124) (lf 1876149) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 1867876) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 423388948615217178)) (node (node (lf 963870386419859607) (lf 3260675) (lf 963870386419859607) (lf 963870386419859607)) (lf 11745452199) (lf 1459208065542299714) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (lf 104465886920854) (lf 113813212455107) (lf 495453140528414758)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 3422724115) (lf 17249050861) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 131956025983066) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371806279240076607646) (lf 53332555816989)) (node (node (lf 101715094462601) (lf 3244303) (lf 101715094462601) (lf 101715094462601)) (lf 106114751783085) (lf 56630687883331) (lf 53332690018385)) (node (node (lf 4228112407) (lf 3277139) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 7315529805) (lf 62129454243881)) (node (node (lf 99517413499043) (lf 139650057355316) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 52232641470487) (lf 132507057823949))) (node (node (node (lf 99516071190675) (lf 140754602934462) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009387) (lf 136354877866086) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 1135030266232520908)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (lf 3959873587) (lf 1035941177416278210) (lf 123709622460577)) (node (node (lf 53328528793625) (lf 3342703) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297257) (lf 1695823) (lf 128108608659657)) (node (node (lf 30239724199971) (lf 1523770) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 66526963769431) (lf 62129856946281)))) (node (node (node (node (lf 1122313) (lf 1153054011597390000) (lf 1122313) (lf 1122313)) (node (lf 1035927981531660455) (lf 1638472) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216705583) (lf 1008925627905540248)) (node (node (lf 100615582834835) (lf 141303956119745) (lf 100615582834835) (lf 100615582834835)) (lf 3288719403) (lf 5570601027) (lf 69825364418639)) (node (node (lf 1946378261) (lf 3178809) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 128107668971721) (lf 468429893160960036)) (node (node (lf 1008911880453079192) (lf 98967321215016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 279256166205636650) (lf 53331750395977) (lf 9150666052579047833768))) (node (node (node (lf 13691617436) (lf 17249018073) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289447) (lf 2064508) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309487) (lf 122610379350171)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (lf 1450033) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 13758980291) (lf 15571148966)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 1008921229322191048) (lf 68726792429613))) (node (node (node (lf 5570224147) (lf 16980484285) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3178773) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607919) (lf 12027736550504854511682) (lf 436900847076114464)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 3984911095072614334532) (lf 66528037642341)) (node (node (lf 125906229469349) (lf 1490998) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 423386749323591702) (lf 9298240007367613317292))) (node (node (node (lf 98966248267922) (lf 141304359002353) (lf 98966248267922) (lf 98966248267922)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 87421711769747) (lf 3195173) (lf 87421711769747) (lf 87421711769747)) (lf 3959840787) (lf 44535120453701) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184565) (lf 7449731147) (lf 132506789404841)) (node (node (lf 10846928735012546469922) (lf 126456320278586) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9298023808194401632412) (lf 66526426882073) (lf 62129722499121)))) (node (node (node (node (lf 145140367032329) (lf 811059) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174565) (lf 126457259802696) (lf 31338833174565) (lf 31338833174565)) (lf 96111964126363120197550110) (lf 1794139)) (node (node (lf 118209782161559) (lf 9482770506747171569856) (lf 118209782161559) (lf 118209782161559)) (lf 4228243499) (lf 13356277955) (lf 123710025195727)) (node (node (lf 4093911069) (lf 3178813) (lf 4093911069) (lf 4093911069)) (lf 279253966913847318) (lf 7969930299079227113608) (lf 15906676933)) (node (node (lf 3422855203) (lf 109962437656616) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 12396644407632502292552) (lf 1933482))) (node (node (node (lf 148439304618014) (lf 141303956185305) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447385737) (lf 125358687682646) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737416605737) (lf 125358017413317) (lf 8265145767599913156766)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 66524816023607) (lf 14698537163) (lf 15503769766)) (node (node (lf 55528357437477) (lf 117659824472116) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 6107619411) (lf 16980517101))) (node (node (node (lf 10403111059) (lf 8523726942) (lf 10403111059) (lf 10403111059)) (node (lf 12550774955) (lf 138553498501216) (lf 12550774955) (lf 12550774955)) (lf 292768064666468384) (lf 12839492374438441746460)) (node (node (lf 7969822190145161576596) (lf 3162391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607913) (lf 118211393167559) (lf 123710025179297)) (node (node (lf 12819095707) (lf 3195235) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 15906480331) (lf 66527500738601)) (node (node (lf 1026919682631049378) (lf 125356540198966) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103916399665309) (lf 122609976533143) (lf 69826572574799))) (node (node (node (lf 30238247673875) (lf 141304358969569) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 139654889193596) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 69825498701915)) (node (node (lf 120407060603027) (lf 3211559) (lf 120407060603027) (lf 120407060603027)) (lf 33538661720085) (lf 3837319128084159971396) (lf 6913040483)) (node (node (lf 10625756967207516225564) (lf 105563317338136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136902151184553) (lf 14027448523) (lf 136905372803301)) (node (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244535) (lf 66526426767385) (lf 508966138500743216)))) (node (node (node (node (lf 13423149193) (lf 2040037) (lf 13423149193) (lf 13423149193)) (node (lf 3837174995301750325256) (lf 139651399532616) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405487) (lf 51133398278171)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (lf 7449600047) (lf 1613893) (lf 140202833862871)) (node (node (lf 6241624093) (lf 3244351) (lf 6241624093) (lf 6241624093)) (lf 104465954168998) (lf 8560262142083443753096) (lf 61029942616103)) (node (node (lf 6644097059) (lf 123156577386536) (lf 6644097059) (lf 6644097059)) (lf 104466222637210) (lf 123709085573325) (lf 1654954))) (node (node (node (lf 13825851550) (lf 8389492828) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548590) (lf 122060489179290)) (node (node (lf 101715094462613) (lf 3293453) (lf 101715094462613) (lf 101715094462613)) (lf 11215908654132681343016) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 5167996997) (lf 57731273498697)) (node (node (lf 10773348923201055662114) (lf 126455917625396) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311925) (lf 6107586579) (lf 15906676941))) (node (node (node (lf 29139004497941) (lf 141304358756543) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758563) (lf 136354743648356) (lf 12550758563) (lf 12550758563)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (lf 3691421747) (lf 127007486173379) (lf 123709890961617)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 14832738501) (lf 62129453998121)) (node (node (lf 56627600613411) (lf 138550679928886) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 999917878962077846) (lf 13503521126143398363182))) (node (node (node (lf 47832447000599) (lf 141304358772929) (lf 47832447000599) (lf 47832447000599)) (lf 11879686309) (lf 9445602264933595545776) (lf 53332690001951)) (node (node (lf 120409073901723) (lf 3195179) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 3837319128084159954952) (lf 6913024035)) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594008) (lf 14966972619) (lf 128108474212521)) (node (node (lf 127005875314855) (lf 119859653066816) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211759) (lf 136903762043081) (lf 141303419347153))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326e2728579101932663318665005d325e33b8c34992b057c2214c938e7a1ca2648c42701260c82647c55d0b5d323617383f70621322e21a886299130b8416f89c8990f056c2f04c8592d6230a641c86b10c2108c44d495f92d6257a640c037010e23244b188dc98ff0fd44354c7d85c20be263dc433064d31e6436886098ef0b7c56b4c758f4231ce15e87f698e31cec3854c6f85be0cc41894c6d80ea1782635c87b10c131a61fa848298cf0dd423e4c658142318e02b839e98c312e42ec4c5f8e762dda616c5e5185931760fc872e98b7004410e4c5987fa216262bc30f0e5531561898ae30621314e463803698a3130c2e84c4f8922148a626c7a30e15312e2db8c1c98930ed44214c47984611f2622c43310c5310e214886298831e844074c3f8f4220fa61ec7a3107d30ee3f486ca987316542f886ca986f0b7c17c4c358bea307a619c1b915e530c60dc870e985f1e843854c2d8b2a1b2a615c1b905f130a604b836101b5309e04b80da984b01cc02c4c23874e210a610c1b905f9307e0b886cc983b01fc2e74c1b857a1fca60cc3a705f1305e32086f0982b059c3684c13840a1cda608c2050e65303e33e8856981b0b9c1894c0b8b2a1fda604c357090d301e252870a980b128425d84fa980716e444e4c0183ca1ca25ffc16b00be02ca450c96d11412ff60b78ac1958200da5fdc27104d6116a5fcc07f06292fde2ca87f097eb05a4200845897e7017c17d4bf182e21b425f7c34305c20ea417c4bed8eea1cb25f5c8b7004d2a660ff8bd8913f2a6445c489d913e22725f4c4c30b992f9e214848497cb0efc4214be3806e1f7c465895312c92f86324864b004d24e64b5893887db12642a984b487d70fb401483ea96af16ac5ab4bdf86be2f760ff8244962b0f9c58a4bdb84061cba5ecc35f063d2f5e0c286650ddd2f56271872c97a7157c2584bd189c21cb25e7c55f09692f361a28bcb802202e2282c5db0a0a17825e4c14f02b6120a565c66115952f1e2bb881090d310ac4344bc5885221925e1c375030e036a5e0c6070de52efe34e86ea977b1db43974bbb85ae11fa5dcc1fd0e5d2ede0e18bb583ea090a5d9c4d70bb92ec60fb8322975f1a7426b85de975b13643964bab83b61cda5d4c20506452e9e25c8736974b076c1884ba3881a2d1a5d0c40310b12e7e33e8b98973b1f4442b4b9b877e2c2a5ccc40310b52e5e01b8417124323244b18920972b076c395491992da24625c9c4c30e492d7e2b58b5e963b0dac58e4b9186d60b5c23e495592aa22be01b88af11992e3e22c87ed0da12e361da8390971716543684b898b6e19cc3124b87892e139a5c2c10107491f1e3e3802e97071f6c42b4b81877e11525bfc68110b92df626d85dc96af1f1c40947cb8f962d5a5bdc42916452de637b881a96ef1f445bac6f70e492dce37b872896e310741904b6f83fe1cba5b6c433073d2dae358886096d31f7442c4b1383fe2c4a5b3c1db064d2d96155803e96c712e43924b618d021b445afc56d10ad2d7659985da96b717e42ed4b598d2a176a5abc7cd005d2d5634f886496a7136c2ef4b5185ce0c4246fc96b11bd2d3e0af8444969b216c2ba885896971ac401f48e192da23825a4c7a30e762bca5a3c67d10b52d161fa885a968717342b9885696831f5c42b4b3f85ae12121ecc3d9073d2cf6351887110c12cee1d7884296731a9c59bc5370c7d2cd61e9839e966719c442b4b318d5221aa597c1ff06452cb6338885a96570b7c17e4b2988462aaa593c67710b52c9633885da96470d5c1904b2189b61cb258fc6ab0bc12c7616b8486963710b44344b1987520e3a58bc1db0e5d2c561f2802e96270d641914b1189721772587c7d110b12c3635485e0915322a40764b0b8c8a210a584c4c10e492c1e44f88fd04952c164b488f8960700dc2b3803e9603136c3994aff92d224d2451c0371146231257ec5b70d0a13242e64afb89721cca451c8a311fe092a57cc4db0e6d240e43f85f90d3e1bca454c8e51152240c1254af785c20ed417c4af58dfa16e440d4af38dee1c32578c7a90f56009a577c25f0f3d2bb643a88608a5b03e408080ff0a5a00341298259005e14a401f452d81f203fc2968533005e093c01f4aeb8a72097c0064ae98aae18f2573c1e50e4d2b96437886095c702140418a9c95c303c41cf4adf886e1acc4354add80b60bf256dc1010c712b66567886a95af01fc1894ad583ca0c42569c5630f292b462f185d914f52b3e35786ad007d2b3643788629597197c0174ac9886a0e92563c3dd15612b163cb879f0512155c0174ac38c021772560c8c5157f009c55ec8a31171227644e8004957714e43ce4ab9800a009c44e896b116d2ade3a7870c956b230c4b5893e956722bc4a24ab18f8a1f0c0174aaf8a6e2ab6356863495570f341cf4aa9881a2162553c7a3154b0efc4204aa389b61762550c4d1153f14cc24e4a9d83d607b454dc005006e22844b688c49533228c54bc8c5006d2a5602d8058952712643ca4a918a3a146c2ac85b2951f025c2ee4a8d937e1d0c4e04a8b8686272a544c9cb069a2642543ca290e8628aa542ca85146a17c45084a858bce17ac5094a83939a17ac4e84a8194fe272c1a189ac94ff0cc419b89b094fb29f452f8a670e7629b253eca7d14b61d0c52e4a7d8e7a1d3c5324a7b945a29e651085e71449) (ReplayFast.packedGroup 6 0x145c2558bcf0ac2214267fc7d10f46341a3cccaa1144e33fc6858a210f3234445158c651a2b1e1416b8cd29a270be40d6824098cb053c23b8c649a2328c43f287d116ee12e46888889144a0f4c5508c63014205540ae814f10ae11f433b82d114462b2c31c4d119126343e42b85f919fb19c42ec479995421c7451086010032024467e8a2b05ae1e141238245034a003410884d3054e146c28e83ed0ffe1e6267eca271a1633f2686cccb0f2933f65188a210c0233f2685c8631a132884681cd0310d5341e37b870d0fe61c9c0d682af1a0b076c11f4d0390e628bc43e8a2b10fe28943548a231a03191461e4cff94421e1c2ff8839111a21e45158a3119fb1f4467bc8570ce233d62ec84b916ed33ce0a68121031533be257802e99c700640c3860701b533465168a210bc629ec2f7897b00322f0a65bccd10e492f1e38587f1093e161428b4aa186be0c7c0ff8a29154228b467a8bc70e7232dc40f8839144e1cfc39d8a0f1456181430582d719dd32de5e3835f063e07fc5148aa119ee28b25e3ccf5178e28841af8b71154228b418f81f7196e33cc40f8ce314561e0c16b883908fe0314410812b079e062c0eb8605003a091a671c35f063e076c0ff8a29154228b46718a311972289a67dc3a7108133e63d1884099eb0d7c5b88aa1145a0c7c0ff8a29029e33cc67b848505ae33d267bc88d19eb28ac39d8cf099e72f1c510835f154228b418f8ce3146207fc5148cb7090a120415782d714560f4c3e88a2f103e33b651387a30fe532de1af8cb6978f0d7c5b8831f03f62a845168ce3146207fc51481f703b6027c04e803f001a2f1c5078ced0e7e33c640f8a2699db0d7c5b88097063e076c0ff8a29154228b40fd8ce3146207dc04f803f013a00345e3801d19da17ec678882f103e208451386f70e4e1f4451582d71016091c3dd81d699e320dc1178cef890a11fc095818a99db33bc41c888d103e33b2677c77d0f0633b65138cb914552f1e26e87870bfe2f1a675c5e30bd217b45128a0f111e339e3c3883899c721e44314bc799ce20e4446881f1456289c3e8873b0e4d2a861af831f03ee07ec5b8882b1542178c5e38a2114f617ac2f78a0f12f6023c00c8c91030e003406e803f09a2168428e822f08fa333e1e683d100e12f1e2f18097013e02744bd803f001a17d426e8a250d3a1762550caa114420d7c18f81ff14522f1c507874906be0c7c0ed81ff14522dc404f81fb007e338451881f7013a003426e882b199e1c9c37b8a270a6a1e5438b849c999f0d7c18f81f716e2027400681fb013e00fc0ff8a290fa228ac16b8535199e1e543da87b710512f1e5508a2106be0c7c0fd8b71013e00fc0fb809d001a13740ff8a2919c61ce4543873d05ae168c51384ad093a14545e385330bf220344438a23144a1e845178ce98c8a20fa671c35f063e07fc51481f7154228840fd8b71013e00fc04e800d09ba339c41581db19c228c4671872699cf1bdc51384ad19cb14d424e4ce386be0c7c0fd8b71013e00fc0fb81ff14521f4451582d70f0a168c6678811101a221c3da882899c31ac44354cdf8ce221aa550caa114620d7c18f81fb16e201d466d8cdd82ba21aa66dc03f10d619c435685cf19af16dc5114aa186be0c7c0ff8a2919ae1d245508a0e99af0d7c18f81ff1452076c5b880751542283c261872919a320542e84aa186be2dc418f81fb03ee2a840ff8a290fa228ac16b8ccf136a170c41580750f0a33444bd8cd9144a18441a48cd699b322442d6881099af19f42e984b919a6058c05b86d1001e33562c2851c99a7121423e8887074e0f441e78a2f108200bc3d085a9101933463c2835f16e20c7c0fd81f705ae333c047801919220034123803f09a2331c2d1851904ae12b40eb4ccf879a2aac23e839d02aa048412b803f199600bc664c7b90f292a861af831f03fe28a40fb81fb16e22a8439c8a870e7a1d2416b8a27141e215c33e8cc9144a061444885ad0f8e204a666c4ad0a352a8618f81db10ae19c43438a230e4e1cac37b84c3144e283c550803f01fe02641d28aeb0c7d2a8629b863f020200342568aa0999714ac29a802f001a0f4407a839e999319c433e8687144a288c448848107a20f3c01785ab0cb21bc2663c3a5073a04945624cc585460a9c23e83d11589327e1948331136a0f3423e4c75933207f451482a718ea28c43e88cc498eb26640fe8a29054e0a340ed8cc50fa631d451084c30e5213f440a88170ba2327c1888147002600dc64288b098eb0aac63a886a998b330c3f84c758d3e28942f8875b0b2a1acc358803f0556218c153828d0d52288c3388c390da2191c3228643145e21cc4fd816902e2331401388b7117225ac4b688c3116600dc2b984fd002631d43cb4cc585761fdc661c7a10f2d172e393872b102e172c18a47c78f921f1a660c81d145d32fe1a1833113f610744e74cbd92d624c265dc70d0e221be42534cb98dee1f443934cb7911a223c43c8a2b144a28c46078b470fa20fd45148cb583fe0c7a659c753183532c6173840d072132be5548859195b0ff44e54441840a0c9a21fc441007210fa655c4c30ba532a645e896311d622dc4b588c310b6215c14f8415006e2d842b98173194f01fc2e94ca58c9e210c08b86cc99471054650c69110b5327e03f85ed0ba132764cf8a5314b227ac15e83fd08a5)) (q (ReplayFast.packedGroup 6 0x33e451540a7944e34540528aa1139e1e642e184ed08fa058c6968a2d19a2336c1238245035a029c51889311456221c4488a2f144a303c33e8b6119462d1c14f86d10d9a00dc32688cd15661662498c1db02c613b41098cb9145207f46a6897b00fe0cf405b8315002e205c40c88b10e1e173c2e8896b0d1e122c49884cc9a9b05ec5d6cbad007d029e43e887310fe28ac5178a25014e1e8c51481fd15b320fc3228ad9144534b65138d15111e353c6854d158f0a28ac68a83a707a633e45174d159542273c3cc8787145a170c0528cd10f0a28ac3ba8a2908fa058c66d80a71a0f341c51840a788fa058c439887f145e029c5124cdb801e00644bd807f067a02da053c7a315e606b411f886b0ce21b343228a231a5a2b3a052caa10f32170c052847519b5029655089cf014a209c4da82df0efe01d43cc85c3103e28b4198831503b60914689801908fa053c05340a5814a11d43cc85c31542336e6318d15015102965138cdb0f32170c0528d5315421e642e18cdb1aa235345154d5195421e642e18d57145e1f943d188931aa20064303818701ba11f4667c053199d355e1e98d5588fa318c0a780a89aa7289c550888d110628ac51787a31a9e3546053814f19f611f26a7c019048e09144108d4e99d733ac410897b0032091c1228d4f834a075c142827907393536669814f08ee318c0544cdf8fa2223c6a540a5944e336c03a8aa1139e1e642e1887910fa21cc43f8a2d145628bc53d87a319be1c340d68241048e076c00c897b014a0cf402b83151556347e16f89b499bf205466f85ce99b71e642e187750f0a28a45158cdb08ea08ec6838d1f1461341e3e88d4b1112341c3d18a2e9a3f2a846318cdd0151336e68f8cdb1461347e3c28a2b0eea28a455087990b861f446a58889145e347c3d180a702ba053c61e8d070c82144428986ec9a3f1e14515877514522a844e784490032181c68f4d4b981e289266dc7870f0a28ac3ba8a2915421e642e1887310fe28bc53d87a319b600640528cfb18c5336e37b870d035a01d42e1823f10d605740548cdb00ae0a9c1d24d49862a01d42f08b4b166628c23ccca210f32351e5ae8a2899ff076c18a4cef8af617625aec77516411e665108aa1139e084c3cc8b5d0e061dfc413881f136a28b416f833119fe218c5188d3708fe120415782d705a228ac3e887f50b0a33bc4bd8d291a8b208c5174d2986621f4469f82df10b210542098d289a7f07ac37f872699df1dfc3008019030233bc28f4d37874e0f4c1e883cf05f234fc5174cff903e2a844e784ed19fe0abc16b8a2b1a6e28c43e887f30fea151c4118d419462224c360885710b22d7c2cb814b08262ad267fc77f104e26d455089cf05be207c516833119fe35046a28a2b1122342c1d383d1079e0be43e3802f035a12bc38d4d45903e208c51887d10fca224c42b867116b5350e12e803e9a831dfc40f8a2d1542273c41389b506620b7c439887f145e342c1d383d1079e0be469fc02f035a12bc4208d3d8f421c6a69dc7d30faa248601b8921083133fe300801901b2036c02d847b05fa06b41234b5d944e33fc5ae8863146234d451582d70f0a11fc69cc3a707a60f441e78a2f005e16a442087a1102534d63e88d1d145e0f4c23f8481055e0b443f987a110a2326468cccf3073d33363c385ff10712d7667f879914422d746668d19146234d451582d714562244685847719a52ad655a80369a6b34d45134d199a3234de1658b4b95be2d2c4354ccd944e1e145158ccd146234d63e88b771a6712e459985e09a6319dc42b4d2f84be0e72666c7851456289c439887f145e33345124d1990e621fc6858d11879a20a2685c39f19e611f25aeca210bfe21e44468a3114561f445ae4cff944e1e6451086010032338c06d8a2502f6342c6888a2f1a32288467f8ccd1461342e300801901b62a8438e847b08ee342c3c28245048e06941088d2d854e0e72685c6010032036c23d8ce3144a2a844e784491456342c68f8a309a5720944da4d258aba145a68fc7d10dee13b41098d070f4a1e9c65c8b7703b607b425c823f035a1c3c24f848b094e145c495858512d21fd448582be9a1721cc5178ccd987a19145988a2295bb01541cf47999542273c510821300ea1e64381877f104e26d416f8d0b1462207c5168add06620c4c18a84150826076c0f58ccd12f6347c5178d25055e34a416b8a2a9a531f443f987f50f562d7c01b88c512da349e45c88ef15e206fc02f82fc9a4b11fc1208d23874e34860d682f8999b1dfc04a86010032024412282430596071401f800d09ae333256ec77f1542273c41389b505be01d456e897b065e0c540ed8d2095bb209c4da877f0c02006440f8a2d06620b7c18a81db048a090c23d81ad15ba0372685c8631542273c41389b505be1dfc03a887910fe21f45168331062a076c6858d219a26346e63180a11a2b05541cf4d13874e11d46894d0b8c02006443586b10bae2a423cccaa1144e342c51887991a36347c5178d2114560b5c3c28d1508fe053c1d383d11082062c3d085ad102534863e88d1c9a3f0f4c2408c63029e028268ec7a30fe6210415783a708fd346e3cc8a271a1628c45108095003234445178cff1a3328ac16b878508fe091c12283cd079e345e0d281d69a23006430083d308fe120416582d1030200fc01784d70b3a) (q (ReplayFast.packedGroup 6 0x106249ac9351462333c5158ae18f6a1e5c12b880d04ba16a42d1802f15c200fa49ac87d10e621fc4358a2b145e289433886a90bea288c3228c3b107d08f6052832906ee28b455089cf06d626d416f837512f613b4109823d126a17bc03f831506260a6c5e38d651462352c44888891a0e28aa6b2c44910fa21cc43f8a2b145e28943d18d5d8fe61fc44208593078e0f14689c2bf157b009c55e8908978f076c03f8bc71462340e42a85d309721c8c6894bc790fa21cc43f886b145628bc51286710f46307440a848e926b08f405283291542273c1b589b508e211e416f84ed1442340c515887d110e22445188a2f144a2f1c42c8857082610543388681006e231c4b489351aba28a426d85e100ea34f418a4d5d8dee1c9440d8d538926132a5e3cbc709da1bdc3ed87dd1036123c3d087ad0f5e20342d485a3073a097412b803f005e04dc0858ac0891f210441f870b078e0f14326848f004e129c45d892b92d224aa681ca21047a02941bb8aa1139e11c42768d031462333c68388891a12289269ec1db0e6534266988a23073a095c5998acb0c6a14b431c4d078fca28bc3d187f1187a34162a28d40999f1f445e3cb2114512c0e1498291062108f6052832906ee2a844e7836b136a0b7c1ba897b070e1dd43c2823d145228ac37b8b0300fe0c541898bc714622ddc3e888570b8a206a5e3c97b145a17bc2e186f70892214c439887f19be28bc3088cb70f4612e45e34b038f0a28ac3ba8a29014a2a842388375144234245188b770fa212e45998d1b0bc11e6612e839c8daf06b469e40a59542273c6828827136a333c4bd832f05be1dfc0528799103e28b436b8cdb02c634dc24046d789da084c667897b0f323414052881f145a17bc55089cf104e26d4197807f05be1dfc18a81db048606b417c83a70902058c05b8017116225ac46183130536357416b8a2b05960abc22486d71462354c20a817f16051b5e4bd881f145a17bc2e188651a0e1b5c3084d5d9542273c6828827136a333c4bd832f0f321dfc052847f090a0e9c0b18d2d19b6207c5164cdb8bde336a667c0a5199e289400c8aa1139e341441389b505be1dfc3cc881f145a0cc469182d705960b445158d5d1aca06040bd802f007e12bc2ce851909b228a44318a310fa2303a6b2c48115660e9c02d82fa9a4711fc69182469ac71a4442a8037062e0c4c46382e91ab325a447c81f09aa3206460e4d4d92da24a2671cd190901333e00c8ccf19c5341651380a51542273c3cc8d4d12f601fc68282d71456354451685ef067a356451487751abd35861e98c9910a1357e397872d03b612e418a88190ba1356669a8d589aa32a844e78799014a1e1c41c8605144a35446acc8631461354616b8a2b1aa2303c3e88d149a0b2a844e787991a9a25ec03f80a508fe12141d383cd02c626d416f832f19d628b42f782f9062a336c0d68d0499d72a844e7897b08fe0f344da832f090a058c1d3807f0f0e33ac696800f016d353605287991ab20b5c1658a2b1ab635746718d5f14521dd46a68481079a0f4c4144d5f90c628c43e88d4a9abb02946ad80190f32170c03a88631462333c53d8d4b1aa61f443ba8a28999f181c0c380dd199e12026adc7870c1620e26acc019144e029455089cf0f3211241c3847f074e0f344da82df1a9e28b419882f9035a091c11f87750f0a076c5148a2b062a32e418886f7010a34ec3934d4f8f0e353a57dc85515f5355e02a812300e12bee57d85d295b3069c0eb4ab38032034a053c16308f902960528aa1139e1e642e18213014e0abc16b82cb08f611d45158ab3144e1dfc41389b505be207c5168cd10662355c5188ad912f601fc6a983151112076c5178d291a292b6641389b51542273c516833115b1355e55089cf0f3202940538ab3144e0b2c23a881f145a170c6688827136a0cc416f82d7145611ec1578449070e214c439887f145e289456c897b0c2201fc18a83130536341c66d816d02ce106448e892312da254c45c88cb15e200dc3f9856d0fed341e0ed88530efe0e1c68a8cdf0fea32dc2c284b90a39337e69d87230296174a56cc9cf136a0b7c3bf801901a6016c17e81ad04862ad46ab8210956b06a41ce4ab3814e0b5c51582cb055e029455089cf0f32170c2768d0719be334456c897b00fe2acc5188d530d82222451787a3187a1fdc3f98ca30a8a2d7c2cb87d91569354e6a587d11aa628a2559c87f1566289256cc799014a029c68382d7145611d423d82cb0032338c0698a25156628c456c81db197228a40fc8d5795ba13543964add95ba00326a9ca250cfa174c25c872c95b32b6468ac72f1451337e16b8a2b08f621e45188cdf145234544bd872f1aa301fc0ed8821136a0b7c6a2c32f0629345600c860b01b5341e05382d714560b2c3cc8775047628a456c8a2510fe341a56ccd07156721cc51787a315b1029e55089cf0f32029c3bf8827136a0b7c68a83a708ee207c5594d2d85be34841234d159542273c0538827136a0b7c3bf80a50f32170c23e8163103e28b4668833119b6091c12281ad039a076c17c82fd062a046c03f808312f601840c088d3005e25a429e88bb004e0f146a24d138e6a28a2053caa1139e1e645138d15014e0e9c1e683d308ee26d451782df119a2ace5168c9f05f2344c0d681db048e0c5400c893180fe25ea466ca27111a) (ReplayFast.packedGroup 6 0x1c2a63ac23d15ba28c441d87e5112631d467b82af08f611d411d8cfd0ed233b267ec23d145a1f9455089cf014a084c51487890e06209c4da8d2912f617f45e180dd18c61fd442b80710b0a19c409886ec99ef08f456e8a3110761f944498c75145a2a844e782130dd20e9c1e68477136a327c16f884110860be417d87a30f5604745138af10ed222ec51489691a7e23c40df4c7595421f4451487691a221ba4632c2cb045e1cdc27184e1007e331c1cf825f178f03ec00646e988fa1b74374818718ca176a56ec87310fe28bc5128aa1139e08f451680a5141e17c42ca821310d619c461c86d10c8a058c5118acf0596327c63a8bc68efb21ac33886a9187217563228a22847b0ddc56e877d047a17545154cf58dce204a671c80b0aba204266dc827136930963f98841078a0afa11ec37715ba20745178cdb14621df455089cf047a2884052881f1072289c41087a3136a30946078a250c1225ec00e832f19c60e9c3f982af1a59338e636847e984b2a844e7877d06ee2b7441089b5103a28bc40f8a270f4620e466d8a31047a28840528a0f0fa228a439781db184a28943048cdf99aa25ea612c59519f6309423f4cdb95ba218a5bbc15309091df656e823d14420294507877d0ee61e0c5138a291456130c4318b7714612b7611e8a2110f2223c5188a2515ba303a61dc7a319e12b7643c8a31047a28840528a0f111a28ac55089cf06ee1f4451487730e5a1cbc0ed81fd03f220844da8cd512f630ec56e4cd585be01fc6a24c3b911a28ac4418a2f074e207c67c8a2695bb21e4518888f144a19f44468a2b0b2a179461d800d15ba318c41780d702c61b4261dc4df093600fc3ca817b0f4211f4612c2af0fed08f61bb80a5184a207c11e8a2b0f060b5c41c847f090a17ec3018821079e33cc00e83a515b2091a11ec377184a207c513881d145e08f40528a0f0f4630ec41c85fb17ee289261dc0a5141e08f46128c3b14620ddc40e8a2f103e289c3d187731452335451285fb19f611fc24082cb02fe00fc34e8cf499ab16544964c6d855e1fca61dc863184b08f40528a0f111a220c4478a2b145e28942ca8cf1125b1e8c3f8423d86ee08f41878a2b0f06175616b880b08fe20441e883cf0aba00ba187c86314620ddc3e88a290ee620e4410872d0e5e17ec30185d5198e13840fc8ce3073200341e88c24847b21e44468883146228ac51787d114521dcc396872f09c613840fe81f9007e003407d881f073e289c1d38cf8814b02941bb8a2d06ea25ec1b589b51542273c16f823d04261124276832910c628c4187807f0bde0c4c18a81db0826105461d892d10ad30ee33e868f006e2324461896312d623ac4588017016a02dc02f8176925b17bc2478a290eea2bea187c0a506ea08f41878a290eea24b451582d71a723364249492d814a0ca41b589b51542273c16f8375047a218c5188cd514420c3c514877509b624b461d8d0f092530ee1158732923f31b418a430f944224b40528375047a0c3c51582d70f0a218c5188d39092617e42d6891f10252d2e1e987cb030a120a48fc7a1123e24d61d383d3108228ba48fc4831696061439287c708f31bdc513430f944224b41098aa1139e13b4052832906ee28b41ba897b06d626d411e886314620b7c69f8c3b19aa11e42fc8935169633dc3928a270dfa21641878823123e28bc0b18d29055e120a23cc8631462288416f84791a9133561d383d3145e21043d18a270efe34da23cc1ed089225ec4318a31144a11e45138823145e34a4157849288f31bdc5bb84791a1228ba61dcaa1139e0294194836b136a0b7c1ba823d10c628c449685e319ee289c3bf8d3710ae19c468d85da969712e467e885688f31e8c420870b078a122c23c49359666341a496caa1139e02941b589b5047a218c51882df1a8e123e27687d114560b5c3c28cd9101628943d087b50f6e289c51786f7091e206a48fc0b70166005c02e88b31143228400244939a32120a23cc7f30fe20afc2a1890d094e254c496423d9542273c052836b136a0b7c1bb8a2d06ea25ec19484ed0892084c11e8a270efe11e42f7807f062a0c4c14d84931462105448f88571a961a3c4488889006e28ac51788c31a0a25ac3d587a9120e350415f87f4923f076c6814493814a0ca455089cf06ee28b41b589b505be0dd44bd847900fe0c4c18a85ef0b8608f45138449070e21f4439887f145628bc512861109260b7c03f831503b6289c3bf8d1505be01fc1898315053617bc513877f042634fc65b84b9098e132448f8c1d0b762a7409e8cdb19aa1b4248fc8530cfe10646ae891d12da30ea249c87d1456214c0ed877f0892337c68a4479814a0ddc516837512f62a844e7836b136a11e42388329047a289c3bf8a21126a0b7c2768213169628a448f8a311a4e28ac4488a250bea215c42c86830d02104c01b8d4911860c3c4b588b1002e02d402e8a9d0dfa1c94249881a9a4f289c27684491046349a6a4c3151a671cac03a8d329a4f28c45168d3f05be28bc6948859052634143d58c3b057e25b44844d05945e1f943f88d05107d341e18a872b199f01d425c85de923f112448f4b4b8efe136c39981db03fa352248fc2df123e076c5a54c3b8f56349a5a5cb4b178f0974156491f9a7e214c1c383150e4e0c44395814700ee1bf425c8005114a25a46a4891f051a)))) (q (q (ReplayFast.packedGroup 6 0x13dc3ef88550e460c42364c9211a0622dc4b588c30d92216442b84130d0200da364c5f11a0622dc4b588c3107e0b7c49080ad184a1b2401b87db0ae628a427e876f015e33fc39745cb9542273c11e8a2d014e28ac4438a2f014a283c4488a250be221f451882d70892172c5108c0f0cfa32946548d1b136a0b7c19880ad1a06058c6908c469a37029c515887d14622a844e78887145e08f451680a5141e224451285f10b9628845a384130cfa32942248ca9181e24841e68b91104e058c5138b610da2346401b858f1082232c013895304e2259457987de8b972a844e7823d145a029c515887d146222445128887145e029450785f112420b5c68d885910ae104c3408037118a25b445c85cb136a0b7c1988d0d1a06348442183c5004e0e9c2a3847d02c61b4a690c64d107a009c13982f89a372a844e7823d145a029c515887d146222445128887145e029450785f112420b5c22485cb136a0b7c1988c251a1a02b40b1847d074e210442182fb05f219343648273004e22dc45e896b12c6230c475803702e615cc05884fc815b17c468682df06623094490821316c200dc46288c312da25ac45c89291162340c3d08d19144e1dec40685850da21b4c42a864d107a12a418982fb015a004a254c4fd09fe122c2544d198f5a1ebc0134d0d8c9e34261e388429a07210441f83c7078a19340134c25853e0a741884921882a1ba6341885a8b970b5c1e68b910b961e841ce8d0b04ae097c12e817b1a1a00fa2e5c3cd144a20fc32086451446342c555839d02f614b431a86a71a85029e55089cf047a28b40528a0f0892084c053832906ea0dac4bd89b505be172c3748a2100fe0c4c18a8413082a076c49086c1111228bc02f8add10ae30943478ccb913e2bc256ec415082601fc2fb82130fa21f5c514803715f623243b48963144e23ac3d1817709e1248603f8a2d0bee28946a5867d0fa2174c5d38a288dd3172c11e80a5141e029c1ba897b1542273c1b589b505be11c4194844904261ba44448a2f118e23e642c8413082a30943d5805f15e222dc45c896b12da230c4848037057e162c3fa405f80be0f1c17d48c786d61f4407d8a290ed220a2374c853145a17dc3f28a2511261ba4684477d88262b02374c59505be0ca43ec87d10fae28a467e8167006e231c4b488f90dd21cbc39681db09720c5405784fc8dd328a416f8329042608c43b48737144e12e427e80af01620c5417e81b303e1172e11e8a2d014a283c053837512f617dc55089cf06d626d416f832908920e1c518887f144a16542e58a2100fe0c4c18a829b0dd219fc33d89208dd31b442e98167097e24822e5c0a5141e21fc512823d10e628bc3be8a2c814f2a844e7823d145a0294507844904262b7451886e91442172c0538889145e328c42c885708261a3c01b88c5118625b44b588b9120e340c3d18af1144e209c4da8c6d85be0cc45f0c3c7198a210a053ca2d0bd628c43f28a251126165433e83d30fea1b4415780a68b972a844e7823d145a029450786e9144217ac56e8a310b961f643eb8be10d8222245178ca3006e23144b688b9129231b415782d119961e843d18af10f2a289c0858827005e26d42a982df06620f1c68acd210e35332e42087f7107e047c2c88651004e1a1c2db8271078a17344da84ef104e1c445134c6d8fae1f6455089cf047a28b40528ca3006e23144b688b90fa231b40c3847d193e0e9c1e68841108626d457882df198b047417d4c6d941e17ac109897b003a01fc19e82451ac6076c60e881906292f8656e8a310fa228a411e8a2d014a283c3748a210bd6172c3f28a251126165433e83d30da2058c23e82af05a21fdc3d0839d0f2a097c3968ccb1a0d1ba656e8a310b9608f451680a5141e1ba451783d3111228942f885951a121f44514872d19fa1cbc27184e102c62ad466289519a0a00fa374c5cb15ba28c43f2823d1076224c07d86c10b8628b455089cf014a283c1098c6d0f461eac5138827136a0b7c198885910ae104c20a8d150dd20abc3fa858b006e2314464896d12c622e44a88af10d260f1c5f088429a2b19c43d18a270f420e9c1e883cf108622fc17c802f0c8206640d6881b0e3618642a98d0f8c6a288a636c5cb15ba28c43f2823d1076224c07d8aa118da33ec37440fb8fa228a4396872f09c613840fe81f9007e0034350817f01f6319604d81608b972b7451885cb145e0f4c4448a251a1208f451680a5141e17c42ca83d30fa228a46328a210cfa1b440b1847d055e0b4411787f70f420e743ca825f19961cdc683c49b09c931963e88a29047a28b40528a0f0be2165467e816318ca11f2682cbc7073d33f636886d30ce219dc3208a2318eb18d431c852d198d22fe3d5884305f20bec0df811d11e622fc5784c2590821fc461283c7078a164455e4af5804e22fe4a988be8b971f9411e8add1076224c5188a2d1542273c0528a0f0892084c63a8a210bd6328c67e885910ae104c3478037118625ac4838d030f46289c4138769136a28a416f833109862bd42e58ae3196d340e42087f304da0afa67ec5eb19461b0422482130fb21f443eb8a29006e1da446288c9144e25b44b187a3129223ac420883f074e047c0bb84f112f6061c23e82af045e1fdc39b85910972194467bc68719db16dc2e644f18bd601fc19e80b71ac6174c2e784f1102a) (q (ReplayFast.packedGroup 6 0x28ac3f389348927288440f8d5b19d503ee23780a50e7211fc1bb8a2d01f6283c3ad87550fbe28aa07dc0a50e7211bc23f837501f6124c66c8a2a81f70294237847f06ee28b41ba886314622b841b589b51542273c16f897b06521ce424980fb144217bc03f83150626076c57d4ae18e7228a4543873d0fbf202c3da8a2688df029439c8aa1139e11bc51582d7111a28b43ef83a7079a0f4423b83cf136a327c01782df15c2283c3aa8a270f8e20342ac8d1495c316a4332880c8fbf11bc515888d145a224416b80a50e721f7c2768755144e2b763da8795101a24a62bb88f98aa216ba3efca0f014a1ce43ef8a29073a09742e547df88de28ac4468a2d05ae029439c873d15c2289a237c0a50e7211bc1658475047a28c43e88a290cd228b43ad85cb141d1b26256849c8b970e7412f85cb0e5919a639c872f0e5a2ad427885cb89b213544a8446f814a1f9c49a80a50e722a844e7823d14621f44514846f01f6223c5108a2d0cd20ca41ba897b0bde172a334c0a5047a28c43e88a2908de223c516874f144e1d6c507873901f6288455089cf08fa209c6aa8187136a33444bd83310b9701fc6af446f847a1f94052846f145a224c3a7859f9046289a237c0a50e720ddc23e872f0e5a07f423784f1941e1d44678446f89b200fc0a6839e847b1f94052873910f228b4543875b141e21ac397872d03fa136401f80ad82b20e7a053c5b71441029605384f106ea167c51582d7014a19a451740a5815a167c51582d7047a28b40528a0f09e20dd44bd836b136a2a844e783290b96029c42b86710d9228943ef83a707a211bc1e78843005e1904463c5ab0de11f7e55089cf014a283c11e8a2d0b9613c4194837512f60dac4da859f14560b5c3648a25014e120c0c2817f0cca1f7a059c05d01651f7e407880b0b56169411a802f007e093c14546c98d9228aa056c59f14560b5c2788375014e02b451783d30906124c5a5880f0dca2142056c59f14560b5c11e8a2d014a283c278837512f60dac4da8aa1139e0ca42e580a7015a0e9c1e883cf108200bc3d087df101e16ac51240ad8b3e28ac16b84f106d626d42e580a7047a28b40528a0f1542273c2418163015a28940c28665101e0e742d5877d84ae00ba332c7b90f7600ba2cfc0a5141e13c41ba897b06d626d455089cf0652172c05384490426167c3be8a2f07a633fc51288c7030a19942418851055e1e843f948c79562214464c889f84ae0e723bec2df11f1167e27883750b96029c3e88a290b3e28bc334823904561cba334c3d30906124c0c28ab10f2e214412b8c988b3f172c11e8a2d014a283c278837512f60dac4da8aa1139e0b7c19484491076017c2c58a250b3e231c510459f80fe0c4c18a81db15b9162e3eb87d91996248444f8d0289e3029c3348a2509e228ac16b847f074e0f4c1e883cf145e00bc2d58c41108113c63348a25047a28b42e580a71542273c0528a0f0b3e26d4278877d055e0b443fa87f30b161e8462388c386620b7c42c8413082a00dc462896d11722f8457848bf823a210a3bec4f11542273c11e8a2d0b3e26d419882df0cd2289405380a5042611fc24283a707a6061c517801d1a3a348c4208a27117e1da469f8a2889e3167c4da8669144a029c3be82d109e228bc1e98c990902214445bc185156113c63348a250b3e26d43be82d105960abc2e587d114521f5c3ec8aa1139e08f4516833105be029c0528a0f042613c43f487a30f52289c3b480fb144217ac6518037118a230c4b6896b117224a44588ca9002612a2278c7d10fee21041d3848102c606140bf8187005e00fc4bd852b09e21e543df8a268efb172c3e88a291542273c11e8a2d0662029c052847f116e0f4c51080fb0ed234422cfc669144a08f451685cb014e2a844e780a5141e084c1e6882708fe120451382cb05a2058c0c2817f030e00fc017897b1a6a34642788d1d104a28ba278ca290b3e159c3ec87e909e214ac510869d09c6160a334c23d145a172c0538aa1139e029450785f10cd228ac16b847f090a0e9c1e683d307a20f3c0b189b5145e00bc16f8331015a0be4420853d04e62484686885916c21df2642cc85006d19a655089cf047a28b40528a0f0be2172c05385951a3226d416f83310cd21fc43fa82af160611fc24283d302c628bc3688681199519a655089cf047a28b40528a0f0be2165468c89b50d82172c05387d90fae33f415782d10fee1e843ca8ccb145e0f4c4288481025a15545658668999724846868cca99fb12140b18cfc9a33029c1e6847f09020abc16582d10fee2aac3d0814d024200fc017852b0f29172e2e58a30996f130c65b4cff8d820b7c4bd84490b2a1fc43fa82af04de2c0c15f890912da22e46548a2f07a6124a654c05f15e1311e6b08a2e916f0b7c23f8485074e061c17c897b003a06b403f8cff047d172e43180a79542273c11e8a2d014a283c0538a2b05ae21f44438891146228bc51285cb06520dd41b5897b136a1b2636487df8be2343416f892104261f7c42c885708261a0401b88c512da22e44778d191a42210c1e280270a8e152c36984ff015e02c418a82fd032606fa3efc2df0be2248451580ad0fbe1a042b685730d9613f441e80b105f51f7e16f8c250f4234345158037118a232c4b689531172259468c8d21144e210c3bd83c5101a009c2c2854b0d96) (ReplayFast.packedGroup 6 0x25b446848cb92d623f2464c96b11e923064b588d68e03255c38045c1928e170201bc8cb006d22f64648036804f230401348bb9176009a456c8bd004d00164568004915722ac00248a7914e0012452c8a50009332e3e88d3a995717ac6554c938dee324a5ffc34117fd32fe1bd8d5a99731cec65c4c9186c23242619c741186532a643e886897af22245eb4ad984f22b62632c5fb0bb12d2e2f78c1c9187205c17481bd0e1922e613b82dc8b9705c41a084548b1704cc337848f805a0fca238c01901b5119629b879c88c3167428b40a5814a107c210803f08c211c423282d70ede20442bc872c88cb28ac2388461014a10744e784231462107c210803f07ea123c194837706ea11941b589b505be162c512832908ce1dd411887370af2138c2c086130de5162e16f83f50b1622e4517448f945611c4052841d139e108c518841f084200fc2478a2d0b9628944618825136a0b7c19888b987ea22e4511885b06221a1c0ed8a21119b138c39b48c3814a108c5188a2f145a11c4230841d139e107c210803f07ea230c4da82df0662119c3ba8769144e1e8c61e86411082216c1d3867116962332461c471014a108c5188a2f08c2107420f8421007e0fd41e68827144e1e8c461883f10b619043388b4b119a1cb25a5c57909c62b8637886eb030e184a45cc5370f2a1e7c558839b0cc218f2247c47108c2029420e89cf084628c41fa8773103a208441c89b505be123c51286090bf625ec510832f15ad123e5178a2b07ea162a238c47108c2029420e89cf084628c420f8421007e159c1fa85cb144a169445c8a2d18ca2d2c1ba836b12f626d442c82df05ae28a4570848f1022203c507877b0f42289c37b870b10b60c4418984a10292327e03b8a9c9697029420f8421007e169416b8b4b188d3196052841d139e32fc19e89b512f60f340c38b1c988f19944074b4b87a2061424348b985ae0ddc40f87831072202c41086090c0a00741238245050e345a3efc181090d19a62bd881089e30fd42374461814a108c518846111222894334876f0fbd118605288b9145a19a420e89cf07ea11843b4882709e226d416f8467974a1cba230ca2b0b96289405283f5083e108401f8423146219a45138889145e1e8c230883f10b61cb432086711695118633480a5084628c44448a2f08ce22e4230841d083e108401f83f5107e216c3208671119a2d2e2be84e30f3e28841cd86870c75233633887370452233451086871543288c49ac5370c6923362ec85e10bfa028402983071051231629b87948b9702942118a31083e108401f83f50b95230e26c8bec8b17162c42c48b9911e28940528423146219a43b987df883e108401f83f50fbd18ee31d8a228fbf2d1c39684e314411b9e5a38a2088df11bc5144669814a108c518841f084200fc1fa8471112228942e5cb4710b6288433b8a230a6e2ce41cd879e8a5b006428e44758a6e160a238ca29014a108c5188a2b0fa20fd442c446f961e28aa236c5f90bb105e6209885881f7006406e40a581f6029439c817908da283c2378a2910c628c42388a2d0eb61d545158a2705ae202c40887c707a2120c0c2849317aa323a238ca0f0e720ddc40f8839144e1cb43a88a2b05ae202c40884850dce15e4647446f814a1ce43a287490e7e28ac5168a2705ae202c1bb87c707a211fa236c17901f6029439c8aa1139e11bc1d383cd07a626d4517847505ae11b4515847110c628c42968a2d1642288442b868f11862102296cccd1ab628844bd872f03b6335223ac46f079e0f44017817901f6029439c8ce3145611c44318a3108ea28b43a78a271642124c257872f0e5a07f426c803f02fe121411287bf0e35124e5128477981e288223ac377199a124a237c0a50e7211d416b846f08e111d60bc80a50e7211fc1bb8a2d08de2b820bcc0a502f20b5c1658475145611dc2968a0f0eb619a4516452d814a1ce423b817908ea11ba23bc17905ae11c651580a514522a1c39d87de861f1e4c31e417981f6029439c830f145a05e4507875b0e9228ac514887d112228c45128857181e19c433b8a2114462f54397872d08e207f40fc84e108ee00fc00680ff18c913c61988cda88e3215c60786771442288c5ea872f03fa00fc113c0ff073d05e655089cf061e28b4052873902f20f341e8847108ee0f3c4da8c9f005e334c51684f10e7228ac3a78a27095e0e9c3df871b0e5e089c69644f18e7228a4543873d0b52289c3e3880c82f305e4052873908df1cbc0fe85ca847b1a1c5114179847a28c455089cf061e28b407d80a5150e221c4488a2f144a05e41b589b510b2215c49084130d0219dc01b8a23118a25b445c8d030f420e743ca852d073d05e60528a290e7a289c23e8a870e721ed41ce8795101a097412b85770b5200fc0bc802e847b0c3c51680a50e722a844e7887d10e628ac517823d0e9e0e9c1e683d108ee0f3c51389b5005e327c42082df095e1e8468a430f814a223451584f1110628bc1bb888f103e353c68583a7119903ee052873908de03ec16b82d114560c3c5168a870eb61d3c5078a27126a0f4401784af0f7e1c6c578c2230e5d24d616585ca8fcf0484240430f814a1ce455089cf06ee0c3c4318a2114621f44514881f0e5e208451381db136a1d445078d5b19bd1f7e6788a2c81f70294237873901f60f441e7802f19c6))) (q (ReplayFast.packedGroup 6 0x216c32686831c4136266c489989b3719346cd4265832a099412540878ba617340278086816710344c883fd081e10441fa82e1076a382c2fa8c491a1a210463e82fb0c9a09cc02e80b3157e22b45f58af510ae2a5c47288cb12b61f5c07687b1072606cc1254e0b932a25bc1b08e1d0bce382a70ec3b5189234344208c7d0c9a09cc7154d89979238c470c834506520ff420689cf13f625ec6fc8a211c3a178c6c4883919e21ce43c08771037228ac51487a315e538ce02185bb0b9d38ae55f8e2b152d387633e83fd081e10441da8c491a1a21043268e33157e3872719c7af19e138c65e48e191c5f0d1c5164e2d835e092a715c6811bbe2d7c714c64d1ada1b42059c40f081a104417086810cfa1b1445e8a9711ca237455f8269072603b470080b29c2f273c4bd8e171441386630b8c490c9a3434207841105c20ed463e8d911c4206bc57a8e190725389e63e8d911c4b06bc55c4e238b76012c2e74e2185c2364417d88ad008a23940764e1f9b222afa70ec8e9152e2d7c0b986d09c37216417083b505320e3a70cc9050495385e3018da29c2b076c65c4e13903e293a708c78110712d0e3478b429c1f15cc2e64e0d8d1e2e0a705cd931335382612583929bbf1a046ef4bc9979226d2703cd350d9538164e087d1137d380e37d86f911412f265e48a249c03012c0454dff855e12126fec1a904c137ee189885b164b01d45924df986f2180c64880970bb60c843538df7884a00fa6fac3a90b9537ce50683f713c137c604b8b7d8c022df26f7c4e3007d37b606f86389bd70a5414e821a9bd30a645604de790a218e46f2c3a71bc7037c1c84de1862630946b780889bbf2d7c3654ddd8fa228126edc5ff0a3d376612a87969baf0ea46ddc16908a92f266dd8cc1179228ba6eac011043d373600884fe979328c41708999145a0d1c4118a2703721d5c6e483a707520ecc1d889fb05fa016c6e686710d061a046e5885915520fd420789cf152e321455f89071ba628ac3db88510cc22f245654dd38f4a37462c987f097931f9416a82c3090611fc10d836103b6062c5e483269b9726644118a271b5228a46e588510c7218d43e28ab101e603dc29b87930a72076400681ab1b9f080c01f4da983721bdc61987dd1b5137361a38823144e06e4170875705fa016c6e483a913f60ec41d983a710b6215c208840f1b9621443d087b70e221c3451586f90df61f5c54b8c85157e228447385930a9201740b986ce9b97213456587950f2e18c429b853904ee094412a800d007e2f2402c4dc385c20ff41d48dc29b9306e463e4dc783721c426e2ca6f0fa229a26e1c2fb0722114c2e58455008a0434158806111a6314a6ddc9b51b7628926e0c4db1a2d36ee5188db71b7636fe33b8a229b7b0d1c6c8c2e11b2136ee4cc8347144628bc42d88570822103c4118a2703721d5c63e83a707660ec41c58da50f421edc3868a2b102a1f5c3128a971b73190c55f4da58f2a36944284db79b6228ba6dac7d1155136ce25c8c5e9b6320745164daf8b2a17cc3654dad8b7e22926d5c3fd10b536962908da49b531c3c54b854b157d369e3d9802712b9369632086269b47025c2ed4da18b7a206a6cfc1e303be2a6a6cec6431b37163c3654d9982c6120a6cbc2bd08a536561b08d93812e0c826c8c3b11b1f06d417c4d8d8442087c0c981f29b1728946c4c5e5141d361e20683129b0b1d943964d838af216ba159c2b30fe93606208840f158135fe03088a711a935f60748ab89af7234c45d4d79868a31f26bbc04b0c5529165278a370ce629126bac85b146135ce170881a9ac335840754d718276012c08680ea9adf236c6294d6d82e635ae45688ea9ad326e433989b69acf28946b2ca230ce628826b1c8e702e535864708a969abf16dc2e74d5d9aba0d341a1898e9abb26541a389b09ab7216c6aac3fd13f5353e6a7833b068e26b26a7c98f066226426a5cd0b139d258e1d48962949b29346a58a430d0e28d26a5c6770cfa28ca526ca59148219cc5264d4994aa19145244d478d623516359803e9a8315ec2c0851c9a770fdc69cc3af08a534de12f8cc69a6b164c2c68ac09a5b34b44c8835112e534b619e833b12dd34a624c863c9a4f0d4400882209a47054c0c54d2184061cda68ec9dd13e6342c53a4d1b8cca1e5268cc03d0afe1e7c4ab82609a2f1db43964d118b0213aa656ccad1a2134561fe840d139532b642d8d0b195934464f18b991391342e206885a980327bc4ec82e7081a0e3a35cca63135629ac4f086f718011ad635c803b0d69340e3fc879499ff33fc68185f10bee2602681ca130bea25e267fca55131217cc50d4cfd8ea61d7452f4ceb949e17d44c14cdf949e19145224cd3813a0c82668c2db0506333613b879692db172418a496b8f2a255c3e74949834e25224b4c1b915ed258e170833f18550cce1fb833308a5256629c849c92af1e5413e879e92a705c41a5845a929309e40e8494785ce0fdc1998ad4928706dc57948c385be230a492c41d166922e615088b8804f24940134005924a001201bc953006d22ae4a988aa9277254c4a148ed92a623b245ec963117922b64b188ac914f258c45348a592d22292478c96911e1236e4b488da91a725a446948b592d222d2380c96d0e0123fe4b6895891fb25b44a448f592da24ea477c96d11fd235e4b688ee91a3) (q (ReplayFast.packedGroup 6 0x81c2ed86a11bdd021e2f580869cfb1cb441187909cf30ff473c45c99b5627e442d8d0b10ae104420787d71c9622f446e88eb0b91387e6d58a06979b2d7c2b884fc8b931d741a382e1002217dc5f98e1f02ee164405b8bcd09fa01e42e481af1036067c10e4e75993a39d444a8e779cee39ee1a3833f141139de73b8d559aaa39e44fd429987220a641c74e798752365a73bca6d068e281c1d48dc91046297273ac889145d39ce2fc8aa29ce3135400643898eba0d1c1708e1f1cde29843b3872f0e5a076c25c8389021a28fa1c4c34705c217bc2e685d3102a01e40d781a307120be2737c1b90f4a0bf4386805d1c0539b639288150b9939ae3ec88589cd3399c6cd8beb1b5f19343d4883e9b37193c1dc884282cf16542f98daf1b361b4432781669ccf0edc732c7ab1081398e14a829d043d39861db88409c7b02740064e31881e10445f14c9d993a26d26fbc4271bed2e5625c8b949c4318046d14e1b8dfe077c3934e179a9a2afc0db8cba9c2722d445d4c9d809e28c2451c6cb027e1b4a441c5930a961fc225dc4bb1cc1220637b8a6a8dcf0a4c10f404f8dce013c70b899f1102223450089631c25220670b8a531c2e013c373888114ae0ed442087a31c25045657a8905076a0b8408a4881933e0e1c441888114020ea419f8c9c85332d3442c81af028a0a644514e17933238f402786e71c42386c42d867d0ce2385c1968e309c37216c1a28e1a9c430ff44fd888d18770ed44208c3b1455045657b8e21022939862dc85cc9cbf0ae43d587f29cbb1f641258af51209396e57a81b91cb3256c3d84e478972021a71eccc1009d38ee3ca884b0c69387e1a28bf31c3d059e0b38ac09c3315e42d94e0b9c8e18d2027c04f145937a64698060933b324401f404f944a013c059c3471331013e0278e0b133a185c059885b169a1a0c6868de89c17013c70c8e3b1c15386670c8e3c9caf164c3654d6b8d9a1b2c09d81730b2635aa72ac5e50b2a30b408c86d0979b00445e680b700ba022a727c5230c55391e0ac863c9c5b05cc45e88ea9c0f1b442a286cc9be31d840088e469b87081c39b407980f222842dc881b092b12542e64dbf8a421e526dcc201063d33160f28b508d87000c26741a185c21b0a08ace2d0725013e0278a24821b1d9c590404f8dce013c6df899910b60ff4207841110ae04341a28a2f145a288c4fd85f5110e36f451587d717e6392c55f8d350c861b2a086c85b07fa215c5178a2d144627ec1a3888714561f5c7258dbd021a191c6dc410d9a16273c42b87d1145225ec5168c39141e04346f88a7a821b216c207841110ae1f5c45e88eb07fa0b840d0811507660bea027c6e7009e04344cc885b07fa103c2088857198a0d145178a2d13f636f44438a2b0eba1f5c5f98a97157e15342a488231b8e289a662c85b07fa103c20883f510ae342c1708a2f145a25ec4e789fb068e221c1b08a2b0fae22f44758d9314f636f40d086c3876633120d0c1731a6a1b42086c9990d861a0434186710c820b840868345145e28b46de8dc30c7227ec06f8bf3110e28ac3ae8e0710b20e543ec8249152e23bc55f8797049615243de81af03421c3c5134e0790aa392c3f887018a9a2afa086c67d0d021a0c338864105c228b44bd8a21068e36f46e1863913f6037c6ab810d139e10345548b51184a0e540ee88a2821b025c2ed8601003e043217bc3a90721043604b836101a611ac6c9404f821a352c4cc86810d06185c170804f068a28b44e78dbd081a2aa45f9831316a2309403b81dd152e238447780ed1c9d013e33e86810d060b8451689cf068e10345548de106262d4461280010006010c02781e5152e0bf440d81b90e010436373810d05ee266442d83fd081e10441a28a2f145a27ec2fa8dbd110e28ac5f98e0685ef266434086830c2e0b841a28a2f145a17d46de8dc313f6221c515875d17e6395442c87d9152e34d447088ef0da60bdc17e81b90b3d0bde1a282e100ba02c40768391072a0bdc125819b043939563408683081e21546428e5497e70b841d98bf29cab28b43ae8beb1ba6167a728ce53071d04364cc86e71ca2216c42b8411081e0ff45178a2d12f627ec4438a2b18721f5c3e88a0f190a28a46f888e714f60b84366817302160ecc0868ab10726394e12487969ca31b9c33886830d0219f45178a2d12f628841a380970bb6370c2f1860113f6007c5078361110e28ac2ca86d302c6034c6ab88490c711b9e37389b49c9f092c1ca4e4d876e2104134838e85671f641594e4b8822103c54b4e498b1212fc27e4e4796be15cc27e4e458f5e250a6c3c2e71b0d390e42d840f0822210c41f86cb1bbe0edc2a38ac09c830ebc6b1c17108a9267671d899c8dcf1b9c5124bc98722186c42d46e78dce38f45e441159bbe1b3464281151ac538fe51487d1145538f65118e3b8c8a3122373c6e7146138e60a0804b01d938de0a3813d016d38d637b87410e1d38860a18e209c3b0a5c12546e78dce28926fcc2e1076a3124420854d1b22017c6c4c651129722b44a5494d8a9a19444a68d91004d1b9e5e48d890dce26626f4c3b51892210432682e118fa0e3c42c82731bd11b9e70e8e31065a0cfc1a289cf13f625ec6fc86e69c63216c70dcd0d0d021a0c624864d1b222afc70d8a969af735ec0304e1d8c2e382e516834705c20ed46248d0d0722) (ReplayFast.packedGroup 6 0x45c2294ee38c02176a770c7d70d02215a76fc2b5184a1fca5a0c68f16813b761da8840864b07ec21283249db706ec1dd82f89db3104c61288589daf09743cb4ed588060c42769c16d0da53b463ab81b90e193b3e3518ae49d9b058c22a4ecb8df21bec44e4ec98fa21fca199c2bd06653b1e3438b989d8b1edc3ca4e198a36386428f4ec38ee21392760c72900fa367a75fc57f0c793af60ab843c9d771f043df802e9d73079437e83150106229275bc7810a3d2a6e26384c915353ad62d6851c9d67125c2754eb18b5a1bd2757c39f04f60e9270bc2bd0eba1fd22cbc5971c2e2502756c3131b4a10046424eab908220fc1e183c10a8a39fa754c81705f13a9e0a981889d4b10cc1ce4ea38c7218fc0998555005d3a6e1e287af108139e637d82e3103513be37b873b0fa21c943e888570ae213bc42c8e7902961cec37b87a30fe23214457893f126e1c2c2b8848b0a86132c33e85969d1f2afc6f844ef8fa21cec37b87a30fe213bc3854e79853632e25aac87f16a938c60aa80a09be315c46dec14b152d3696189829b0629253602e82e505f501e66d28e910fca327403c8e791b7a28b46f8894c9b7b0e1c41d83eb112228b43f28e9b129b0d1c62481a1076a21046de86c11d3a25ec2fe8a21141e25347478e309d3b181c4bd4e9b876a21043d086c11d3a3a662d68779101139e66d283b51cf237245164e79944e39e47488c9d070e369441d807907d6224420683f51d32007c74d4ea1830e037274dc3eb139e25ec1b08187090a0374140812f07e13a667488c9d070e20ec1f588910b5a273c4bd8361030e121437a828102660fc273cce79145939f63458b829cf332741c38da5107601e41f586c11d3a02ac00d8e911d36327203ccda51d22327403c8e789b930d1c6e44df1876a0d1474c407987fa27ec20683f5112239f41da82e10d820d145168dbd1d1e37c42fc8c4910822fcc57b8857144225340d780789d3f16e44504e7987fa27ec6d2883b1d2232744148891081a0fd43608a2d139e39f473c801b1d363a766de8df09d3722442d687790a3e1c5c257881305aa00bc0c28e8b0de93a666e48a269cfb39f44e74bbf8b4a2efa6fcc5f70bda28f26f8c345145a283c2fb8e8f10ae31246fc8df11ced3696660838b9d2232741c58e99145e28b41d383471b493a66517888507fa0fd44fd87b710a21b8424182d519310ec62d586f4871728b41fe8e91193a0d1c1c58671145e27ec5eb87cb076236966e4859e876328bc442834707fa10341fa82e1074e0ecc1d88da51046289c0dc875705fa0174428865b14461a2c7258d811c061c342a5870e9d2f17dc6e6438b868e3a4464e838b1b923a52749c2d5101d01e62f785b70b9e173403c85731c953696517897b139e27ec4428e7887173a4c1c583a7145e22143db8da49b971a546e54e958b3e28ba749c3a7145e288c442865b0f6e2142748c11513313976132838e98771d3c4d04299833206fa08ac29918760452717c34512f5382614082da822b0a647178a2b145a0ed417083471892210473382f91d0a06843d481af022a0e3c72e8858822b068417083b517d60454465861b1c113a3e62483b5108215341a381a11b021a2c4a64e898a9a396657a8e589c5f0a64515885b1c5e3a2442b4e8b8c823122744c7d71b220ed4624884103421ea46c04e778c92192c6c04e7581d2038c0304e318b6e17ac2e68857098612fc7184e47856a114a14cccc1053125564aa86929b1b126c2be84e49a3b130c5074299853226622e4c6a107131a7401f4299993a0e242e48e7b053236322e4c3891cea28ac5178c9d1c8e28b400f8d1d10461e443ae8823141e3a2442c8aa90b921a2c1a38aa910b21d7451385c9144637245af865b074e39dc3f84e898eba3a142ba87d11d121a347454e8d83720872745c3470eba36f45138dc9152e0ecc55f87a5094a371a744c3470ce20e1c5108a271452288c0dc8dcb0e5e17f40ed8e8798b625ea742c40f1cd539f64bd8e79830e0d842404e778f422142723cc9d145a216c68588570fae391c00f88230eba17265108a27139e1724614897a9c8f208c42b87d70fa2216c20784111a161d745078a29144e314c2f58e7d0b92236c7234e6f9c06206a614c1870bfa30a21c4c3891cf639dc6c6ca6f1cf2282a1c4ce75071228ac5168d8d145d37fe29d896a9b1b327468e8d8c9b972f5c32d8e830c7205fc081805716b13636338859f144217e42ec84b909b6317c5144d1d8ce21a4434786871a39355645880149a3b0d1c6de82e10eba208c5118a270cb606e46e482fd074e0ecc02d88511b961e8442c8dc70fe2150c6c0438989da39d464e8a2b1a3a29cc1a3875d10b6342c42b83f50822103c4ef87d10fae314c54b8a69116a2c141c4898b002a061c1b08dff1b19347664e83871aaa39bc4c481871a393a0e32d86950ddd347642d8d1d07ea0d84240848507ce2b14740c2a119a139fe2cb8027128939be42d8d0b07ea0d1c4bd8823139e061c51383611b920e9c2404d55945a1d7442d88570fae167c2e4c34517e60b846c88e4b1cde360214cce7b0b92355414c4e1f8bfa368a14cce7b05c229b450383fd0752364414c8bee8b9339ec36083871c3e39e450489f90b9225dc42d8d0b10ae32b41fa8411081e1f443eb8a05117a237473e84b9010e27f42fe8097064e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c43d189eca0e3015c081506d9982175440f882110f241b2837c86b0f2e056c154803ea0db20fc83687a3137a2f94501506d93822f94503506b90d60aa43cf4c718dee31c22eac5d5144941a601f800d014241146dc5067903a18fc31a812715a619ba832d0610c7e18d409390638ab619ba830c5770aa216ca82fc3ed0c7e18d4093855f0cdd41760fd831e831b06340c781290032036282dc25d198d416609783f2a0af10e44315055885a10dc50583a913e9414e358905189ae1762827c4eb209b146c28e85590969412e43b9046a09326ec5528a00a08f1a7c43050458876410e21c803ea0830064123503f8032091281ec09f0bb53e1e1738f8687170bc41c54fcb8f4630ca03cc2f100f1045610981149d23214c748404f85e2013a63bc3351f9519ae1978c768ccf199c015866a8717214c1c54079842601e208ac853022940ee3a58ae69d230bc4748404f90a6013a7dac5271f69363e19f8d8e9c9317947244d278ec2349a722c7411c890c961af83249c0305047004dfd854e37f27f6c57d1fd93de60d38f789c63015c71850398a3615e428f50378f463f327b1c0571ec5318e219839f064e05546315035881a2d42819c3bf186f0cac61b5031874e3dca5fec16917f940be17c830105ca0182816c05d05f93fa67358fe8a05700441a58220a05310cc18f5027812e0d6c19150258d022e0a7c2c4031f0931ee0ed8c7aa047179c7a15021834e074a80fc8b1002a087a5b1cb630a2d407646a8060a037097c3cb501981060c5280bc1ff012e0c8a80ac1f7063d404e0038070981b0fdc60650118c660e7a149c45508b60a4c160500f90fa40362118862a017002c25a500985be0c52803c07b016d40161e088409fd71bec7f5496792ce1f8a801c42917b140063ee885905363fca7ffc76b0e593ff6137827508b53fee2a685470da53fe613682c09fef1a0c7fac40710b53fce37b87269fe31e9c5f54fef8cee2e627f6c49b09cd3fae0c9870c9fd31f643fa4fe7823211527f2c3bf05be0bea7f1c5b70d0e2fa27f0c64b0c922afa7efc0070205318e63180a29fbb216c7edc1470b9d3f661e0884104de116a7ebc337062d3e0615a8f809fab1eac15d87f29fa714847a041798fb205e27e8c07d0d22173a707c5751c1d3f3e413878a9f9b0ebc420456b8ad615d43f84fcb88062b5a7e4c5390c6908c639b872d04621e4260dc75d18351fbe3f786d09f8f09bc2294fc5864e08c41904fc382020e8a45fc3c7117e0c027e0c9410b313efe080863c9f7b104c3ec885c9f77037406d8053015130861a38c209d671474759851e9f73126c3ca4fb7806e23ec0f74fb58f7e1e527d9c41d1f66048c5554fb3904e00a420e8357060e0c7c1ce839f035204840e9822308f93ec61d789c89f5f0b5c4054fad87ce2ac24b6c81912d93eae1918f3106413ea6004806c9f4f097c3ce4fa587aa0f5c0174967915e259a266c67d10ae17342b984cc9f4710d44354e6b852639aa7d0c83f10861ea41dc8bea9d8339b42e685d30fb620542dc85bb1d813e7e38287b09f3b158c099802e9b5b16f46d64f9b82420412176c2ed1035358631586230286044c6b04f998ede2ee27cbc7ad180d3e5626a87329f2721cc7c8c42b10c53e3e42186c508a93e3642c8b4d1e7a0a5454b4f8b8b5a224437a4f898e0a3aa27c3c40d17560c4275fcebf0c713e1616f832b06213e0e51c8cc513d13e0615d8ac09eff1a1c42b4f7d8aa614ea7bdc12502053de613c82609eef04a42414f75825a062a7b9c331186d36f62b58dbc9bd7066c0f849438cfa1b2a422c3bf108906de37b81b7128637ac7b94f718ba215c42e7494395e6250c7b84f739b3e2a5c10d826f157d37ae0f18deb0e4d06de0db8f7183622ae27b7c35f083a32d27b6c1b305c60bf27b5c3671ed31e0c41c4f678d0e36aa7b2c0111b9a3ca427d4f6382aa028a7b0c76f16dd3d7e1dd81bb06013d760ed8075064d31ae34c8c6a9eb70adc0db821a9eb3025c6d185e10c02139a7abc3c31eab192c4214f538d1a216a7a8c87d10c53d3e49784a69e233c441054f4b8b6e3d2a7a6c4a10df21c3a7a5c6870b9d3d262d288089e8f22c40094f458d0e216a7a1c5b70ce6173a7a0c7a10f293cfe356886a9e7b04f409f885a9e771cdc18e85e09e730a9416e4f3786c2025c5b84f35812e17f45ac4f33886621aa798c2ab04153cbe43e8c429e570a6c7954f2d833a064c17c4f2b8522114a794c5690b353c9e369856b0b311fbe3f7845a9e4b18cc3cd4f23857a3c862ca87f49b1f0eec6c74f1f87760be478ec26b08a51cd60fe87349e370ef40b784549e3309741d24e139c26004a78bc8f1037d3c562b887249e270b7c19583129e230a9c3cb4ac984ba2b22787c3bf08a53c3616f832b080202141894e25836a3892785c6a318d53c2634784bf0b993c1e42d8b4d12a93c162fd85da9c2322347084f0384121cba780c2090e6d3bfe32088429dfb1054189814910b53bee2a4883e9df301140754e65878a399277bc41500f60c4a77ac78519b113e627b84f90bee004a779c67710b618941fa80df073d246e1e588ad12352eee4438bba9de306842a68d889d4318247504eef8c661e7a67cc3b519f13bb604285ce9dd722b448d83c89dd30f4c1ce4ee7879a0e726ebc3fb1bad1ba620886e896ff1f5c5bf4ee588b2) (q (ReplayFast.packedGroup 6 0x47ce01e8446a3e30b548ec51ef8c7e049c0ab8102926b24d401f51ed85c20bea8f5c9d7067a260a8f4c03f0afe3efa8f3c5e10bb2180c71851e58bd6283a8f1d0710c6d3e0e4e88f83133547864f48e91136d0bde17082f6a3bf00f421e51dd912e203c3c451db80ae028a780c7731e012a2e54589dd06562822545ca7f15154766443880ea3af049483851c580aa47121f7c02b005a0fba8eac1c70515474e12c81aaa3a310d48e7c437007d473642d885923761f448de51cb85521e5a8e4c891101d471e7e68a0ca38b048c08151c3993a27d22f2ca85143628f42f28a54a3830b845c650e3a1c6267a896c429225946fe53b8a3f0cfa295a8dbd1b7146d46f6528867d147146ee5388a3b0cfa294a8dcca3d0cfa29528dbc67d149d46d6510897b0bd228928d9c2df15a946c63568860a35f2a944fd51ad87ba00ba8d5c559096146a62a28d88a34f03e409783a2a34b00bc8d1c5311a3546863cb87b90cca467e7d290bea33b056c0aa83a4a3370aac222519982aa015c0545197805600b41f8519583720cfc10e5193912242928c8c73d1fe5463e204840b152d46360e7836b060d05260a480b6876322441d8518b8f461c328c4c2cb230f1094242518585ae1dbc1225183901e202415082770ef60b628c0c4ab0a3245fe2a8849ca10b070c8424bc18b5a2f028bec5b70ce6179c2e6517b8e5a1cdc3b48208a2f31d6c15e8c0aa2ef072c18351758bb2176c2719173812a00fa709c16f02e2384a20dc923083545c63b4872e9afb038c6be4d97869a365a8b7c2ab041145b62f185d8a2d70fb428c516980ce01628b3c08f07092d9e5b3821aa25710ec352886a9a8b44ac358916710be35141038327218e175c6905167a256459635886b3227b410c431512ba25645244358439087637ba895c86b087210ec89e8def001a44ac8b1c31d0e6d458607f803ea2bf237c075515d887600fa8adc2cb047d44ae01f84dd22552c060ff8b00a2b3138400650c7a18e455e8a7800ca2ab138c8a9c42f086200fa8a8c427084a37ba8a7c4e10e6d2cbe1af8b2ea29b10741cf514b854a203a8a4c09d0bc1451e408880905060b628a2c8f11175450e43e8866a28314e43ca513f86b232d289ec205119a00fa89dc0df0c6d44e61038def0bc1149e29385830ab212726f6cb3b072219046f64f2989f63ca427f513786b2417262dc35118b544d63978207175944ce13f82daa26315e4272512f840e10e418f512d91362182895cd470bc1432634d90c8a2530b34406512785460b6a892c36116e1448e2168862a24320143fc828a87bf0f841ef802ea23f076c0f2902713ad447631c863501f23c3e298802e8e030efc7878455154a2f941378f8d02321c026b1c34f1ac5446e4ab8dfc9fc30f6c44f4fa19f4225dc19b89729f430d3c19e89ca9d4f1bd475386ea9cef3a147f08e770d171f5c34588569cef10447338e77190a3e827f0ce851cce216c5a6868d190a2a5c7f08fa0a233006c28b50e187ee438288bc25b007d445639b872f0ece1392889c3fd071d444640186eea21f0f441e7802ea21b1d9c5d6510b87ba0f6c0175109883a0c7a883c859169a2f8a7e3c2751f8d3c761388f1ca20b44144d0874b14b5441639e87571345440e13a8eeaa20341f44e1882714bd43fe1ce839f21fb095c87dc0f9005d43e639e81bb15e609d417c50f78eda1cc626c8730a1eb1bdc39e870a984f0d946134c518bd63142879c28503ad43c634f886aa1df0d946c950ed86822532875c6af007d43a64508abf05c6363a873ca710806281a872c74d102e0c52871c9d503ca2942870c337160d437e37786f30ab616c286ec289050e0c1a86dc8d111d143665588796961b18fc586863521af049c83850d580a60282056c15f0159434e201885ca1a30fdc19b8c54a19f0aa4130474d83ca1d343944f6986ee22347b450cd8afa126c29d50cb8cba18e2864c531005e1974079863896031dd458050c7813a0c9a862c039007a139400480a2a0e3055483850c38ec61cba860c7670e5d42fe07c83a2a17b0fd45a350bb909a2b2c85cc2570f2d42de58789c09767025c5d950b58d3a414281fc785207d42ce19e89aca163057c857c1570c7142b64488faea15707940f581bca153164425284f6a14f3aac63950a5830e1bca583c3af05ce2cec7e68e6716a20e441c7854d02262fac795819b160d3be63148623028a3be2851c78510254286216909f885600fa84ec2d5090d426e4268e931931426658a88508137026c006509782b6016284ac40f16d1424e173881aa1230234006508f906620b4375508b86c6422a846c4ef1381422e0ae815f0641422613b82d8988f1b6c0c28c46a10f07ec5ec508583f2090a841c2070e5d42060af872f0e5a16045b2507f850a0e7283ec82113693b0e761872ea0f714e427250798f0216b43028e110dd60de41bb801b20ef3adc28e8497179d1cfe261873f16e941be3c086050a2941b64d782e7135941a64f889ed13263f2c4f7506793da06e44c9506582b610f282fc63f0c6a049c0814831903e207441085d90bb62184416906d20be4194833857d1fda126c28f886b02b62d94822803f05520a944188091003200340d581d9050e41ba418c5d9093615f42ed8861106220b440f881d104241a400d8e31000e090431c81d70aaa41d6014866ea0e7) (ReplayFast.packedGroup 6 0x23143bc877b0e72185c0a489e7193a1b0456a8b1f14d2268c4df8c491dba0d1c6c88ef0963f0c2430b8b1f1352265c4c7899b076a31241708e0d081e1e5c1248c010726215472581131956238471c440f898621645c9872b081e104437f8fb6963f1e5c1248b1f136a30045174d3383523c42600c3b505c20e3a58fc07913692b563cb824915aa29a44df83b518012b564cc8d4f19122c7c56a838f135a0ed48fc4b1f881a34ca1c5c6ff1d71052630b85c3163e29a44fa89a9143a27148e1838b068e1b048fc8f35131617dc008885910b62d343ee89551e7a052258fcb1f13ce327434a87950a723fb48a4d1490bc2027c91c800ca6170d1c1a889708dcf078c3734b1fa6162c7c4f7530b9a9e327434a87951fda17642f085fd00ea38c46c386391d1626b2699c07913592c7e6448d4f0b86264c4e481e515aa3bf418a841300ea34cc3ed8795117a14e47f688dd0bba2c7c2f092390d2a003430a80410156022227dc4fb09fa150c2cd530982d62b021ccc71307314c1e887914ca60b1e4c1d1530390b6215c87387d125514bbe1e7827d073947a68f48adaa0230b3c15643999046406c8a0800d25de23141cc91cb02be00fa1ccc7950a7218b4298839920214bbe08092fd15b618fc85c91cb0a6214dc01792ef007d4c0629c800ca5ff134c24e52fd82022b6c757839f0c7e482409985550cdd4bee07f92f79d5e4bda97cd2090a1d4bde751839e8a1f1bc428786eea5eb2314979ced7007d4bbe0ad92eea5e304cc1d152ef82620162976d20922394bae27385d8a413196490452e98bfa464a83fd07f03a14b9e46292e7239600fc0ad87951fda1782973d05b007e03fc8658eaf23494b0620f92c0a5cb0f1442152e3990a241c16141af835e0b8c0ef81a2a0eb00b483a51b3867646ca970c63f0202094c127800d09ba4b7e01f80ff0c7d4b7655489cea5b728bc5158c3d144d4b663d6883e8e2b1c541f687949a2b34546f952d7908628ba96aca2f25a748344f352d1944a165450752cf933207944e752cda21e0e82965c9eb16762802964c6a70d5600fa963c697258b1a6c01f52c3873a0a8423f52c1859e120a938c35f24e22f62888d1110dd94afe19d89cea57b283c2f88a2497f3273c5fc897aa57726d40dc8998a573280c5cc89d695132a2419b833b13294ade13b839ca56b093c1ce52b38af6203a958c2cd03f60ab2957c87519150e661cc8633254a0e9412b825d005e04bc00692af23d140468088794873318f41cc879ca55f057402c521990fa486287dc6350c72154c87d52ad81fe0e9274fca970b763a7a955c32d17f1474e2c087369b9f373c8e950e7a1ce276a570c89115c14aa6502840313b14a9e129802ea54b097c1d252a3a0022b028e9d1d3007d4a8650b85eb14714a7e27789eca53b081c18f5069a53e4a74834529f93ea29a45378db513bd4a7674889c1137e36d44d651e3a3c6176a834d069135d362e6c58a20a5371f5464252999332251c4e751fb908647ec4d78be513c549ce8fd9273135d4a5e049803ea52b36ac6ee8856a52731644d85229900e121205fc31f017e0c9a6fcd2291bf217bc50852918232116a947c9f11d222702946c057001937ce6f989f6a51727bc1fe8a04a513057494451b98806278a53ad1b914e94a260aa8636a4af495c42b5183a3061e5a91dc2e7067648ea943d11703554a164f5867d13d137766ee8a06a5070a041f851d78d2a18e48eb85dea50348dc3558638a4ff1a6c93ed2370c7149ee29b86970c6949e61c7814301d90dfe1bf823e84df1fd413787f0a4ef28b451085ef12f538761c98e1d072149d6261872aa4b300fc07b9258a4e70efc4f144bb9aba47ec4208843071e15341fb89b1132a27e425d8e268fcf04943f35271845e11f2583c9e71456273c4fd9261160d3dde0978f76a4df03dc006526d928e2772935c47f09060dd46795269a28a06f2933ca0707ee276a930d261139d499617389dca4c700fc690800c80a7014c006526187ee27ea921ca27248628ba92fc2a70e6d4976198834912e5496e4f68aa913ad4966928802ea4af31343e889db24ab342c4f84c4d93de342c4ec488194c62204626525383ea06aa928c2510f2d493e07e800ca49b00fc8edc1fb063e0c9c1b291daa49707f439b52499b8600fa923c4ef140d49168fd8840a48728ac2778a28a483278c20189c8a47f05fc7c5523d876a0e4a91dc40d15a948e688b8796a46f03cc07e9233005d459e193831f22ce003291ac635245e18f2919cdd9001941b651f8a6917d22872644cc8920d9080618f800d040200fa918c40d139d48be0ac91c4a45b209464e522b9d2600ba914c97d0bd625e2913c2cf23914896103832694ff29fc54589aca44727942f889eaa44327d420689dea43f27b41fe8a02a43b157c31a521b93ea0ff45055219859e203a90bc9f514e626a44ef8a0b06760fdc8fc521585520a94145521393ae0cc44de521184ae1e72626ca6314e2313453b520f8d52218223ac6ad08e947868f08a40a41b2cec4fd520b86762b528f7c0090a7247ba904c65d005d47ce01d91f2a40f27a403f8974a40b32744f3520393ce28c474889b4a14b21fc85252018c5a1e52232c25508ca00fa8ffc15b02ae47f602c800ca3f70ed41d789b0a3f327d44ef8a69198a26a28fbc9ed1676280a8fac1ff0e6d))) (q (ReplayFast.packedGroup 6 0x4a8c4df52d393d631244dd5233935e4cf44f740fd8ce248cc83a8fc91bb2003431c80fd24a224d2919d2d3246507060e08255051548ce3388fc9246618e493d80fd24a200fa969c1490c824b4c4145351802613fa9a7c375030e121a9a0c53912ad4ce600680910bb54b4e10a92f1145e072c1698c2305160944462803f25a622440bf8b1ca62f03f499c52f18ce24bc43dd8a2f0f424c5a99fc5311f4d4cf668692a2a5e319c499e933f223a19c49a492f104be09749a0866f0a624d3631f934b820200329a0c13101f218fc29b800d212f4bf484b803ea5e34bc49a0866ea5e303e497853498a72231476b92dea68f00ac8d2534582620c1a9a1c0f90c7d47760a485370b5e47729a0c5310f39467e8cf802ea67f41d47e48adb24654cf63388149042a20a499d92ec842f16ac10b533b87aa0b4c12b81cb05154cc64a09330a673231401f494582024bf459c83a50d56350a2ccc027157e25142cc4c158fb613243924599952e166460a4215842a28b299bc357063d4cd620f9333884200fa998ca970b3205a4367532f967627ca8eac25523a94c9e29c92fea64726bc7688992a35b3cdc4d74e35a21e43fa4a9c95300c136a677d82c320024c8210aca29042a05243c68da91c6a1edc38a91aca63b15a439251ada35a1edc98e89fb110e2c544128851193a2b2c4f38257242218c41d1531d9b56279c42d83f51d3946b63db85310b52197c2b25099910e4262792c5310b52159274ed0ff1fc246b271ac7b70cb622142d68851200a2c54407879705420a0416c4da98292289c4cc8e9d1c6a08540a4878d145e27ec27687e50e72458451288570fb63bec722885b2636279c1fa87dd1e4a26d46868da9263a105453d85f5139e36544bd531b9b363602915c93f0b31468e8878798a2c300ac8d14e9d9c6a08540a4878d09da1f9439c92f9145e28941618efb1706216c2038a97190a24fc98d4e3582921e342d69005042a1ce497c8e350d2a3a745c1885b145e27ec77d8e45112243f40858d81157e279c54b80f9082a4c1c4e750fd8cca48aa792c3df21fa2aaa74ecdab25f228bc51089e71df63914706885b07ea101c54b8abf0216199401782571e4a3aba71ac1490f1a16b480282151c6a3a744fd50fda1fa0e7271ac7391b564be42d69005145e279c77d8e451706216c1fa8407152e2afc0858665005e3764757825702022aec006421582921e343389327042a4c8c71a9161245a27ba71ac671264638d48b0922d132545863db932504ae0f6c4628ed722c20e8a71ac73925f21bdc338932310761f9451286810d062a5c47f8825193a26d495d89e71da238d4992854b04c61eca996c3f507fa279c7f09324a65705c42fa8ffb0da6150c87a53299fc22b2a10ac215145140163dc8715042d085610a899885871ebc8024215842a4c9c0a4878d05860cec1a88671144a273c4bd867d1c422882161c7e5265228bc7228efb0e724be433884ed144a19f4340868314422a5c6428abf1162241c49f864f0586166442181170da6178c2fa801512f6087c6d192ce84030d5c26b84d31bee0802994ca2f1c8a3bec39c92f9144a4c863408683152e2afc32783c310854c5e41f8641223908560a4878d264e1bdc6178215145d4be60f187dd1fe54a4e7d290fe9fcf153438542158e72085274ec5ad11223a743dd8e929d3b00bc0c292f8842f1ee429886590ac9085677d90011c8a16b436086f70ce213b430b8215042e0d341a889fb12f63a748c94217969a16b410b8a210d222a5c55f810b0cca37c44fd88911d2648249904df187863f9c4214217969a1b0433886170b8617e49498955262e27ec09b8f3d139e11542ec83a7075e2d6426b84d313ce0274006803f085e34ba10ac6f710aa052c7f98ae71c361c942b88df112aa00dc6a684c71536171449184a7103638d41778217042a105a77dc7ad1df643d210ace451d1e129c1e18e3525ae085494853278292289a992cacb22394c8e3db865b110a16b4428850f0dd604ac30386390c6a05342988b1503114c86017931f8a621592949c8910b5a17e494986eb0f76482298ec027157e251454b85991e7a1b42617c739093e30bc38a531b957e1664327816f0d9d4c6613c9020a62f07943948ccf062d354e2b885c51aa54c560c38bc0a6270f4c428531182420622987c5ad0bf21baa986cd4d094d4a4e44885ad0bf21a5474992090dd536a63ed8da8a49b10741ce51f989a600328e1c97b0bee283a79acdf706413bc62d5802e9d730d341a7896e8293208c0a44d9193ce31644fd4cb7a52626ba0a4c1491461315e1fe87008403334c100440f811e00320a4c82702910e6637e872482930e640a4840f0efe480a3c7ceb90a17178428585da881f05241cc8c5713ce1c4c8a0878f0e7232dc1fa8fc51d7238fc1098309081e32dc1fa88571b2219c462486410c6a231431c8531246e493275cc09d013e0034725c8c52471103e5348a1d14de28fc3e88e0d081d32de42c8cb705c238126c8c9bf136636444db4dc5824e18fa62bc1490732315c6449231196d3646347840e996f21647028dc5076a3b743d08e5098af0e644f34b938bd6130c62b8cb6963f26d419889ce829328c4413814895ab03dc31c414987321ed43bd814915aa29ca27dc8af128a13ea56ac9c313e60b841da89a700f239420a4c3990f6a) (q (ReplayFast.packedGroup 6 0x28a411a8e1504d60fa40958125025e3a8c07d8ab302ba180435e426b850a0a0411f42358fa200641b28b63195e18044f189eb139227a433e90d28383016c9aa884f029203f43c486070102016c0e0878b00324dac9aa87390e2a4d9c8858a290fa208d41f48183025e037406a836500ea32bc4f189af10ba272211ac7d10dee0a041428cb918be076c25c823f23ae0d9465789e3135e27a44e48c15098e100c5718c6e810303f4515405b83824dac9aa80fd046a226442887a11562042c1878a2b010228144df928b13de016c1a183a91d9902060a480fd0f1213b43c582130e721bdc3e8870d21ea1fcc3f88cb918be09ac14885431fd615a42458beb11762afc4648cbd113a3214478890903de132c04081bd057e21762018c6e861f03e418790be846b07049b59355029203f43c4878b145608d442e8183234e1e846ee937500b728144df928b13de0d0c1d482e105f6016c6f18134a6eb052407e87890c0e1e2c00c91ed8fa21ce43f8858516c537760148c2fa23a1a5c34d8ddc96c71ce437b87d1185e2d8a8d3c85d030600ac3038019228249ec93f8ddd234e0d948f68a05137e39444f751ed8fa24db28d3c0db01ba00fc029825b0f2d3776623803e90bb2ac48a0927b0f2a14c4017927f22260a2c1edc251007d08d60a480fd0f164d549b587890c0e006439c81ad15b208d486c818301ba016c8d387970f422bcc50289bf13de0d0c1d491ec83834dac9aa814901fa1e243c58acb0cc24dbc0e083db050237741b2885d26d9377600c823f1456217470a8a0518b227ba42ecddd145507069b780fd26aa2b2c3e2866102921e243c5801926d642ec9b98ddd22260704145885d047e0d949b6485d81fa4d5456587c52282196c0a487890f161ce40ed800d054e0844900878f011e3f141fa8ff3237a2172889c8b921b137766ee87d11c0a43644f7824907520b848895373940e270472889f0a6e31f1485c4e5187fa0ea41708e50a6df4d54330936b02922b6486c536d995e279a9b5c82526a94da6303837100d6060c07d53678b4e4c7a9b2c5b30a2d4d8e138811f0a9236229acd3590dd94d569aa8a30a6c32e74534535f94562e74514446d8d2a11b28adc42523b507d60fa915aa6bb097c0d5535b8c9a20fa9a9d353144d4d569aa8a28a6b3141c2ec535792ea25dc59d898aa6ab052451380fd26a728ac2778a2ea67728ec2778a3ea4d70f4c20f926b073d4cb640d931b85f64bc6024806091f3203c47c879aa5d71e848e452a3910e214424381810f95426625c8b7284a7094c0e3912081fb03f45184e9d84ae0e8a6f3c2a1101d311e85f80f905520e7a3e6c2cf188d17063e683e510a11286887841f090508561b581cb047d03f625080fd042a379c2e091610f6e279c6d5909913f5379e42d83f51d3a3f849a34d5ba21621422e0cacb0c5a255a10ac4a101fa08543c28d5b10b60fd495186350a62279c9968d0b0b81356e9518de71ab512862508a2c9bcf196c565865f0f6e379a250c14901fa08542508a26a5a7037c17b51f186be477680a8cd30019379e8f888c50b5d36a61d4834308a5128633887850e72477496987390f0a477433884a11b5246f2250c4a11bcd4b9e508867d1425379e33892a31bcd12863388da90f0a1ce425092d98cfa28926d4c7b70cb622146d488510c720494017827b84f62b12969c5e31bf2179432d88851b524444375818302fa1694919c02f007e094486c51dd945219c495191dd0b8648cc2508de78c6a14c496c86710f6e209495188550c72037c4f389b505c20bdc6f3888713f5128650786712546197c33092d309424b6642c83f513ce4cb455485c193f64b644e744a195961edc2ba87dd1bb228943418acb04c61bdc41d87e50c2e22f4457895d13ce00340208825136a0b8440d85c1094212f438584f70b1e1eca96ccb1506be2eea951c7b726924c941ed82d304ae07047e1800ca4671edc32d888524f621447e4863909ce04942f092e720e147762f192bd0cb649ec7e492eaa197046414950058f5e1c341388840972342e401740fd945a05244148a2f0292289c5148b9101fa2e0c8028efb10b628944f38217263540165c880fd042a36a442d83f51cc2356e6ad89e69cc30b5c1b5889107be11fa6d4c5ab20092e4610a823901fa216c1fa934725250ede32692d881fb03f451642398f764cea10bc7af1cc103f60a48a2701fa19943dd87fb0ff21e849788739021619c410b8a2f13ce210441f83b7144a1a04341864d254628a210bd2090de2048431c40fd8292289c51792f101fa450433887390472085c5c8864113ce36a40068e4b026e28943408d9b0c9a28a44da9001190a3c3e74d8bea9723210c41f8275246508e607e8671042a085c11c8b911b5318e431a80f71e1d2e4639c91410ce228940068a291c9636a431c863513f6055c0a6853107be2e4211cc2150f0a4bc407e8217228219c439c86410472210c41f82750f5a279c1dc8a250d021a0c3ca85311fda18c4017813100b2432c95191bca197024430a85d88473190442182150f0a03f410b83a70ce200340e191a50056049c09883070c7e0dac11c91dc842f1c543388217241200bc56a867124123f2438a8217005e00344628fc90e2a085c91c923721954cf64488b1ca5a714e468d5233908620fc3d692d30d021a0c9198c490772) (ReplayFast.packedGroup 6 0x2182289c43509d334dc006414989d20754332810b00b61fe490787b70f42052439c8aaf10c219c435786990a261e142f29245227a485a2f2c9ed13de1bdc99145138bca143c5348a61141627d450e89c520da28fc37b870d21ea0d0c17090f90b7216ec0d984a51571143e92289af154a278a274c1d50f6e052432091fb145d124e43e8f9088eb0ed46e44103a4de040a1bfc8610d5a16ba0eac05b06fe07543c2847510c21ab4357803f059a203c47c85af04a24d1a23ac05b04d60dfe02d814910de20a2135c69910c1075602d81d510fa08da0eac14900b60754135837f15962b343cb90b11c96433a1bfc149105109ae0a481d5234a03e402d826b0d5e1ab4979427b9a860e72135c05b10d62cdc8e841d580b600a40ea886f10c21e54316827b10a1075602d90b91bb207541f5826b2362218443186af242a00fa135c05b18d641d485c83eb1bb207548908251159e21ac85789348293016c13587f9046e0522148c42b202108de28988632362427a0a4c05b104a052413587f9241e1ee43dd86650ff61e8414887850c1a0dfc2498a0f145e21041d382370016070c274847510c621843578b65250d08de287920f1442218c43090cf0ce21abc38a8075046e063c7778134846f0dc411b80d88e2b32ac514450f80d24c0491a44938f761fe4431886123621abc316879f222e433a11bc237060d0a4639c805b104a052413587f9241e1ee43dd86650ff61e843c684930a1e213c00584b50e2a485c42083a70522006c3088898852301ac42e830706520d6c90b886313ce0fd47e68291140921760d690210f3e14dc4319045242e279c5138fcd15e62812427d20f109e006c308885d096a226628b8aaf09d5213e427885d8a721e7c8678862909f01ac00680f700b2023c90b878f93ce1e267e689fa8a1f2094320850f0e2b415c43191b122b9143e41f921689271ee4332837f81f24a4c5648437236200fa135c14900b609ac249887d0a26392c1bf878505ae203c287802b155e16ba289c42d0d5e219a1bfc05b0292124c38a826b0f1a3c941ef87890a26006c807802922820dfc3cb451380520db403581810a251e26249871504d61e34792805b10fa43f42d1887d224615a684f8862892709ac0a4805b0ad200ac8a084930f0a4af43c4862f801a01a4937800d0c72016433886a900ea28842e98d1d1451124e02d8797092615a48a0802b04d61c540a4862f0f12006c3c6802906ff433c1bf462f8ad2016c2499141005609ac31787899c961abc93e462f80d649bc0068059011e28a42e2c9fb2532279a1bfc05b10d6218c5988d1110060dfa2b4c26b00b6143e8d28dd9118a1e549288539001a4c5c01f86af0c71124e135805b092600ac01480f92526467c56484370f2a097c8f493008927469412b91a084d7052402d882504d641d443e84930f2e1e5431688670a1e433a289c87d163a0c1c24081d30a1f10b472544938846219c3178aaa84d727ec51781490c82016c59d89e704d600ac093813321fe2b2446291ce87d30244006437f8c22145a148c9cb13c633144ca426ba0ea46920a4cc6b00b503f63ea8ff305221fca040c7d50fd2228c54b405b946205245138a2d14521ce40a480fd0f1213b49aa936b00b61e84558810b136a02043e8826b15e643d44418c5f0376009c2458f4e84d71f4457990f50fe2317c0dd85430ad239fa092c5f51449016e514849301fa4d549b5812500b60dfc58a8851111209aa1bfc49306fe22644288a2b22161f446c8437f8dee0dfc9b987d118be32dc42b89e71ae639442e289fc86ff450493f92f480b7049402d9355029203f43c4878b06fe0fa4249c5310f290fa638a83e9264e4a0458a8a2b0fa22ccc46286390a1633cc718803f239649c21f4c88926ce17e4428910b1b950dfe0a480fd0f121c549939355024a016c1bf889910a228ac3ca87d10a624a048858b330c72142c02b8f7a86ff1c5499393670d2a17e493f863926224d62092d35501fa196c092826b87d228aa092d3551596052407e87890f161ce42e1826b05a204942898a2b0fa2029442b8cb903b61f441bf81ad047e0d7c96e89e686ff317c2b886f709da2bcc38787a50916132c9868932861f095c7e1426ba6aa016c9b5814901fa1e249b790bb145604942898cb903b609ac338929513cd09ae07e935502921e2438a93270cc21e2c3c7911306fd049690080fd02921e24092850d0bb104960a480fd0f124d54515865b0cbe09aa02dca290102052407e878b0f124d5402d8125061e18041f4c7d109250c3e040814901fa1e2c3c48019061e1e848f6430f8102052407e878b0f124d5402d812500321c543ca90611b66145a135cc5f16c612e467785b2824b0dd400c865b1112061c303850f1d061a5c34d8fbb231200fa02dd355029203f43c4805b14ce29b4504812504d62b1c187426b8fa209aa187c7152216197c298933f263e3efc283849d0019049607e805b14da299c3e88a0926aa049444c83e915621984187826a87d303f45368a670fa228249aa8851217609aa092c0fd14da299c3e893550cb6049455887c5185e09ae62c89f2846b00fc0e0c25d074504969aa865b26d6270c07e81490f121c549b3914124f649fc01f8ed71ca227ca02dd35500b6213c07e81c10102016c0a487890f1600649b59355118a1e5483085312216)))) (q (q (ReplayFast.packedGroup 6 0x2d6651289fb1c8225ea036c06d145d258e44585ad16b220e21b7c821138901b6036810312c60dbc2fd8ae318ae223c410883906520d8c1bb901095c721dc430436f92c601b40818c57111e3f0c52d8a5d13da0dbc67a882120fa3b347458ae3214133d652e8f7b1f890dbe52e888f0c0a33d441c8a6306de0ddc8344fc39f8628a283bc88f0c120de441c4fc380da315c4b1888f145613bc4308a3099eb223c4304c579a3a258e036896319e92d665ac86f30dd604b40a7818896b3222c2d68bc10dd6034483b4963911628a44b1836320f20dbc1bb837919123f0c5ac8a2092c7279c19489fb12c641f48258c571461258e4f38a27217a279c85d8a2713ce0dcc1bd8962a17b0d741b3896299eb279c0368103111620e485e86090c0a007441081d7144e20846bc41d785ae091412381a521e6075c243828719e942f60368103111620e4304907d15da27ec4bd8a310682315a857c3f7215d42ee4fd897b24c2273c51090af85ce0cd456b406d998241f403689e7144e33e4515406d95da28a4517806d104233148578a7114c633e44e350af80da4d4a5c6c32b0e0101b6410806d215e2e344fa8a771416486c4e292d30c712e36518882100da42bc4f389fb136a0b841fe863901be2e32091c67d1b5501b641090bb144a42bc0368103111a20e42ff86390c6a3efc7f685e1013e41c43f384250a6e00fa036c103111a20e485788210c7218d4510806d0c1633cc518920505ae42f4242406da40a0b5c29885370b5e204202ac055024601b2857d0af111a42fa857d0af217f190496a50af9042040c85790bb86ee4812857c81305ae3a7a6abca0b1bea2712409c8131aae19ba409c5631025355e099812d090d204e2ad88128eef355c0694103820620743bb509f993a27ba3bbca290206207c3bb4e83936a30cc4cc4777945e289c7418777213e42bc515509fa13e3dec08150afa15e279a68ecd1d144d42be3d192449a3b34744f34e8ba0fa3a2c662509f8eee427a850d0a11342045453150a189de1e8c61989aa9f8b3f14531905524b53efe31c86351fda479a571cfbf0c7249ec2d88ae30072456a84fd353146141b69478a70a0d313bc74889bca0ab29743e88a62a08727d453b8a571316282c4e2921b1be940862b187cea02341a44e3906914ee27dc531896913553f9e92d8a629f8b13bc5184fbf8a62196431a4cc5998a27da7bdc87910c13b3643c8bc4998b4a7c4f847779452040c5768a31145e040c3bb8a2702063b346628e8313ce1e0c4b1c999136a258c4fd4cc593ce040c3c08b5910421e0c7bd8c891f7e3f144cd89d1198a25f27e2c7831f8726644e792cf136a4aac4bd4fbf91161e043c1801f06f2061c30480db0de63eec0ad92289ef73dec3c18d79933226d495d897b076a35e27bdc3630f021e0c00f81870c12036c06e9111011e19740384f4f8bda25ea792c1a500193bbe5d1899a9d9b040c57687831d3f20849024e839042040a662c40d06723312728c009014134ce91889e696b317ec5ac85d91fda34ca6f1c5ab07bd376619689c29a6718d486b863e851707341454b1b87ee37d2081c103145922a601d91de851f10e4435413988a61154147813911511c4e439886082071c4c02d886110d621244238e3b0c723f2455790b10a62496491c8102952b15247f34a7f90fe2c6a464c5371bba482431a471380b6232438988c5104e378c430886b0f2a21fc8e589b50a6214e474189f5007e34cc17092371ca2056c82a8a7f1bb20bec54a800c9d07016c430887f029200fc8958a7f160d394690490c90c69385630891189bc723240a4805b1bc61c4c430886b23962ccc44d4de38a6e1c4c3ca4ddd8a6e255a6e5d12d10d5372629b896a91932324430805a919323245174b6385ce4342464c05b16c621fc0a488c914ca296c502903713dd371601f80931f8933be52e89ed140643844eb48c980b62d8c43f88c9029233ba6d9c15102b6036a677c86b0d8233bc52e89ed140643844eb8d33a256410a677c61719de347651587a30f1133be67789f120e62d24420936321e934468fb8cef907e210c83987a3075e281a65eca270f4628aa65bc36b03860c1a657c53115a531ae215886a96c7016c0a488c916c621aa617c2d108f92d8e850889a966710b401f48f993e23f3450348c9829218be29b88c512d618b62b1863482930524516437fa4da299a0a4c14900b60dfc41188c902920dfc02d87b51f464d243cb88c504be00fc25dc43725fa00321bfc1491046016c47c869902921de435786ad09761ed48b0837f0f2e48e48c18e932432098225dc05b11f205243bc877b0ff221f442f86990d522a1435786ad0ce21e5c3ca9239049234cc29c862d001a010401f82511442279c8d28a2f021618bc8b38c890976273a47cc1491046016c47c886a95c718e4378814d007d23e602d88f910c12b3e4f392cf16a2273a55cca29259e2fe247cc05b02921dec3fc887d07ea23148e587970492209c4da88f922ba485a47ccc0113cd23265678ed70cca03e456448a38a6e21746e28aae84a70f5412948998f6e472a42ec665118905260a48a2c909f0fd443347fb8e520c3440d471592c6266211bc1b917dd075617083430752375c40d8f2d1d3d05260ea87f9046e05222f2c1850de108de11b805a8293016c0ea87f90292199407c8ac9159e) (q (ReplayFast.packedGroup 6 0x462451c4fbf930a261c27789829d633ac4502485d9e7a1152418c5ff01fe4bf4952800c8bff00e401d91ec86ef0ddc1b385ff10ea483a2ffc6a9106220bc90745c58076469a1b3c37706ce217441085c50bfe48c47b492048b8b20841bb885d00da1a9c1b39231240a223416b87830b893e9e4df89c7138a42344de4c47805600a43e7485d86ee217440e83671f7e17fc2ec85db09ae134c623825f233a3e9a623c00d00a6251420f909690bb207491e8c4706ce0ddc40f923110ba3efe35386ab1f4f00fc751c41f20b521761bb8fbf20ea410c7d3800b04be468442e81d909ce06ac8f3820f1d4607027d3cfa70f724d240064fa786ee3e9c7df523d814a0d9a821c9450202108420f8b39007d3e9e33780f9260218fa623c367083a0ddc1b18b71013e311c353905b007d311e6238367083a0d8c18f8e35005a14c488e85631f4e3c42623c37706ce0d8c5b8809f083a334c91e905d202a00fc006853309ba18fc31a80f9103a19bc2ad858286cf311c0368671103a0d9c83e9043235e1e844f38d152487394c6005043995a29da1b3c821188e0d9c9024813812e0da44094367903a208483e8377188e01b435586a706ce00fc0fd831f007e4964821924323950b36166926b83f6091292cc0971027204c6c94c33986600fa923c42f20b5491604f803e988f2084918881d06ee41f462386a70d5628bc01f8ed724871e848d74c47988e21748d3803ea47b0d9c82e92c8a2c317642ed8fed22c146e61898d8723714176217905ca2c338c431f4285850a0762875c28703b13c862ec8fed0c690fce14483f297630a245744aeb812e2ec255cc561096d204e5b2832286ef288491e882b19b243ac40f8aeb247a20ac66c9161145241f455c881d111a0b5c3c183770cd2204c42e911d0c721eec07f92f29573289c4cc89cf065a0b7c7908e1115713c864e786f71e42283a8b0caeb1056336420e91611c6948f6410881f15d620ac66c881d145202944da8a27145628bc7e58998a463207440f91d6a343097c8d04ae98f9e40845744aeb90422baa790c4c30e991d163a28f20a4530ffc15a8458a43316547c087f48733131c1cc48b191622fac00a81b504412bae40f8aea9ba31ea46e8520182d21b42575c81d15d547be15a87f2897710dc25d45138a26040456444bb81fe4a9401c86af097647b629c92de8a27097428985390f3d477e3568f3f0a6e2ab431f90752042473e1cd879a95d72bac8e791d7a48628c28e7caeb105633648eb91cf155e23148edd0752041473e8e7803ea3af10d482d51cf8d5e469a8e6c4b90a2941660568eaf20b201628cfc85b07ea34da575c81d20fa2bac46287a1235e28ba42ec53726862172575d19f103a20ac66c91cd0d7a02b40ac815d02be162c1d28eaf0c7a0fcc097805915d547364158cd9103a469c01f8c479dae1eec332911d0b16311a619ca6314d626ac61987a11dad469e01c80ff0c7218fc2aa858b0cde0e8c098909715d5467e4158cd921d74abc43a91b121d62bb28c5c487054a12028c4d33b146d44b633291c89ef718247dd4eb1a48e280a6bcc24704860a8c1084cd9945a336483e4ce7930630744eb4cd983ae28b244cc899159932fe1bb8ce683af28a44f3881d03ad15a63028eb083af44b42b486990d2e1a6c33882f103ae32fa647c01b1d65075e01f8a2f1462075c40f935283af33c4167888f191e075c83b818706f218243c18485003e10947dd41d78e0600746bc878306ee075c7b44c8f859e1e0466c4b7791161e042d688088cd322341bb82d70cd21af40af8b768b8b2044647880a8ad328a489685c50ad23dec3388a2b173a28c22b4c6ad0d5e21e42b44f7b9ef6279a708c3790c1638427bdc2f1231222345108f7b193a0b5c3c1866921161af28c4c6ad0d5e00fc215918390ea218a89ec32b186e0bec0d98d7e9d071ed48e545c5a25a33042e28a2b13f62a9c67845c593ce17143388cbf93f6315e6d58a308b8b1ab435782f110ea218c89e8c57087a0a9440f8a27197e1e0c2e24cbf901620443d08c8f197e3a0a0e6c2d1039a41028b3c60702fa1bba296c6070b5a14b28adc3fb05ed44b60368a2ca2431e9c0dd8af297271d245c9511990a647326e2d1371b89316e3b08c5a9f670f5c7d950fda41e218c5b588610d6643f2889c87710c21a64351886302be43f65b28737007e0aa43cf91cb0aae43320dbc741036d13362f384cc971b100c5c641d79122075a84bc101212d43ce165926a80f3214c03c40fd8e7603f2878c41f2585439601c91daa1af1d6c605509b9122426a83cc88d20f120c68258830a1a7079487247cd8e7a400208ac2f1022907a637f81e88dbb1b743e648a38d5a228a868c74125f143263a7918aa1531d448544b0d8d522c3285fc43321e129fe3528a7e842b0b4410a41af8dfe06ba85ec2e1247941be8f78fc8976718045d94f9b8b5a41ba7bec2071bdd34561c38d148b83221c2e04a8b85e22a2a6fcc82b1bf105360a68f9a893312647be4f9d85123e72820c375208136ee1fd8dba83d31f540f48726a1431f547958726a0d31f4c54b501196f2280a7e2c7b511893f0e0228e1c80db2074036493192622882036c81f00d9300e2dd8c029ef728c4766ca251746273a745c6091d150dce304837310713a2e1bd883899eb22a44354c57a4c2273c4fd897b066a) (ReplayFast.packedGroup 6 0x284a907cc33142e1d5452d51ed945a27ec4f38a27136a44be11b899886bb0d748974005866e0b9c1fb808306223fac002494b9872395460586550576252a8f4c2af23d91cd63ba8734a34f4b445154d039a06285c3ad8a6488bb00e401e845c9b0b20046c251a590fa21828b0c43b10d544c621b886aa23b1db40a4501d86ca00641664599823a36244568599203943ae3ab89a4a1bf26a43d189a4951700ec29b905e95032a2c54089c2a00707ec82b9003113542ce92e90b312e111c61ba8470a12f10d495a45438a92150c365508b8eea2ee282cc4d509393ffe4f289ed0e7e27a2790cfc90c6a18e429880f30cca48da781c2d3101938d651a873f149d382e6428e689b0b0a843cb4bf994ca27bc01f8bf920ae27626abc35b0641340e3a187491431326e0f58c0298eb0b4c0e5824698cf16144064c338e7a1d2450a4bf9940a43845344bdb89024a0c2424bb1a6ae47ec52b8d5713e92e165c2853909ca1cdc5b282a710c61fe43cb4b858f3e340c1548862966f1d6c50a4ae990d633d42744ab58ea2297a54fc86b10c210ac44d494582f6319a36dc4d50a2919a621c92248b173d8c193430f8a72417a101c203061e1abc21b92fa861f080c18786ad0a2600fa187c2031f46162c187882d10c1162e1018fa302022cdc01f430f8b16080c036800d061e1176274886a861f137c3964203861e1b6c34d806d08ba1dac10186ab0cd2057c07f803921164a9478146db80da0c3c22e876b0f821b6c3bbcbdb007d1b6e101806d08ba1dac446830f0f821cb436d86bd09c213a454f894500191b6e3e092c5059e204467186db0941117640f830f08ba080c0af80ff103a38d4757853115d21e522e2c55f096d117640e845c8b172ad401f4203861e01b42e2876b0f82080c036830f0b8a1dac3e0881d10423a2c8d280f90eee1a6c2c54ae39416100c4ef477789d21ddc01f49458bfe2e123e0c5810e59171640e830f0f82117407f815f2549117618785c5103e251401f420388ba057c101445d88ba373a3e0c06d1042171418787c10eca2ec44a2803f01fe2b8c00685391c16476c3ca4bb180da1f043b285c5061e4b144a2ced704ba1e7c3198bb103811f063e085c5061e01b45fc86bd0e5a13a44a2915897f31f04410830f01fe162e0af8ae3001a14e4705858b073d2b8e0ae815f20b12a7e35e88c99bde1cb23e0c06d0b8a0c3c34d84e9258a1dde12e879f170a4c02307c2a30e5d17fe153872e8b8b207455a806d061e16046c2857f0d2e00f401d88c512d6476c2b091e9153e00321f9d077111e181428e8cbf00350c3e1f988c9061d118e5fc8a20861f0fcc92c830e88bb0694397430f87e601b4187845d0ee234dc976882d1066437c0a8803f1b9e0a1c76b445d861e097c1f9881d00da4bb4014845d09d203fc56283a288bb20c457182871b9d0c3e036845d0ee21d941f9881d223a4bb42d885c508c62b6c187803f1f3a3b5a231c4630019171697680291042207401c85ff241e003484b815100e620b430486f288bb0fcc40e806d223a4bb422e84e925fa2b8c00687c108c714e44b5445d87e64bb401482570bfe0034562830e87e701b42e2876b07e631d4003800b17b630cc01d8bd50e5e2eb439681f9040a06a4898801f088a02a4410888d102211a4231845d10720e8c3bb860e891f00ac2474c7580da17143b58c3312c61cb431f84df269530ce2e2881d07e601b43b58c32956b14dc57745c5903a2ad42e24c658afa304a55ac81f118a14dc8ed86348b8b0fcc99a806d18ca1d943b985c5103a01b44108ab5007e373c8758ed698cb0fcc40e806d186713a42108ab59042469a2e2c3f3266a17140368765103a0fcc55a8101073600347e491db15752ad60368765103a0fcc31f86390aaa14e48ed866f239604c484b800c8b8b20741f9806d09d220842e244e996ca1cba1f9c06d09d21dac1f98bd518650fce274881d25fa01b43b58c33007600f43978963175a1cb426f8579001a07e40d48ab5074a03e41f9888d221e18b440443f38ed6479c64d882107e530ce036876b18662f6c97d803e9867207497e806d0ed600346328c3309364b7c31f80f90e5e19bc15185630ab62032632c6350e5a126c0064c339ffe01b254fc4df153d13a6274881f18ea231499491da89d3207440f84e923b62b8a274c81d09d12b8e41892f289d34bf47e484e884071cbc10181a9255a00fa4b1c57d0e5901b6036837703af1a64571406d86ee20ac83e896303ae1a54036496386ee30cc34a85fb18ca176c9388963111e3c84828803f083e48f2790c6950bb649c47908fed0cb2482488792e1073a107420f9161007e061c2bc86f292c70ddc61986950bf6176c40f926d24621e044b1527181fe056c97b526d86ee30cc34a8c651fda17ec7908957241148f688e8e3498670ddc936869b0d2e19c440f907d247a4b1c6198b4520b548f6938837724da1a6c34b8671246220843c1803f20b60fd442d923ca4e30ddc9369247258d49b6918837724b34bb4745c2570f761e5a3c1c88b0f063a2a88ec02d0cb24472647c88f0c0a32fc83b8c8e9f7f3efc4c551a1a342111291eca4113c2271c335898ca41f1a6c41851ed84920ab28f3c2d904ee0a041ce51a1854a20428cec9ed13de27dc4f884ef13e94626668847e9ef70de40c38f7aa11b095c75d879ca087))) (q (ReplayFast.packedGroup 6 0x29f4512867b13f6289c8d38a0f23da1b4c27e90a90426384a144c005029200fc8b08288861f04944bd42898336001401f8289085a2cc2144c2890292001401f886b09760c3a2cfc0951dc5066e0cd8a2c892737f4397419b82921ab40cd8f3f0a6e37743cf90cf000e2a2a0cdc149000a20c400281490926066a204ca25144228bc4f389cf007e28a409b842d22862a1c5158e6908121f4c94d440985ce34fc1cc8c030b3e22740f6840901060c62249cb3310d5066e42486ad14f6185c5128a2f0336279c4e789fb24c20ebc249484b83520822424c289029214dc71d886085130a240a480051063457443542898512052438980050d5a10f4430884921611d962198f3f106200fa356c6ad02921d944518c828ecb47443b247bd995e19ba3b2c6ad029220c40028f3f007d1abe4308537155a4c9442592108d5b0524002913110d6218401f8537155a18fc42591ce8d5341040d282108cff22ec5f588a50b3e020c6d2467b95ca28aa334c1ff22e1174e0498d568b3f321444e80831ee116663ad875d132d102e2058a6d21d62972205ccfd1876269a0dbc1b714da29743aa8a18836f102c55a8a1a800b00140368149040600e44358861087210ac4168ae8800b052428981b7051e1664654800514422cc4187c3f5145e279c4fd89cf05ce0c3a2ccc149036e2a7a187c3af1bd906de0a4851310c206dc01c803d108e48e20dbc30f10d6218415481b723950c3e01c830f0019102e3a78b36800b170c20580050a263362264c8271389122637b9092800b052428985c3000a29ec30b8a25145e279c2448ca9051e27ec4e79261075e066c249c3371f1d12260028149153d117633f8eec881700142e18149153e21ac1558039007a11745de8b8486bb235c0de4289829221aa002c35d02922b944118a2d000a2a1c28989e70292040c2248a25051219ec146867f18a622d451485c314f600f4513828f139e42ec9308337128e42bc5b18acf0026122460284eb141e006483583f1a0c245aa144c28906bb3e4c4fd42898a2600145148a2d0b8629ec146814908920a2414783f08513052457241df9f022afc1d5845283ab0eac55f41b7a1b2212c56a40058b860524435843905520aac1fa8f9315ca3e8c38e883b14f60a3401e88530c2e28b451289e7145627ec4e78337036e002488a8a270e9e330c002867f0cf6314c01b8b51160a25947f581f10fc632ca002c74f19862e9c00241b78b8621ac15587371f263e8c01c803d20be126c272908b218220948f641498d5e1ab40a4803e835f30f45014149829201b40d881af10c621b443c851313ce27ec5178999036e081c1ae872f136a1d9419f8969144d06de0a4806d035e218c43c89fb230628ac0d889990a26279c4368a2f075e0ccc4e741b18ee62ee20d7c06d0d5e1ab435482ab055213a439b879f0ee241ea0a4c5130d520a2466c81b71f2610ac2248a7b051a19c430b8a25144228a451789e7029228ac54381d5139e329473488df03be1324642840b0b9e205460181af136a44dc4138999144e06c486441af8a26279c5178edd0f421e5c1249003035e2662205c0751c72051c5bd91c11369077e2e685d3102a300c03a8729064a077c4cc4149836e3e4c5178289144a1aa42158a7b0ce221f41678149101620443d085851b3107561738ca51cce39a40ea84c9190a021420585cf19360c62144ca2d036e124c7c984490d5229ec2898671144a28845158a2f13ce329473382891b8612e42e980750cd10a2628989e70d52288414686af0d5a19c44e782e703aa12e439b924b03b60a9c4cc87970f3e0cec3d085390c66118c18a8edd24c601d48b489b483ab174c65380851ad634d471441b78d5229ec28986af0d5a19c41448cd903aa1ef40a486170ce21aa42898cd9033610e43f2828d0d5e289451089fb145228bc4f383af1132167c26484c70986329459d8fcd0c9a1e848a08e4b001a01042cc89b5226e209c4cc8a27069a36ec0db4599875e0b841a182fb15ee09cc2cc48998e921cf43a58a0f144e26643da901d225225ec2c28bf08b3f1aa451084390ce2173440a859e833728844fd8a2f13ce273c1d79261066e0b9c6f88e4d071e0e445a8819b1c4604e23deca7b051a226c82b8bf907e328845158a8707e2279a0eac8990a261aa41448cd914f628945158a29150e07522cfc5d31eba1ca20eac671051a1aa4510851313ce27ec41281d5136a0d0c1d482e117de0bec6eb8e33153606cc2cf41d5944219c473685cd0fa6205439481d51a550fc64fd89cf24c20cdc1738b51062607ac0418085153639b42e687d30b722d8a144c289145a226428986ad0d5227ec51789e7075e21043d0879707e245041538bbd09c90a2628982891136218c8e587a113f628bc7e689e6851328b451587bd0a26279c1f884b905111ef639c875d177226621f8c9fb0e6e370c0ed89cf24c20cdc5a842898a26279c4fd86a91442289441d8a7b0ce2185c14485ff0e5e1e5c10387a10f7a273c0028a26851319c43548a7b1442174c03a8a250a2619a44f389fb0d52288441d86ad0ce2185c4e79261066e2d440ed87370512289c00287a122822094272877523d90a263de90c122821392002c5cd0b7220542e9870b000a150c497894b094d04ae23f8485221e0f7c144812b07e1366642086d1074e3662912ca510e92) (q (ReplayFast.packedGroup 6 0x20941088103012a0244046808f0f0e016c0e78223020a025c1ba801907c60fb416582ab047e08540e1802f001a12ac29792fe87db00fc22384d7079a0e8c12b825f005e0034255846087c710ac829803e84470dd4035818101f5084608180950122073c1ba801904220f8c269851722fe073c1ba822301f60604497422386ea01ac05d822287c700340e181f5007e135c28b857b20a108460818095012e0244046808f0f0a1dfc39c81cf06ea00641f180bb0302084401f892f095600340e181f48423127c01e83ed001612ac1088409842a00ba1f6c00d196e0f348299051110219c492b43e38206023c3bf808d012a1e140e78375003203ec03582230956014c0e181f5007e414c8eb410386ea040c04983e300d602ec41283ed081216842d3803f084a088a204c1cf011e040c41283ed0f0a1dfc04691d7214a10a43518dc487db0234047878700b61e143bf80750a050f8e046808f0f0e016c3c2877f039e01d41ba83e301f5040e046808f0f0e016c3c2877f039e01d41ba801902063eec1f1c1871091016e002805a8207023c3c3877f0f0a02340e7807506ea006401d815b02f6057407d806b044600b41f6850709d6126c1f18103193242948eb410394f628840528a2502061f221f1c15b02ba00e401d919900ea1bb49448a7b104a0f8c555840887db056c11187870f0a1dfc03a83ed00a612ac28b85a70ab615449448849904a140e53d884887db056c111815d0f0e1dfc3c28075001620942818a7b07da145c830855b251221263998a210f933d0c51143ed801605740ad807507da2f3c944882510d60f8a204c40914591cce5298a57149e175461e45038b4e145c5e786ec87c729ec4498481074e2312047c08d039e0064047803b012a209c1f1800b209d0f8e0e78375011e05ec07d808d01260064054c3051af1023e04681cf06ea006405480fb128e209c1f1803f09ae35042688849000e023c4128211048a0b5c23d846910ce475a1f1c1cf128e02341ba80190596410412281c303f61f2404891f8815302340e783750032019c03580bb0a06014c1f1851b09a2134c01f80a9059649aa281c00b0386209c5da803f1092135c82643e380a612ac1ef802f05a225a2046c1cf06ea00643ba8a87011a00fc26c894700ce2dbc59080a8811b1dd41ba8019210a073c046815b02f6003407d84d500d6147428d855904470f7c617802e839f0dd400c81cf0eea4214111803b0e6626541ef422380320dd40e78775150e0f8c06080c50c02181c305803f09b2140c1ef8a8b04460c1a545c3df0eea2a1c01f84d9104e2f7c0548009104a12d424385190b46224a281c1cf0eea00642818730950f07f41658244932b023400684d523011cce06081cf0eea0dd400c9085018a0c1c4a5803f011a056c006847d09aa088e11187328e6313642ce85188a07073c3ba85030e590f8e30080c10c0e178c03a8375000a1cc41f183068e63073c3ba8375003242144ca82cb04461cc24cac775048a07f45d6842d19b91cc6398803f011a3e5400641cf839e0dd430380c1018a209c4ca8a8b10e62a1c0028a9f945e175496d4a8b996e121c24082cb084610b401f8d1910c12a1e43e8b1c932b073c00286010c0e178c03a83e3874e0f8c462c8c5147e295c7a18a4a918b175442141cf86ea030441388c5039e0c1c1f191d6839f23140e7882523ad2316062837500320b5c3c2903f208206944b483df039e006441291d70f0a16a446281cf0a32158441291d705ae20324b4c94b048a11f418e8210929700f401c82cb048a2d9423e494786ea006407d851d0a3606042ac892f87be45dc01748c586ea0064462809109ae134c04a800d176e00fa462c375003223141229041034a1f24648808f03f600fc26888488f93084401e80390f91231616b88251147209c8eb4899a0862902424c00d015220de0e181f7048520c61f685610f291f26275800901511ef60ad84468ecb02340bd8ab28d330d24172902c8cf702448ab4513a2e6176a0ebc13d02760c4a07bc5f11431001607b81d7000903de07b8a2c84d70cd44c440f781ee09ac00244bb8f76333440540f7800a21fc4fd80f70976144c7e6862f8f422312289c0f713ce14dc002869915de4bb431f9341269503de002887b1456001443f89fb000a03dc438851313ce12ec0028699051e00fc21d862f06860d3c4da85d312f518be00286c10c2e2cec7e68e670a9a1e8c6c48a270342336a289c0050d32144c3b244bb800a21c451740f7800a21fc438887b097603dc51744bb8a2612ec01f419b932a0d444bb41498f42210207bc9e7139e27ec8708a2a800b03dc40f80f7029201b4430887910d62bb40cd8203000a18bc75e90650cf618e42ed87bd106e1cba33dc0f7040600140a4806d10d6218443c819b15da18bc75e867b0ee21cbc31c87bda0ea476c6fe87968c5f18bc418467b81ee05240368861040621ac837867b09ca20b4396467b840646c443c8cf485131dcc5b7419b903a03de07b8a2c82031f2440640f782920a240cd81010cf62ce45578a8b01ee1ef2080c67b051205240808fc519051abe3b1872c820319ec144819b0a6e2ce479f91df15de03e4080839b001a199455d467b904619ea356ca05142e3c8c4d1467b8512066c0a48ae50a6e2abc3578713161a190456588250972135c2718263257a) (ReplayFast.packedGroup 6 0x21ac083808f22b219ec02c423386d62094673892f0aae0c1c86e8d1504662bc2699cd33146134561b58cb708fa1e7c05290ce84531cb4114873699fb1e7c67ad0cf05524cca673c02b00520f84035918d0f9d251623e80c9047d08be0fe822f128a00fa66ec98d067a278266dc5e10bb6136c30a4c8782be321a66cc76f05ae090266bcdf7227d32fe51f8a4113d228ec73b8a32995f43343964c9b8f722034641c5510f2931de3dc851898eb443c210848288e3061c3038470989f1bc437785ad0c25312e2e485e0987707946494c2f91122c542404c2790fa2184807857f23a6446c3cf4c1f89b2345a2a2c54518e52fe60028a3297e31dbc1044bdf90fe3e425e1ca270e9e28aa5dbc27705b52ed62f78c4a974f27a417389d097270d6c6c94b859a16171c6c34b25964a361a543c60700322a1a5b1c1a504112d4e0d980011eda0be408d8d7a93ff283400289fe831b00646d18097184e054c0c64b3f90ae0a7c42d4b3986ea2cfa59bc5e70d992cce01f86a310c12cc64f08f7f13a12c864478838961b1fac22d4aef99ce28da574c8a910c52b5601e8444952335045484acf82e217cc3694acb8cee36aa48dc2fd05f2046c13a891a9577004427d457197061f6c2b8872a9537079419d874b0e4e205c18a8311028e1bf43958e1b172601fc0418a9b113a35543734ab585060b72557c5b70d0e358462785cc955b0d0c3804267872a32c4133824a9517377c71686cc950f16b43c2851c932b0b5c77a40e781ce456a4b4c6871739251e3388d0a918b18143c08eb4910316b428b48499fa6188a418c5f916a5024604a80910eee00323e4c5d70e59062626d87710e5904b637586f3025a06223c3c88f0c0a32fa3b2c67d0ce61cce4f0800513a507561d681d4839715fc0e546bd9aa231da35bc4970e591aa651880050c5918d64e58fb113bd18b666b8a208c1737cc68a92408ab32d4490383168a3316ac404450792fa28d460f89fc8a0734545a844d18c1e2042230c6a11e090fb64f889ed18be27ba1f1c07f0bd23d0a1b3c7a51fe10c0e4f08a6b03ca4022158c48b0995088e6d1832306421a8434e8b6483eb114c22a82b12611073e6fe879e8397057404740a989aa12b428c408d86ea0064046850303ea1dd45439085044600bc05482d7230a41040e5803f02f6034c03381cf09aa3c920e5c5a90e62158440640a98a06088c017801903ea1dd41ba8a870396019c3b2803f0e62157c04680a90c0e136441383f10f82016431a80a5020d072e2818223005e07d41ba80190eea42140e58e7103ea0dd400c8775210a0034054801903ea1dd4303882707e24162111c1f50eea11820fac82503e90856513873d145107d6413808d00320dd40fa816301a6019c10a84b90446475c281837505ae1e1481f81cf2082002c792422383ea058c0548607011a00145bd8a9f05ae1e14111421583ea058c054860b0c02181c0468215000a2dec1b3822305ae0c0a1b3c78506071ccc5168a2122fa288a111c3670445085630583750606076c8eb82d7207d07d605486010c0e182c2f1837503ea12e4413821505ae40fc0ed8303945a289c6498a2883eb209c05485070196019c28184d103ea00f430086070c16178c046837500320f8c1f68245044641040d28b7b0606073c4498c088a0f140c26881f501521804303860b0bc60dd400c8827125e0f8c2ce88310a31140e046837500d6060455944d1904e023400c837502f6034c01c80a90c02181c30585e307c60fb482082230606109c4a243ed85ae085610a800523ad088e1ba80190d5209120fac0a90c02181c30585e306ea00640fa8067007e209c49782cb04460f8e3c2805b0429088e01f808f048a0a9c11185a9101a158428c4223842a0fc4316879a83eb02a4305822303ea016c01f8367811a00641ba80d30596252c181904083eb02a430086070bc607d43bf8785042907d600c837503ea02a430086070bc6073c4138214839f0dd400c8c75039e00ba111c01906ea07d405486010c0e178c0658827125e088c10a8785039d08563998d650429088e3038601011e182c00c805b039e0fc400684ab0c6a156c28c41cf803216a428c81cb89560032054c08d06ea006406c8bc3044611c4033817b104a073c0e581f507da02a428183e3000a0d9c02d84d08a07072c046847102f600641ba8775150e00fa1f1c3e309a33acc28d8a910ab231d401740a9811a00641ba80d900ce073c238817b039607d41f6882504462f0c00684d5093613441f1808d08e200641ba80d900ce072c0bd81f5001a135401f832501511346002836700b618d48318eb287db47e42ef41cb8a06073c00c808d04462f0c1f6800506ce016c0e582d1005e1674294921d0a3d072e281808d00322f0c1ba80d9000a0d9c02d80670446091482081a5001a072c2689181005d140e11180190eea136428e859d005e11860e582d120810fb6412808d00320dd406c806717860f8c1f68827153d0fb61ba801905ae168c12290410a3a0694268800c87c71dfc3c28a9e839f2094046847102c600645e18671039e35043bf87850eea1e1c02d91d70d6229ec39982158d9a08462ea8a2e839f0234238817b00320dd406c80671786023c0fa91f900320234238817b1786073a0fac1c303ea00fa0e7c5dd011d040e26984d1011f1adc00286bc811b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc2d686070a5a147c24b8067081e036281ec6a120793a9e394829d0e492176203885c9d1b00ac2d5855f1d4d01363398645108609d42f385b70b9e3a3459b881b0c4a04ec0268beb071a457a845c89105ae16b48514d098c96342283dc5b7103541d643d8c8b99163dd2113c421044d41be7cc803e9e9322447a4803f059e202a66cc1c319b1405e1b29016a0d7156c2d7409189c2138c04850658c0e3e2a7eec6911fb9418e6fb8b92a0bf22441ef848108fe061482cc2d5005d415e33b8d0a82ab415c0aa8006a0af4a340aa810497cf21fc5f3505389c6176278ac6cb0d9a151c5fe4b8397061f6c78a50038bfa400a0bbcf3d02ed413e19882df1df9410e3ed8b08a07f1cbc25d8dfca05b1dbc16b8faf101a2244494501d88062ab27fac68d1fe92ce60c388911671400e1b082229fe321fc5efcbdf1ee93f4e0a3885a9f9316b444884d117592ba687e886308522ba2590c363164136ee2bf8dba8147056c0514cd38d0648023a8c7510b2a3e0490c87f70fb232141b3443b8876334a70dc18706c21212566ce1b0f6e2b348e58e0b08793f162ba829519093efe8138e1f03f617227ddc6a1012a20c27c7c7dd1f1d3ec677d87cd15813aa63d383bb03763aa455b4ca1880e32827cac7d91f1f101442c4f758d4a21827b8cd0113e13d760b88b609e7f1a0c79e86cc831b0d94300818c90cb10ec82b86a510c9355e47d81f09aa3380c386870b036635425c5c87f1b8901be03791fc90db21b443141f5869607d21c5c81707152b5e37b8d568a070c24281473b85ce2b5a07ac5f1171503be39d9120801b03d4006406f81de0032032c0650019019e033800c808301040064009801201ba038c00900e104160048104821300240844007800e0412051c00701453c964d48c5b14393c8e26b86010bbd37b634f85d8956b0dac55a428f807a00e4047828e95c721fc6f64a4b9496295c3398a3e94ef2b8c53b4ec99d9226b278cc04320112cce52b8a0b02e2262a21dd05708762cca5acca2f16b2279a776c4871dda1202782cbb91759270e83e89c295b72e743408e8515b51b6e25686da975f061c30386ec829b17e45d74057883a3ba449283d321e211fc24087e7176e09dc0178b71202a015c006814d0f864502351c31f05461a8a523c5c30d8219cc52391ba9deb20944e04eed854a44ca3a6c33b1536434c3a68085102a205c1c58e0f184a314a746c117023e2cda111c0970445291e0028a468e83079419687411d19334e43b88629173108c240481397ca41f2301c3690c06368c547881319a622e2409c603151e138c6d1815f10253b8e8a8872c956b0f8423e48b9a2b2175c22043f182be13a216ec247048622e415182dd156a00b43ce90cd07e13b3e0b786d09d9326c420189c68ecb27543b289d09d7b00145184eb5890e11fc0a88f74841f0aac1074eb38baa2f92758ceb1141539c67df898c9cd31eac7644b1b9416262c4ef89c514ae2c6c4fa4e3b8552370c683879e95d3218c430815f011e2ba468c85811825198e3318b149c670b3c8ec422f845e288a714c9d10b6e274a56bc40d15ad386e7678acd20ae4572705c86302be218204cc099001937fe151880a9bf321e48064df3830e22442434deda0ae1a8a6eec2cf08561212673c5631f3a339a6ebc47d256e449c18f43e599320f9484e4bc5859e461a351cbc514fe1a8a6e2c1870c0e1bd26b4c88910a11a8e351803e936f26dc6b4867d000a271a6ddc15f011d368616c880c9b331f948d387f080d301a40064d7b8a0246aa352c6a30d4935e62408487054a0b6a352c6a5007d35962c0815d007d018e05b80b90086018a6abc73b0fa64c743f84d558dee1bec0f84ad580762b526a8c8a109462afa1ebc2e705be27d41eb89c49a4b1e5c3cf85570a7534561af8b7099fb10bc78c421b857a1d4c10d4cf5807600f4221415787460e740ab8444959f16545674ce7873e4bbc093802e95b71a0c7054a1b9f922b6c006494584be0e8a3e4c9d51a1627aa2f2c8910bc917b637e8da089cb138413ec5dd0f921762050cdf9147a26242f68a1a813b0c3c93b827d0bc617742ec815d0d2a1a7404e803f1b860282187c30f1459027611d89450eea49dc2f1827d0bba02742ec815d1a2e13940038caf24be1e5a657c03f0412474a54fc7951dae14ac01f494584fa1cb2272d2770bc609f42ec823b09ca006c3968767128a15846924945801212d441285170af637fa33dc28703a5139693b85e304fa176439687370eea07f42e48cfe84fb49dc26d823ba38628b2119c557195d08be33b8a2480b320946738ebb011a0dac02c8067045e19ec00681f9038606ac13e879304be1cbc81092350466138c88b823b0bfa2a7a11dc09502f6176c06d815f04762512119c4e50b0208cc430887f153d19ee02c83050cf524d60ae8fba8cf70dac11784df0936002c02c867b0f3e255c67a894505960294130467b845e126c3cf8957014a37f2117c05900ce02344128ce71d762ae4117873703f23394006422f80b2019c046882519ce3aec55c872d0e6e07f40fc800d045e00fc4ac8421085a08ce5178a311456288c114ce7713cd01661b58307045208cc0bd818706d62094673892f0aae3aec86e90210f42016401e8581126a084441f8a2e80b332dc1b5803f19fa0b2c0fe81b10f3e097423f8893000a) (q (ReplayFast.packedGroup 6 0x9cc1da88430a9a0a5c23a461b8d82011414b83b514fe3b74421854d04e6186c23ac475068e068472c461b8266186c4b7862f00b625fa317c0451dba09cc1da88430a9a0a64834461b808a3b7413983b510861534170834900be362414c88ba864b22442d286c1064a04cc0228297076a3b7442187a10a9a09cc3178a490c9639640dc880f05ae269a192c567008a0a5c1da8edd10861534139862f064a25fc3258e59117606e414c4325808a3b7413983b510861534170834900be36246c08bc885ff1e8440442cd85ae37dc24290eb02fe422c01f801d0599011617083b505fe0a5c76e88430a9a04741928703008a3962134c34713320cc4427404585c20ed417f8edd04d20e4c0228e4d02860fd4421811d07f631f441d8a7f068e2fbc19883491332018446788df01da185c585861b109f27544e58b3924b9186e4bd89fb04220b5c24ac8911c350cbe04c803e864b0b841da82ff1086047476e854d0f4231f409984950092186c0308349065e0d041a28a5f13ba28244d38e9b064a394c85e4325915a239432080df0c3e36240768a490d8204dc8a086391d7e392c047803f1c7a0c9230dc3b510863b742a6819905c2233c46a88df115a3a6c1348e4d14c60e4c208861f01d9125617083b505fe210c08e8edd0a9a31f4099881b092a0d2402e8a5f1d963c3a24ac2e110363b741da82ff108604742a683fb18fa0a5c09982f1092a297c72c8347242609a44cc8f610726296c02286ff0dfa35fa24ac3b51086047476e854d05c23a6c24a43fb94560a5e0998a2d07f606643f28edd0f4639941da88430c3628c408a884f022642f414b81951e2e2402427cedd0f460ed4421854d1cca0b844568af506ee23944798905103606fc14b8051032a49e230dc3b510863b742a68e6505c231f417f8349023a12564568af511aa24147e143fb876a04cc0cc87e510863b742a68e6505c2192c5168a31115a2bd445d88d5120a045414c8c7d05fe0d247e14299876a210c3258edd0a9a0b847b4911483330ed41708387109e38bc76e88430a9a29fc88d8af705f6068413988ad15ea239446a88f3120a27ec14b804507f603b430f8e751036066414c8a211c4e2c1c37e8d4514510fee01883fb04cb09946004297876a0b841c890bd052e09920ccc3b51c5e29fc88d894d1086068476e854d05c22bdc1398af5120a23cc2db85ef10360a640cc8e1d0c361254713511b868627ea88ac377103529fe0998a2c90d31a7c43f886914fd38be7f88e2e94ff21fc5b58a7f007d444e6ee86a4909f0ed476e87a11c5e21ec17087970492444c427838ea22738bc43d8edd0d4a218c3d091caa1d711fc8cb812aa1c31bdc51b4bdf90f62f7a7b4c61f1b5a065485e4e2f800a38ba67cc21110850dde1399145053104ce0998a3119f220ec21d837699f33af4099cf69026601b41c38edd0f4233c467c8a2b111a1dac81f87969ed343844fd4133a1c227ec7178133111e0e1c40f8a2719f228ac3b5872d207e1e7c63b90cc9c5f20ec1bbc211189104ce6788a2921c2214c17084ef0dee206c4fd8a2314563124446862d076a20ec17082f1070e084430f837707223da41fa92bb133204cc7178c7ca1c32a941fe87a12485434e3b78fae85331c1414c4f9d859e22440c38df3090a3e748a550cf805a00a43364f31a04e3cc46c94fc9860e3e6e41381d29d6f01cc038840f064131e64f0833b1355016e3b7805a979f163433a86ca918b0ecc70e486d8c02145c28f84db00b50bb637d82ec907307fc12046b7a53a4a5c19040b9822e046c05c45698b4e12bc28f423d847a2882037c09b00dd1446851879685470a8c23e437382e20d2c05b436982fe31d20ecc7710c0a031c2d68e11103e0fcc00d8fc909aa147c5e7923e826741dc1bc8187090a12048cb8281005e04cc09786f51d42144400f41cf873a055c155872e81a3454c1ce40cd8c0a147c28e849710d9031e3c0888b0b5a033406385611011031e0668c790c0a1e044458839018e15a40688183118a125c5bb87c70969031e06686050f02222c41c8c790b5a10ec40f8bcf0d6e125c03688c5018e03442ee86f321a600f48a340cd8f02222c2d680cd09a2451a066c781111616b4302883918f23adc06886f5219e207c7cd86f30b02031c066836906e6207421d806d219a19b4014812703b2434c26986a123fa468495281cf250d434e35f8039228d433e2b188089d1b00f401c86be98f316b444587810c0a006c462851f092e3a34436c81f09690fc663c83f110d9432651f8c3d146d21e643c908190c6420443050c18b0231e2791c72d09c6176c435815b09d12e06203816517011d7e3af82b90f56302a790caa720f93a7e04b8d931f56097c8a98f230bab15fc3cf43778bf60ddc2ea82031d3d0dde2ea83770c8243043b98f9917aa4b24790803ea183175410189e71456207c83e8cf9144d42c603491fca15f1dd45ee49ff8ce619f44ff4fc380c200047e150a58eea2dba851c5ff2112203284ec64525c9161e33a86430b0e1b2a21ac86110c610d46a350698c9622ea825c7d520d121de1d383b5073a279a21dc82119e2444c21d904b10ee1bdc514487790a61aa440d443b90ee322c6448877087526c641089b0a127424c4e64c29a0fa20a25bec09718522df400f407d8b6e1a2403e85ce906f0abc407452d8032) (ReplayFast.packedGroup 6 0x61c303887f107211941d383df0b4e2e2c32092d688cb00146bc8eed1062120486792150d4a1bba0cfc3cd1171040e232819f139e02ac518882502051afe42189f4820720ac53d844902060e9c1ef83cd0a621afc32089e705ce103468583910ce244ea081c44912262884512867d1746216c4f383f5044e467c87f839f14364d2c08184ab12b1244e4158a7b0c821afe5108a25145e248433e82da88cb067c4e78a3101561124412882b14f62934108885b082a28bc51282db967e329454542639a16279a0cfc08d030e067c4128465005a169c35f889112262ebc3388e8d05b60db413183cd08fa24ee1fa8d7492271afc448882508ca14f40cf82f1089219041318387145e28c43168843107e08f451191030222189235fc82508ca169c6e2855515a5119630383df033e061c046836d08ca16b47c586bf0cda209c035894a88cb0f7c1b68263146208f442d83f5198e11f412e8bb684c732fc5188d331e8a288a0cfc607030e244c42786c1139e1dfc131819f1d7a328c5d38efc84c7061c489860704c61dfc4e786c1109e209449d803f0b421bb42328a2e92970c1c06b931923320e8a232d2090c8200fc41f87a10a6e11948a0934c92770f7c09b8227033f279c30b836d05ce28c46c38ed9081a067c81a42639226273c3bf81870c0e213c3608a3106da0f7c43c828d0c2e279c1738d87206a103477e819f80ea2d3478380d7117a00dc5c2806b11ca241440d802f033e098c1258395871e0e540888e3880b70f3402d491386da1a5c34d803f030e19c44e78a311a16244c1e689e69227279c43cc41f073a0a8423e484f8b4e1964376477fa57e1dfa422cb45090120e643f818722264c52418c487050635e235fc607030e22447c591931f3a12043b986a523e6057c35f482fa19e35e23bfc08d1331141e0c3836d0dde141c6e2869d0b4e00fc1ef918a8ee716b48c98f9d0b911c160c390648dcb32a401f462f8eb62fda30dcc91226917a643188612396351a2ddc3610852364a2dcc69d1c3d15a61b28aea8a0f1a848b3449599ea38ec2214475a3ca28821f8c9b713750dee12f8257178e03c4297802e86df1e147d74335a19a25aa0d8c0a503610b76554876510ad04ce4f3813320f906c60d8828920fa28c43b9872f03b6273c7c289fa83631dcc43c83f106de06c440f8005087608446888a2e83630cd43b9837b06de28ac1f881b110f211d421d8005103e41f44109081105e0b745178d8b000a084486488530d520014108872d0972173452287a3108a27fc51242dd80322eb416e8db315b2331a1b7c87521010cd63b983f103620a24397847503b6125419a8a3f13be33541b74335892a1dcc144872f03b606c423a8005066a28cc4e98cd5104226e2238c67118fd0cd624a843b0ee621e414481b108ea0cd43b289cb13aa274432281710bd21b3219ac4950ee606c443c872f08ea076c19a89fd19aa26c219ac43b000a11c424a833508761dcc43c81b108ea19141f191b50a0e19c44358aed07ea28ec5678a11175a10dc72089e6892b10ec3b9872d097206c423a800512fa26044bf8673236a33b21f8c72d21820fc223acd4721fa20bc79144718ee621e45008821103a26ec52b83fb84222f9216ec01905b90e4e3d18a4e86ab1a7c7d19174859b01d4418429990e2322a0e6c00d005d03ee0c3835f0c0e1dfc238801901f607340498569005e04bc098894b007e16846a08bae852f2cb437842698ac6203a132c77b16ad091e3f3815483431ed43cb41999cd60afa08acf270d9903b637291c880f30db46f9405b84ba107c1ce405180a2192c3248af480a3210c41f83c30f5a2bd2027c2d1005d01160cc8a31008a01441da805b10860bc46ae804f08ea25ba022c051076a016c4218213008a446c0d040459dba0ed4421854d008a09cc17088ad06ee239407640518266016c76e83b5108615340228273052e0b8450483fd180247040ca811315ea256c03c881b0c3e014203cc2731f3d016e14b805b022a01141da8edd108609cc2a6824700f230040ca8e5b1dba0ed4421854d008a09cc45d82e106ee0a64028881a80f3011476e83b510861534139811500b6091c456891311aa04cc055844905c2103403c837706aa4cb2123c133052e29b41da883b05c20bc41c3810b0c9e044c0d08a5507220ca4448818707ea2f6a02dc115089201140d6829702660ed41708edd10861e84139854d07f60994327864b0226068423a8391217a0ca44cc83f5032a0b5c13484951486016c6c982472082186c51a800f14262a1491282cd149e06fc38d88f3093e24ec79442659dba0ed4421854d008a09cc17088ad11ca16e4027821306ee03b640d862f00a200040ca838f072610440764051808a3b7413983b51086153457a8905115a23941708e1d00a203b4018814304c916e623a884e859b09cc3828e1d103624142dd85b91155045614b8133076a0b345368987022a18bc41c42cd859a29fc0278213129a18bc1da883912fd253653f8617076a25ec41cc349129a3b741da88430a9a0114139829705c20d2402f88ad15ea362472c88e5120a06cc70e86e901d9186e1af8838864b1be440d42cd826628b430d8325076a20ec1c3884308ea0b344b7c1a1109d0b3644882f1065249741668998909f01141da88431dba153413986c10c5e362223ac0451dba))) (q (ReplayFast.packedGroup 6 0x141a05dc9cf0206003c0c389031456279c5188db51451016e0078103030e18042d3890300b61bb433892571461016e3bf89cf0206003c0c385a7120620ac30085c3011a02ac2af88270f164734133400f801e209402d83a71071003e02d8825020618042e189cf0efe02341b680ab0176003c18381070972136c26984d700ce209c10680c9017a176c0d38253015a1acc1334253807e1aec43e8ddc834f00b44158d7911261acc0d3420d834e05ec04a80da834f445c3cf85572471041e1b6800f060e02ec0818601011a20ac12985dd012a02f408386b9104e41340d38517039315842a98794834f16742d4803f1a421e2a083c4ab22fe145a007c0bb005a02347cd81ad0392069c0d2820d060a016c41281030c021dfc046836d04f2041c6a3842b05220a1c2eb873710561804882878b08ca2a4423e800f055e28a411089a513522d244d042878856180406b8f9108f60ab213cc17b012a035a106c1a7039202ec015805b020618042e189cf0efe023405585d90b3e414455184b9000e00fc1d18c6b04cd045620f83a0820f175435d40bb80b6040c3008115020e02ec106827902f61aec4338d4084f302ec08186010bba083405d810300b604540838601011a0db404a86bb1a8215ec05e8515060e0a1c1b6830700b600a413f827902aa11f41d191f2841b02ec21681028177040c02d8115020e209430089cf0efe02341b6882b0972136c26984d7041a0b1c0c0802f0bb602ec1f481c7060d0b1e41585c306da02ac41382670bb6025401f841f090211f41678892841b0db435d85d702f6057c06b848108fa01ac82c8892820f18041b6820d0d62351c359842b08ba060401782c708fe21f42d9846509a6175c84b810708d6032428f8827096911ae18381c723f9119630085dd01862a4222ecd4708561ac4300808d06da120423e887d058e16cc017806b01ae0c1c2eb8515050f209c0e9d00b03a5083630085d90b3e135c635803e822b040c300808d105604540c0817b005e083414385d908ca135c3724287830200bc046836d10561ac46a382c7085611fc43e85b308ba0db430082530bba0a1c0e380c307d22a4c28b420d82f6016c41281030c0202341b6882b041a28c444984650ce21aec42d84d707ea094c13f847e88cb10b422ec4db1f9d08360bd805b0206170c4e7877f011a0db4055876d0ef20b54106847f08ba1aec01f842d083e12e4133445d8c02135c2168253050e4aca106c2d50efe040c02d817b0c02273c046836d01561fe4235820d085a1aec2bf825304f21e6a129c465060d08363bc876d0b8612e426b8267007e094c127820d0559045641281030c020db4415811509a6135c28686b901b6037404a806b007e00bc16381c708fa121c90a842b0ff2224a08ac8250206180404685d906da20ac33881151a8e10ac23e845d058e449c39b8fce822b045449d845d8902201423e4115905628c4449884480b7040c300882b0a360f7c113805b223a04542ec405b86da016c28d83df0206180422e86b9011a4d04017806b1f9111760818601104a016c28d83df044e177c1b6800b104e12d428a87ff08b9177e04a86ab0bbd1ffe2d18dc888bb16cc01f8e4b059e1ffc2434227800a040c2e189cf0efe023405584b909b6209c133822708b9146e02d88251056001408186010b86273c3bf808d06da02ac016851b112604546bc83cd0bb212e426d886c8d73019c1f480d68a3700b4081860106da20ac88e85a90a360f34113887908ba4b2428a855f21f5146e0818dc10b5220ac88e8005020618042e189cf0efe02341b680ab0a36035c35c8515097221b641382668d7300ac83885530abe18f228dc5a91056447400286010b8602ac41382670972147405e85dc84cf441435c826705ce2aa4685840d03c23bf42ba850980023782133c9ef13da30ec4c941e185ce2aa4685840d1b0e3b6477e85751bc200dc025890504cd016e412882b000a040c30089cf011a078402d851b0972136c28480bb104e441435c85db128e279a284c17b0206135c01f82cf09a620ac88e81810c020db443683df005e0c1c86e81c707d20364284880c90db040c26d84b91056016c0c08601139e02342d488b90ce2176c061886d0aa6157c8f148b9800a209c4f391051a161ae228dd11d00b6180428d85a90a3a219e06185dc8a370604300836d07be19bc0178867060e071c2ee80c320e20fa4694851a90cf1804232c0bb0bb9016e0bd845d00b64b24216445d879a134c26b803f083e07041ce825926950786081811503c210b630085d883c3040c412800509b6228a08ac103259219c400288251056224c4e7836d022a00141318a30822b0f348784103904a1dfc4e78103000a02341b680ab0892119410888b9033e20e443383f5085610b401f89e70ace1f944158a7b0c5a13b45a881db21ee438c7c1845d03c2321449f89130046045c08a49139c5a244c36641e183c207b44d14867800a20e41d3887d042220ac53d848102c6219c338894c833f21f4002836d079a2ca4211819f0fce11fc0bd82d5020a001c0338fc8917320ac53d80050422112451588b91296279c1e68423073a3a0423e8163129b1b34512494b9442001448948b99ace22e2489ca230ce6289245cc839042220ac53d862d145e399c1dc8a210b9e35ac512483984224b5a232c08d06da) (q (ReplayFast.packedGroup 6 0x80c51780a50512084440989fa851320844da828911551b1631586c50c512f6e1a18eda823b381c3668beb023a0ef417d4bcb83723b4461082f91793046c1b34bb78d963b3c54a8bea89172afc7e044418e7a1bdc1a190f90bf606ec17288550e1e22842458b7486370ef45ff90ed0115033e04b8da30bc213848aa8d93064e1104067831b178e3df2107cffb26b5011e023820e8a132d34173850903c1150e3ae8220894f150c253496f90de25ba5d9c2e511492ebe211886a974b37ac1ca4b8b83fe23346fb8a9896ef0fd499a8ba511992dae439900c96d31c9c39586fd09950afe13782be966f0a6c5cb4b218c9a38b436940818fa6020258ec41316d12c1e7528f3304ba351a57bc2171f610b361668f1289f7130c6428f4709f52bce2fb8bca95db0fdc576486590f6219236cc80b0db22032576c2e7075e323469d838f03b647a2575c3610d6d231e44888c70a35099616b826495b3361c77b8c9e95a70b7c76c45e5839a1e521bdc891213621442f287ca839b097412b837b007e14ac29a81cc8abb1574641404f91122c54617847f030a013a45bc88910a222dc3784aa385ae0dac23f4a9184e209b46934a8b8f5a2afa542cbb320c529fe08b86d294eb172470f4a4d85361caa524c2d71be5291e2008a96948b1a9444d4a439fd60ba418846ff8dfe22921bcc379145d28ce79f8ddf172d0b6e79f82da883700dc20d4a1b8c8a30e24ffc6f716e63a9c7db49d390fa26e68918f9116d600fa4d8c7a119d125fe65286cb107e210c72185472205212640a8849107d25be21a87b70baa21820cdceb9033507b60f683ff0621256e3f5904b08a604f422d41939faa1c9c45d81931e2d10262d285ab112239841ef8b1d02a206145b28408917317e445c4959a14606824a6c1e51fad252e1e192908a8b1ea42a2493b82ea116a489c3511ba9240e0c3835b079a107424088911bad22e626d876d1822139471e85dc8b970cdc16f82fb1e3e31bc2e588bb008637a2455c06d1981201e3398b3690030b7c6d247df806e24323c3c3750fbd1e061ab85ab0b4a37dc82f460985ae4d3a0eed03503ba0782302c47d100212022fdc73d1f8e3c7457945c585ca03aa036c81f00d911e64e792cf1f0901b621d8a31145201b44fd883b23ae11e42e28b8d139d1716445843b14623dac2f186050bf6283c510862d047a2fa223cc43b144e01b451183790c92192c5188a2913f626648688e4517d60e267fa8e7d19090de65f289fa8357100c4e7412f8d0e1bdc76090d1182a3f4431184c708f101c6304806d003e0de47509077030e036c0d5815d025e01c41c4451792c6341a142c2bb1cd1083e021831283b31e5c844880e8357037488886f3219e04c4778412f9116182483b818706f2036c09781ab1b6605742428807232506ae1bc81871116145c7bd412f8c12061c1bc80db1d42222c01d85a51ef6464c37a857f0b021714098849d2026103a066c03f0b4a1a749744071830e025c1678df3090a0a14097820f055206ac03883e8818f1e042d680c70f0e076400d80cd1bb50fce3c3888f0c0a2c843b8815483b31e042d681d920f20fcc2c08c8e819b03342b08b7682ab0d8c20e824706420c7c1e88155254a33f4105487591b219d433c8a97011236920d7c1af140d15be43a8c448287216c42b8b3f0c4618940a1856f172d228e1d38ef29133209c4dd4191825206420ecc78703b121e67fa8b3f152d21b60fb935c90cf2d7c642922a909f129c387484b8b020c8c0af8b64908b0a9c42541a5834a082a1b9c01106e520e6704848088f711ec529482f9156355a415c5ed18a92016503833713b51ffe5098e3514a11e2e1d381b305f11e0e26e8ce48eff1e142d4851e824301144f540d581aa04848fe4773808a279a3a6ca3f146e28ec44c8d0117f1091626c85a30a39090e121827f04891b967e284588a5b1e1429646bb83720b7c19682f886d347242d285ab06d200fa35cc76b1015091e1b18b71083a091c8a646378fae2a5a2efcc0317d5175e4a4907e8bab218c6dd87948b6734d4639459f807a00e4047459d82fa424406a451b962a35a228bcbc5007d145633886371499143657f8c528a0f38f47d5447988f2148a25ac03d1b4111ee5238a3a88f323d454b431b863647f2236cc2512cd11ae5ea9083007d11960b48f8088bb365c4d0442d8fa239ac3f9442b836a0f147b9441f930a17bc51c43179f4a0702182c11f1b110b1e3ea91ee855b497417c42a38192206a148ca55147a29d4339800514910a1e31586271b5a191c45d42799a9e269c6ec89dc84cf1fec2e8425388f228a2113d0e1147108364478379030e4d3c41841a780fe0ce418b4107940227fc4fe40c78f06384406340a38646028c18f41038bd6130c3a640c9a4ca27ca05ecc4d14d5016e3ba8f04801f040c300800f00b6136c6f680bb8206016c4e7877f01760f3426d8a311f0e279a05dc103001e016c7dd80bb0d3a00fc02d810306da0234007818709b61cdc690916f054502ee26d842c80b7040c00781870c02016c34a884f07be089c236405b801e2094081836d0176016c1e680c910fe228a05dc1870c021dcc7c5405b8206003c41286010b86273c3bf808d0156016c1ef80bb017a209c064887f146246741338ccf1b0d032641281870c0202341b6882f0a0d02f630086d50db2) (ReplayFast.packedGroup 6 0x54440c85b70b7e16f47148a3f147228dc39e8ce91b362c2c3d6827517d62afc460895f113a07ac69f8b730ae6463c3f0831916a200c419e808882a3052406489d31e5e00240028a2304ce05443b2867305ce0e6a133ca6913be12245304151800a288c322862510922c2c1c6881a8293274c43e80c9234a309c891808e819321ec0a480c910c505265ef887b20ea2b32064d07501922f7c43d8865115204fc502806d000a288c064887b208e2f7c43288a9027e28e42db89ef13b20b9c533800914b629a41fa83af066e0524352803f026e054413388411be21ebc3d6881b05471be437d867e84cf01b4533841f17824a820a4c0c910f62f7c43288a9027e27bc53483af019229a40a491ca827f0014430815f0d4a2d9415487370f3e126c69240c99e1647444f3887b208e2884004886510f62f7c1fa8f0b23a22b340649047000a288c2db813f0c8242ec2d6887b0c0e1bd437581830d4a089e332914a827f04fc173901105ce2cec5bc8a60827f277c31a88428193411c03680051446214c18680c9027e30cc11386a904cd089e38e8817044e1bdc50a85eb15fa20aa133c2a304ce424c4f242a3974e206a133c5eb0986099a09fc06d054602ac4eb89dd139618d47148a83139227344e886f708aa130c83d83eb18a2324c09f82ef0d0a3cac640430d939e0014511830d066e278c50189fd07e70b9c176430d80da001451180c9819228f452f82ed8b6e2de2151c2a304d701b47d089dd04d62822151c06d07e60284151830d13ae27744e58635139225cc4e686f71866115426183eb20f6314409f80af19260bb434282ef13fe30146cf42a393a20a8c51b43f3903216dc51f89e913fa0ebc421861f07210c3603680a105462bbc4f68a370d0a0b9c41542a38dee01b440d82a30ab22e9c173830d18a227921f5c81b21262fa45d3439b844e206a128c06d14590026004887b04a23a0c7ba4251801221ec43140098012403c004896f04a10d1609a8b9084a3209c002821106f226d2004c009000a209c4118861042226d443e8378801300243da87950afe023c0af88231ea20942004c7b50f2a06844e985e910de00240848251800a084496a410995be406c12e803f1a8e0d12004c7b50bd221bc4e9879503420014004886b1d060424219843707360e5c01f818f0afa14ac2f086671722435409a4109801221ac1fa87b50bd221bc4e98005104e08445d840098f6a17a443789d307e61e540d08005144619c43598d470d62217c0c7825d1b0a094415383fb0ef220343338551104e14ec01783eb0012042409a43fb80da14843f28cff125220343bd846107f6262c4ba897708762cea230c06d05e20e144f3831f0422312458d43fb89921c0c21d8843107e189c96583fb04ea044436589f90b1e396221dc64511310fee61a92ca87e701b41f989d314121ed42f4806d10de29cc38180051d6644021f9c7b50f2a1484411837380da00145118a3d0b6e0a445398d490c450d1629a857d067f0fa42f0433580da29cc0028a230ce2351c53c8d5f147d0cb65158a2719662662143d00f23ce2032141c71b104e175a126c5e50f2d08f603291fc8397351c0e5423380da218c522886a845f0d3c4c6420d84ba10bc958420390721212099ceb510a101b640e8a2f00da04ca0d8c0051445050e0b78464818f0a1c321862680e30b7c89e406d903e08bc6608071014a01b40d88071845e33045138203028601c451480c7145608344478f2113f508360a18203045e01c451480c7103a083412f825704ba211411e872f066a15741198795204220cc84786f502a632ba119c52b0a5e00fc19f809b08c108361178cc1144e26640a1820300e228a40638a2b0ea6273c40e87970f3e311c2ab8233219a2b143e787710e6e0a0c50781db20fa0cb455381b913f6083474340c791161dac63b872d07e61cba038c22f19821c74038806d80da41f2038c22f103a10ec51893531116289c4cc81430e3a273c41080c7136a01c4507897b00221d02117c2031446050c4e78387103a28bc5128345014a26641b992cf103e289c41086f7136a4aec16f8fcb1456403c518822f0d760f1c1e285ed10360edc2df8beb119622740d18b3f04990dce40f837287e72114866879e86e7080c1a28df9146208bc8cf8143139e20745178a29068a289c41089b505be02944cc832d25760be41d3837310ee0974422872f105a20d43b591888743097476b82330f3d0dce1a280a50406288c0a183f508464cd48b78a31119a0d8e7a28a20868b207451789fb04060844409433f9d8613aa144c84522de0e82123c0831c0508f6780872c843b158c2aa879a8317237c5f5414f829e062a0c4c5f306e5055667490488287080c5118289104241f44cc8cf12576055419f89fb06c610746fc910916e228c40ed820500ea0624510814307e6223c00f8a0f048e0f4475b8ea11e9e3d2a0a1c203103a0cfc4fd8df9146241f4144899919e2208495d815506c644240ed8189047a18b45118309070e08440a141898c0606244bd8a0f068a00443ac821c867f0554144881d145e33c483e8aa7145615bc5178a31040626645538a2b067e0efc22483fb1116210438087a107ea3b5c8f386b882ab2074517820320fa05544fd806d07f5055640e881f0512080c6fc91d7111a0552144c81d051122ae73e88788513)))) (q (q (ReplayFast.packedGroup 6 0x421a2b7cdf715d509163b6824486570cac7f2456386ae3cd22aec7670db50dae1b5892e81531d9c05442238bfa088a2abc5f92169073612f81cc84cf2014133453f800a28c2290cbc304a1145e58f82508a0b33ac0aa44eb95060a1a264ca8d1385125e24b8d7a896b19c403a8d5e848700643ba8242893730e407a864f0c9a399459f8f3d1c55126688d89b489172e744e044898c7e288a043c749098639b404387db0fba35ba232c431064110f69768a22848707fc85782431e7232d20fdce1f0b9207ec21e44618bc215e428284e6887b025c1b2832288771d0c3934437a6c229ba205c3e9158508f61f4823c87f70c7c1ab835f193901b60368a8084f301b413c43ad80da102a148c06d05210eae0368cda873701b462741b780da06da1cbc06d15a1028603680a0813b01b404e423b80da08ea187c06d061d0e360368dca870b01b470a438380da2b821c0c06d24ed08c6036823086ff01b473d437d80da33fa1b9c06d0c190d2e0368382868b01b41c2433580da225218cc06d134d0c360368a0885df01b430842c180da0df2154c06d07010a1e03689dc84cf01b4536423980da224a11bc06d112d08b60368a72845701b444d421180da29ea0c7c06d0c25062e0368614831301b44c4415580da297a0a9c06d0f210546036878c828301b453e40c98386494a028c09f175100267fb8b3f1909001600480c9055205040288251000a288c5178a251442094c1338a26821305bc366405186320fec21a82a9019204240288a930f050426002821123a221ac0c48a2e80a303240a8844906320fec02881530472001415486670d6221ac56f901b0f2e1e5412683970a560424017818f00d204d2028c3fb03160e1c12881530426170c0a082a901920544004800514461f94115806d08922a040028a2302aa01445288b9b137d05564d68b9b13a90146224800514460554429823710861914325864919be26ec3d78f8905be014445d8965045908de1df89b4845b1cf440d81ed1b5a07ac69f8c930ae61f82115c06d08922a0452b8a6114d2277c4e2873d0dee0b7c40d85ed21f216fc0f6822b077a0e346d38643265615042a5870f036636b445088e3121621d416080c717ea03aa115c5bf05be3dcc0d98dad12160a4c0b7817122790836036830f031a4af20c5c1531e6608346a3418998460bba0a9c1530312416c0a882a9019208ac0c58a57167627aa0c5c06d03121f940028a230012032415481510282054c4358671031608ac1168b93046e4cbc5394237986a262c59d8974845b08b44e28b3b135d08b622491fb00da29cc4fa8a61046e26a2115c0c905520014108418b80da0a342249217031635243228a8913d62bb44ea418b84562cec41f818b13d627b44f7899313921ebc0f28c93232215cc78a422b80da27cc1bf89a683172cec41f922313d627b44f789931392210c3d787ad09da07941e18abf192646442b993308313054c18c91ca82a701b40a080091a8e21ac0a98189007e056c0c5850b0f19062e0a9831902a21124002818b219a00b42a88da083170c643ca418980da050418c81510892002426b857d0af21e343cd880d04ee12d20a9cd4710d6054c0c491d10632054422487951d1608aa0c4cd4710d60544224818b10d6050415480c902a2002400287e5208a159c2f08211031108ae2bb84b483130fd403a8097050e45b40c4822d0d7d0626224935713ce112459d83ab075a295c5308a6913522ccc995818909161b4a0a9c06d1a8e21ac1fa886102820c6415480c902a2112400488030f1a054c80d822b0a16025c1438eb916b10a1e03689a713120d2c1cd422d88923ae459d8b3308a908ae6a3886b0317321c21e415380da1e346a3886b07ea1124002850b0bb2321c03a8601031e00fc10886670b0614d471e928d00a610f40c5815314d226a44a689de82a714ac0a9418b80da14ac539815390860e9c1a24141863200141fd901b1dae050456f8d471bde0c347998bf10e6d050618c87950a420aa4064837307f60c643ca81531b1a1cdc76b901b083e1dbc1048f3303b61ce41c38521055203240a88009000a288c53c843714ae298451f8a4b143a26a42db834d0c4618ac7ad83351b3a191c0a08e23031603aa0a9c06d06320fec76b901b0f2a054422482a90192001460f8bbd0eda345c5d684d523a212648668d0510d6326c2478551050e35940a9822d04561dfc3088067156510de064831907f6406c1268ed70f2a0aa4002841f0ede363439b820916da0e9c67c441f8a2e1cb21fdc2a901920544517800504222cec4f343eb80da20a21d0c06d00d220a21cdc06d14aa29cc4f98e4113110c663d082a90192001418c82a9145d0e3619b873d21ea1bdc38682df1da206cc0dd881b0bda07b42df8dad1142238c48588bb0582190c995853f17ea21d407586268633084441f430d87422322177cd4710be1e620a8c06d05520324002815114e60bbc3d0806d1a9220fa177c06d0552054450489d3019236fc1b942a98f6e21bc0648ae50bd217520a8c9fb201e0542133cce90f5a01320a8c0090192001451189fb1e5e274c0a4815114a2275451a8a4f07e627aa0a8c9fb029203244e98a791e5e00240028a2302a227d44f489c913de27b42db86730dee206c6748ca505be2c2c3d6910282a305244e98f2f0012001451188530fca) (q (ReplayFast.packedGroup 6 0x2e3a35dc74f05be17b440d85bf0d7624ba4e2c3bd06cd26a63d28c06934f05bc3238806931702ac1a24003800612446b04989836636b2297c52f0f2925be298824d0c79259e4d985f712e1090e1b2824292cb10c40b0495f80ea408a2c4c5890cea1b42342ca7107fa27c20b5c45308aa05940b544bf8d16287c52084bf0d0a33b24acca711e8a28ea4a6c97507c627a249acc650f3d14d67bf88570cee28d21edcd1b21b214d41ed492f953a324a489c6730cee29023efc5330fbd0a965938f45146908fe0e1823e82470d344cf899b0246264a0fbca0d069a26aa051c1f7014508fe0fb9015064608fc0ad82a508851d96429860b10b60a4408383370ec9242e37b87d3161124260a58fda91c70814051416b82d63e02465c04700c1172e33c8a9687ff0ffc523451d86863c6c2e5440b89b617e43b685ad17a21cd4690851d0816006a464ca2704a61c32460c18508d244b2457c6150ed60f7c16a87bb01da121a120c23f04821e1400e479d8a621e723fcc7fd0ff211fa454c6871a15226e29c8794913324a43ca489585ae1dbc44a88978e5a326c6c1880c912b1dbc856445f910e117c8f9844710a241ac8a5486f911221bc3318dc50b4e2c52449c5310f2918c612b9211266a18c4966488f975e3b5c6a3488d8bfa3b5c28944e58e5e07e4272488b8bfa144a441c17910ae36f442c41c5838a07e4120487d83f24d72272c5fd0b92139499c428b85a20f3c12b828a904314dc33688208d2700d4349487b9dae406c3ca85370a7214c499a803f221e341231bc7d90c6d21de0bc89210c6e215a43ac2db0da61b4432086711a1d218e431879490df22249a7885105a23262435c7951d16218e298802e8a27172428942bf8b2a0afc3a248619112186c428485f98ce1b2a424c70b0e221bec1389268905b1cb404885da8f970b5c3e58887105920e634e9052906b06cc3864805830e22245588fad0f0e21345eb82cb0b9220121aec0f9128a04d403285390c7906661368d1303323e5c25289090df60d74388462f8b2a18bc3fb87d9187a193c3268d1304da2102419cce9144920b61f3878690570a1c5bf85950be21ccc6868e6510b21a0c3ec8b211c5520a620f89570ed6343a399c2870be2286c24d873290431dac40fc5370fbf18b4687479b8dda16c42bb879a89cb17f4272426f8d061a0442a87f504de39ac3ef819885b719dc32282da903b14c468748139dc21ba47428e2c900b036c49a86ee900714dc3ca47e18b4620322f3c88919321bd2286c0f90c7913362db85e71efe2cfc7ee84cd1c1e14323a3c7470e860c623eed335073d1f0e30d8d0e8f334a7492283208f23198431c46af8b5a203c40482810f0a0b6213fc03d00761d8c88686af0cd2203426f82d904fe2f4c38d478d805a00a430b477f89c212723b8c76308d51dae30a8627005d1b5644888510daa426a132c89104c90ce60088339043d1d6607f863f0c7109de2d2862d0de1055e13b82c902ad1d4e960803e8e831dec44882d702fe2d5c63a472787be16ac97446db9bca18e2352c03f0eee17fc35245998cba1662352c6610749196633b897e8b33196c0174007820a001c033457f969a2a5a22ec5e31b46084221cc88726250f660c585d8871b1964309803e84b7027c1d5422d9a1e48bc31e42078b3226943b08a18839708b44c541af8f4226d44298797035e081c21c929d1b86096c863832706b612e403a83810d52174451041af8f421e5400281af071a3114219824d07b2072a1c6c795000a2ba441281cb84560e340e58b7a835f1e843ca80051fe204fc89586a5046600fc79983f50afa1cdc0ff882713ce28bc0d78a2b0f46280c22e8154835f0ebc41e81ae827f21c459e813f10c5082642282090f2e1e7c00587c30afe14ea35cc07517560c5215ad0d70c5e0ad44b344f79dca13da27ec5950be203d435c8ecf02d213f235fc7d50fa61cf48258c851a9a129c87a87a70fd22eda35dc4cb126624dc45081e9115d13f664284f786ce302a260c86f22ca2b920a1c5950be2385c3f887f5056a13dc26086b90cf2314c45a84fd028605c4441935089fb1b4c7fd86471f0113de2ca87f5056a09bc70b85f109fa13dc4418e1301ea1b4c33c86750c8e2b0235cc5950da236740a146b58692279c022898a8d672d9486146b1840a1cba355c7f30a8e1fd2353c557007d0aae81382ab17251a8e0c186270dd91a6e3488fd319550b1612e80d085472054151419983320b1234bc3570d451a561718b528213193c08446118ec61842306c41d0c19093680d824c8cdb00a484646178c2e19b2003c617000d041630b81048a77185c29d467f8c2e1ad231ec63d144518e631c8a228ccf493c5114661a696288a32fd26f144514ce2998a228cbb198451146318c62288a319c633144503ce0798a2281f303e451140ff81fe288a32dc65f144519663558a228c7f1a6c511462d8d2e288a315c6951445189e32e8a228c37196c51146158cb2288a29bc5371445184e3538a228a5314a451145398a72288a298c53114450a8e40b82a284d3156c134433186622b4a308c7b512b118361b08dd68c070e1c92b45f38eda186a1a0c341170108b6792822c8bd30d0c75445e599de0552106c20d0421175e3b089128bab0d44579458f8ec23a5a2b9c35b1e6114b61ad852c87cb22241f24425884a) (ReplayFast.packedGroup 6 0x442c149881b13120be2149c5ab0a7a289c4fd87e505ca229c5578a210b924c3c3788a0f0a32058c7a6821317f60a4a38ac825136a27ec32b8f610e2a279a28cc1510a311c7e0088e628d57279c7b38a2085db28c44fd80b505da1aac39a88250a2e1f943e1860b1912273c36d936d169a3fd47c791b90622314c0f587230e421c7c6d687fa8f87273c4128517080613e63db88851d16326427c46db9fea1b6a39fcefd0db51cd6442861b0c56231431c930f1fda07cc2f085fd1c611b6e76c910685db208c1768a31016a2094644860b10b619c41b187b7110a186c42886db13cd0bb61768a308d871edc442861b12de356a176c0b50f6e221441286ab0d860fd49548ec91fc23264428910b12de273c20182df14060bb44fe46c3816a216c3388e8b06c61f0a355c0b5104a1edc3cb82490cae182c4fd8c890d0b279c58c89b48caf1edc4428ed71d163264428910b0b5631dc329c76f03b113e642883a72216114c2d5883687db0cdc4f040b5904602d218dd0e713b626948d98a64856343bc2178a74846b367c21d40b59b6202d4412849883f7264c0fd8974816b02d44fd4231870e08c4345885910ae052c59b40b5816a28c20f9c62b0bb1067631585da816b067405a81f3046a17e41588c5910ae19c41668c6107d90ac61668e3e846b32b49b686711ce638fa0ceca3103e608c405a827d145608d418d8a2706123e543458ff50b8613b471f882518a62bfc5828253145226d421d8c5f09f20ac4618819c863738fc32b423583e602d411a82cd89b6370c18d423583e6209405a8235257226f44eb867108060b3211ac0b503e608d441284db0ca628aa32bc1ab10b1194e39b856583b6133a13ec5f90e72050426d827c8463277c3e28230848f11647fc845483e728c46d881f31b22289c4fd8e3f03e6288465080b50aca18dc69582f10932279c9018247214a273a123c2e7170a3034123881a8acb328438e89f10d0a24bc883454f8ce22a821a1c6ab068507ce6d881f313f507be2988564833b06740f741f383e628847bf81de89f332145e58fb71fd6271479641f3945602d43e887d70fb220945138a21136a28a424c81df0d0e16dc73c8ff5173200dc4e788fb03e64294267c9992576086a18dc5c91ce508d626d8e730e6a172205ac0b504a108c630d88c50c5618e4550853901fe48e433040b5816a28c20efd37103be149431f862d07ba03e411a40b593f6208c05a83fd1456133c4f38231080610141fe840707ea0c6a252c0f9005d0c6e4e78cc7063609742f1823b0b92368a18dc9cf144e3f8441289b50bd2283c2e181b713be1a2c42b88bd18a62a5c642867111ba2bfc70f84a512f61bdc18d89a917d5133e51580b507ea101c1fe840304621f443eb8637080a321445e88dd18a62bfc252c5c3036e283c51389e7139e331c12e88250b9226d470f85e9047625ec18d836717d6354436190a88463100c1fe83f508ea119c5078a2714421cfc11844958c7e00fa233c47507ea1f44118ca2113ce273c514846719ee3d2c25c807504620c8205ac823016a21621a1ce7f0fe9077e9b887c282d700fc07f8638816b02d451541458d823c1a08bd13f1626056c24a40e1904a145a05ac1b7141e289c08b89cf01c202d44f3814502d60d340eac34f03bd05166d5814505ee34aa0b5c5c30fb21f5c3e8863718a622d457f816b0b221e944d484a518e61be426784f882d707546cb816b03bf26640fd897a816b1f4451489cf08ce0e1c2e18a0f0fb21f5c360883b1216216c31b88bd18a6321433888f511ba2c1457f80cf047625ec1a781df102a1bec37c81f3099e42a40b58523016a047c0888628816b0d3c47e88e10cae0d9c55f8f811df218a42f48f5b0fee380442484f50169077e1a789a902d6077c1de8d2a83bf0d9c55f8f1d156d03863e88a29141e1f5c360883b14423d1423389e7194218dc4808525021603841a18d2a81c303844d481de8a4b2ac443140e191fa23d440b86f91c06149407080230b221e9425286530a9d03860ea81df01c20e42480c957104a36348fa920288cf4dc43e1863f0c5a491c01f41178fa228a45138a0f0fae0cdc4ee85c3022e279c1738f871dfa12e431b85090bee42a448041178fa228a42e18a27141e1f643eb81b726e2242c6298c85160a277c4f18467102a16fc6d689a91bc2290c0b587eb06ce045c22c49e385be34aa233c3111036119c6aa821302a5277e31587c293bb0cdc23a8a211e8a27744f382e71b0e2e14650881b0106380c31b49dd8c364dc43e186710c7e18b435e803f12f6097476b90d9158e060c1ae47c38c361f0c2988539221600bc3c880f9128924be14a8da91de9242e09b8ff50c56186c4628639154214c407c9232920307540b548c58c561f0a2bec57d22f5229e1718bb28fab0fe472341959aa22a5a071c3a905c217b440d8bef05f60bdc1c785bf0c42038c30f8195186a229c46a92f08e1f0b846d68d7d1202231445d41438dee17c40a187d50b2a26a4485870e9213190c72b45898b2a05c491485890d7d1fbe39b81f902a61cb2387cbfd0da61b44323870e8d7f1afc368870f957e172a35fc6471da50bce3a7870f0e160bcc3f744a78e9e17a416f81ed103617b435f86430c8e187430f88bb018e24ac0d984a70e1d1afe36686cb179e164c5fe45cd8b9a131c35f890902d2))) (q (ReplayFast.packedGroup 6 0x104009802302de1a546d688a118a601240d14013824a4af4108830f0bc6004c0dd8070818f186430f861d152a1a5406341e7893226d416f85e304224af4021810e834716343674041836219e40b4840117ea1b3c78987ed00ea2c44392401385be07b451585e9144a13b42e180130a7a1e946e98ab715ae43d482581ad2576314c24f84a31aa2006457f84cb0e52076c9ae804109a61e0c9b240139a6a2afc024904b0d9e004c3fa404389b61ae42ee4009800a12644da81b10012010a0c4c5ed0dfe206a021c141144a27ec4e78a2704a628a451582df0312050c40d84a70b6e19d433c86ba8027113c228851c8013126400289b50362214c38e8009144a27ec4e78a270a4228ac009816f0c8e3c6c23886cc802716f42df8819102a010c5e780130b26374c365867908d9004e0c48beb157e009c44e8ead07fe257434a81b300f6004c5214043831216f440a86190c3e187454a80c711761a540d9892b0b12213a009c7a10f661e5c5e78249190a079c0d14009893200144fd89cf144e14844da82df000a28ac38e81b1103639e437c80130012279a009c1b1136a28940028a2b05be2f6c14c8a2110a62b7c15a91a7002605bc32386d28027283c8d38a2514560b7c5ed82991442010c00986791b390ad602d856515f1010e5128a2b05be2f6c14c8a210e3a469c50780130f4a161c15a401385be2f6c5f588bb0b123b2c45a8013008e010c1fa90091a6e076c151d14f0081004e16f8c211656004c38384fe853319cc78689a712120a8a0ddc3a913cd06260dd83bb186d03a60018871104a26d442980e90532411c354813f84a635cc4f3400987520fdc0048c8c821f094c40d40e9827e000a024c6750b95002617387d506660e44074882e800709444128189021e00240248003257a08445188dc110460c3c1088097257a13b410689fb024a44147fa8a250cee2c9c6988b3f07ea26d4513899914521f6c6298327116a076c00a9194800728c402480090f6e043c0c488251046126451289fb0cee215c59f8b270fca3fd456589b5144e000c6ef8c350d9a21e45f1816f0896238446886f705f6206498d42fb8c4a171440d4003944e26d433b86470c86000c40c861f0c3a2f6c0638abf0d2a3d7443c40038c86191c56589e7144e26d47fa867710ae2cfc593830905f628a41298e7d1156206c4688abf05ca3d7c1dd8003056e254a17dc3f50fca1c747b08ed717c6266495d856716862d843ab803f1442113c04f8b6685ef23740444189821e01240c44291939e0cdc4fd4189857628c2087c823021d05560d08f991ef1043e004810f061a0bdc0aa82fb18ae279a0aac10f00922894518830d00120bdc17d89e707fa20944e18df5031205543388291012e368c2f08601072e0dfc18c8f6107550e5e17d89e7075228c41fe839707573fb49698488872f0bec4f382e11ec230ac18c410f93f628c400482f7021e0bec1fe89e6821f002417b82fb009228944f383971452216c34086831f1e00dc482810f1a550e5e7b0922c85f71edc12682fb0cb625ba17dccfd22160e7c1d1843104ae00fc01785370cba143217bca31104a00243db879704920bdc4fd89cf136a100c16f868485ef00243db87950a62226c1268ed7203621ac885839f169e19743c842ed8746197432d877c857728944fd8fef139d0a4e813809703b642642f0425b9b0e142403a80ab075504e632d881c801300246d840cfa60a1432004c82313f600240a080491462209451280cf145612645138a29136a11dc5d08dd30bd2317c4e784b910ae19c434086830bc20e5c03a809712f605c45ff8f811582101422c40cf946238fc004c823001227ea05ad3710a4a19741ee80f90c7207041c64009945602d40248a310a4200246c88ba1139e11dc69881390f423b5c401838d007e033c12d413998360aec6cc40098a42289c51580b5009228c400481390526273a15dcb0113310a4e3ec87d710760a4c95e8a0f234e0aec66987a70f4a1fac3a88bfd1d9e1b4c42a811f08ad0a4e5808af91332076c1a6829285771f643eb85950be245e46058cd313320aec31b81ff202e23f439b897b097205c456790a901ea1afc32a8855023e358a09cc049146202d400487d90fae1c74201833705da4af450791a719a6321427b87eb148604e2176c4db15f22fb40ed8293904a133a09cc3370fb21f5c2ca85f122f2302c66982bb0c6e00dc46b88fb118607c476a40098fb21f5c53c8a210cfa36ac4f38b9f139e04e450790a5133220944da92bb0bd200243d287e917fa1b42004cc730b2632ec004892682734dc433e87d90fae30b407a84fd0c82058c0b8852512f60f741ae40b5944a01261288a31016a0124176410f85c20ea472e8bee8007314c54b8e790e7a2f6c22089ff0006229a024c823104a27ec4da8499144e04e4129810f13ce0ff417083a917de35cc6d582f71e3a0122087c9fb104a1264411810f0bc61edc4428ed709f20fd47f08c9910a2442c2d586eb0b921abc23a41399046289c41289b513f6195c7b0912f13cd043e41289b5093227ec51387151452094c14989e707fa0b841d48bef1b5635cc2fd82f700930e3c17d81b30092188408781388527289c41289b5093227ec38a8a290e7a094c3db8885070e1b0c76b8ff51cfa3e3c27c8c85152e314c1fa890711ea3f8464c8851074e) (q (ReplayFast.packedGroup 6 0x10c28b812501e2322402b81a302da06cc0ebc67d144106ce13189ce82db010c28b80f11912049402b81a302da1a0c0d941bb8a7212220d9ca2b139e279c6da816f145105b6078816d0249015e64484ed144a19dc0b68057145505b65ae925682d72a840b54125904a010c18781b70426000c28b8169018e32240928a2b036606ec32089e705ba3a140d18ee11e7e1fa464289430da628dc4be816d06cd06ee021800302d2031c09281bb13ce0b743018855223106ce4e781b30fa236d47ff41bb808604940018169018e145c02041b39912145c4e78263236e4a142b58e85206a3bf46298feb1ab1068e5278a5313aa038c4f541958a723ee424e41258006010c0b480c71912145c0c5812482df170c6858aa9081a19c412d40c7800621ec0b78003108e2ac487980c70a1a14dc01f416f8cba196c5588b9082d3289405281439a662c9a044c9870bea294a02bc535054a1f4442a87c900ae275c4e885b7064a133202bcd0b1299013e4ed847b24a9010e51888230112010c0018825009e015c801823b0aae050a027c0030bc610940b48187200611d4437884d009d05a62f18381047604fe81e86a680af010c001888907020d844128057240504769858998809f000c1af88890dde1bd42d3857b1bee013a044c11d0282022208ec0430bc60474412813f1072050e03b9202827f000c41280430bc611d41c081872406000c03b85a126e2179a08ec0430bc6209428b811d107201dc64481259a6637ec4e740778006222499a8fe11dd2326403b411d8006178c23a8381003221bc1ba880481e3029400140439046010a067c29b0bad010e5188043144d01de0638d428087000c0218077019e0c244128449145628a471f8b0f23220fd40ed823117b2480a067c0cf0113000c5158253139e28a471f8ae71b6a03c203bca270086000c03b8b8b059a054c16680031716400c412897b13324aec5078b1718b501de5158089104a145c34589cf136a05e416f904f18a6321403b88151b5a06cc7b682f917922ada03bca2b0112000c41285170d16273c4da904f02f22a5c16f85c31cf2206c701807713ce0f4c0528b77073a34bc42282a280ef361c03b81e0819f09f40db40898006186c462862b024a14c473985b1162a22da021ca310086033c0018889023a279c0448825027d02260018825014e26d430d8089024a3a44212803e827f26d41298d72824b186c40f411d80060f4c20e892500ae3ba4697836106be0974105858a819f000c515811d146e296c3e8896924b6186c067411d8006209451585170d82047440c89cf014e038c30d89e7019f0f4c4308ab101f2033a08ec003104a26d412989cf145238fc6b9903b01e3279c05289988087010c51840e9968a2a62021c0e90086209400180a714561a2c4da8a2101d70c2422486871fba3d1459f83f5172e2a6474840e98c36010c412800303be480c038c1ff165e2a6421287371bee359455040439462010c30d8c99104a273c0388a370d0e3d1468583f51fc227b2038c0711455010e0218a308113022400140e798322142021ca2b0086209451380030892039c34580a700e227444d68b311fba3d1467b87d9172e12e45f68e9080e3029c3458179136a0b7c827881b00e22a5a073c5170d82077c64489e7139e038e7428efd081a342c5548d871e0e18dc04185c71cdd031e00183d3084221441cf80f11561022631f81390c72146c0798ab0808728c44128a2b008602244f389cf081a0d8a044c1b70a2e12fc0018889070e0f4c42887a1018e022451340c793a22cc42338f44811305e468f8efd18a62a5c0448dad102a20d44da4089903601c67018a2101063d2a021c51703be01064f38023939e342c7c386711b1a343a00bc5530a7500264508008802719e40eb86cc8013236454b80891001000e411825101d2000c41289b509320024009830f042227ec10684c1012e289c95d899914562fbc10d8c7b13cd004e07488250932004c0048309000626d40d88853144a27ec513825314521cf401188190d5216fc2de8bdb098228ac0a18041002e05bc3238f1b077a1b345e790a105f21884024841b036623bc70e4041836219e40b480e7023a279c583878b1139005e00181b113f620944da88530d5220645ed85bd0e7a005c4f38bef01c60fe40d98dad0e1e161c629401780061304515882500822afc00b402380060014513801314521cf412980e913f62894412849900120c2400189b50362214c515802302de191c78d83bd0d9a2f3c85086791ae6106a011c003104a26d407484990012004c512802313f5010629e910b160d005e21989fb1166412c7f981db20520c9c03a809712f60d140b880b70426005a011ca2b144e06c4514873d0bd2050c0118a2104a639e409f881b1ae60b940208031006619e40b482f31c0e2c1c5f583a7113a11542468d60808339e402087a50b0e0b1c0ca404197d62afc46f889d209603ac7f98b75098a12447c08c850d8a0a6c22c4023944e17a4514873d04a606c4339917d134e17342638dd31176229c0874013801203a45138825093227ec0018013000a28aa009ca250362004c39b84b922fa3514510401383b607fc2674009904a03a4001883b0012273c4da82df024a4af44fd82110bc6001424c81b1144a289c2908a2b0bd2010c1298a2903da079c2df85bd018e) (ReplayFast.packedGroup 6 0x3bf41188c5311ea380c58285231aaa0c4418a88551aed031e0c280c683e32afc77588f705ce103481a8ed9148607c2012c11f0f460a6440b86fb1dfa08c447088ef123223f4328802504960f2420683951b0d0ad6206873e84fb17dc008827c854730f43d18841023e1a2c73b8d010c920a8c7758beb1f2a3fd464242a38e9e09c415c87110fee150c27a8596853f16b43b685108533047c3868a9504e2362213ecabf117623a4469817700c5098e2f585b71e8a3dfc7ee8f09053e2f8a12dc5ad0eda2022118ca970c6e2d7c49642218e8a2da210dc0351cd60d0a104c517214a02ca0f6c0f90cca09320f3c6f717063ec20efc5f90b5a4c3c37a86dd0b91075e0018a2f1ec202940e6c9cf203a27ea0dcc76f177213920d1c755141d05a600183ea81eb343c29c879081db14e43bf40e78c5639ca063c3d103ad01de45d8f4d1149011e07f80438eb23abc3b540039046209407a80c7133236c40d18a270006010c03b89e702d21edc5ef8889018e34ac0dc80e70cc6326416a80ed090e120c1fa91cb039a273c8f982a9111602ac05382e118fa0bf41d9804700c2233c7658d72839b000c64c82d50cc622243db80ed0906073436a86df06f5039e001807713ce0b840dc87b71112039a03bc0030f6e01da0e6c00311121b5437985a51bed068e06380b31a55010e412804282730c3c05d92bc8087094402180c7027206c490287b700060f4c12682ed087104e60218005146228940d180a70086000c09c83d30f6e10e43208ef28347010c10d8a31144a010c10d8003018e327459383f50f6e3b143cb89e7039a2cd20a1c5e3061e1174547809706c2212c6ca4139a40a031e41180c682673fc452040c781ea031c29f4125824a275a063c0f5034628a409c800301ea20940d187b70266031c0b4814300ef01dc21c85a52135050e053814282d3000c3db861b10c217041f38524818f000c41281390266031c05380a519122de40f340c7826604e406389e71d9a288209cc0f504121edc00182d7110e203c1b789291d8904ce412882301ea086c51880f503be07b4099813900060dd43e5821b05ae221c51280a50cee216c1fa8d3323ba11fc2978b148273088400183750f96086c16b8887018e05a41c68139162a4a8c3c38487177616640bd845f07b6025c23091d8826703d409982218006221c3db836e826703d410d8a3103da062c0ef80f5026605a41c685d91fda3b120b4c7b700061e544948e32826703d400187b703da086c16b888702d20d7c0998b15144a19dc42d83f50a5e47720f6c0f503da000c0c387cb06ea17f41f283b10a35086e4e9800283db03d4001899503be0b5c5ef82090e6a07b4518420980061edc16b888706be1094104803f0b4a4762104c17f084e12120f6c0031b62483c3db825303da47643ca85ab0b4a14ec7f6851b1ca21b7c2ee41ed8006145c3db8887007605fc3508077118e32244f386631036120c2de83f5141e273c514897b16a2410c56c41e7949e275c82b89ec83bf068c07a41d7a66a120a0d9c35f202e00745ee41a38006221c3db90d2827f17e409f40f59b622094021c8230086000c0d981a3008603d400187131f2621cc0d88e0b0412474c01f40f5808603d400181b390e6310a07ac0f50347010c001887310a626e43548b6b0287322408740f58086000c3898f9310e642045b58e0b0eea00fc2c087ef1a3103761b6818100d60372021ca311046010a078cdf70f3103be31885370cd9010e51588250085015e02b80e99bee1ada02bd3190f2e24d433d4043944e03a402b8043000603c40778c9d01ea084c22489b51dc23a143748c5315fe3214483874f1c7e28a4129885718be0afc6a98d7281eb02ac2249017214a2884507867d01ea395440940ef8086015c07480f113ce0c240018449070e10744928f3701de3ba453c8d310cee19fc12e81cd0fb21f5c3e8885b172e04dc79e8147007e03d436890231422161451c84d90b0503c60218a2481d303a451340ef800610744928ee9039a03c2074c05701d203bc90140f181f22ac43ca40ef8086000c1e9841d124a33cc7748e810906000c4928847049903a6074897b069226d2074c04300ae000c51280f101d2084c18489e712f626d45148bf301dd03a65c581d701d103be742874f01de1bdc5878cb9170636042088fb70f4a3faa02bc057145504968db8d0a80af209402b40e193aa27ac17381a280af273c07092030086038428b8057015632240d1814304263b840bc8efd152e314c4708b05024a279a0d1c9d513d6068c77e840d1552170c28441a38f9228d434381a281c30384515411b8b2a09ba070ca2701c220944e7804300ae03c40d9838701563b844cc811b136906ce3a783870156000c224883b13aa267c41289bb05be06e408d87d716be1fc43d2891a823705e43a78003089220ec16f904f037230846428f730236245c1e5826d06ce009411087f71b8e13d445840b5871a05aa02bc0b500ae010c0d9922d13e106ce05a8057008620946968c89193a27ac4f689af1392264c4ba90671dee1a647708179190a06cc54b40b583be010c512867d1442077c0218a250cee02d20efc8251456010c02b8d2d144a273c7de8a27136a26644bd92bb05be1a6477e8ee110ee32140d9ce03179505b603e8b96824b36d481a8d8705ce10345d24057904a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a43a0817f11221c0c3f28d0914521ed40ab8155182d055e11d8a0f133225ec3a48843107e0f1472c854b0a8e37320aac42102fe22442d5910f049a120498382a8818f1a840bf88910bfa025497486ef02c216ac09384a6807b0fdc08084cb015e055c5148169014a22440aa80c70f6a1e5439c824d007a14ac98382af141e26644e792cf067225ea063c891007e4cd416780c70f8e0eca0abc8910bfa061c06682cf258212841d38eff07610406057816911221ed474c40ff82fe22442d686a10bf21bca054c7790b5a1ed474c880d0aae361401f404793de27a41ca89e4808705a40218763015e132c27280a90c7e03fc0be8169008e16b43ac86270ed61f1c14f87631e0502a60ab876301520404313876b0f8e09fc166803e820302a414084e50ec618b427f40a9808e1d8c2d680a90ed6040416482d323ce307c35940a98b5a0f4400d80a906190f4683790f70c5a1f7c0fc879082af011c272876307a218fc07f815702fb107c244415782fa03fc31f87630b5a181c35186ed0f8e1dac757843102ae20321e8c76307a209fc01f82810c4e1dac3e382cd8592202c371880c85031d8c01f84e509fe0b343b187c70c1e1b6213fc04709ca1d8c2d2862d09fe189c3b587c7020209fc0abc28102ad13fe20f8d0e87a316b4303855d061b307c186404787a2108402343d191221d8c1e8818509fd0f46448876307a213fe3e38809101616ac82c43d19122189c1e882770ea509964488265221e1822272c76317aa2f4418687590c4e1ed4435430d8ec61acc352428782d206864488763207e0682021c0af02d2132c27f8db7138628c4272830d171a0a1c3da81ed10423b5c8a98043007d12be25784ad221e4c1c92680f9254e198227fca31136a28a405781690996139427f83f700431c0c36087e513f60084510409399fa00fc31f817d0126259227fc7b503da18ac31c862710d513960b480af09961ed4410933509c913e63b989b4854318ac40f8d0f1fda14e48a4424b8e961d244cb41d7808a27da068d10f005e093c06841558f6a3d22057c25107ee02bc0eb8155046e05a43b189b5235e1e8415041d7946202bc4da81d70995055651283f702d202bc0aa824b002f1d8c0d087b510f61e544a489630e362a4c00b424b82aa48120b8c6450cee215c59f8f3f1bbe2f8a0aac0af0a7e05a410882d70ec6092c16b87630f6a20340b8887b02aa1c6c2808bec8423084408692bc82e31d8c56e40af84a228c405781690e061f940b88a24815f28c427f8c9d089205a43f289b507ee289451489e713321d2c68690250a1a13e44e792cf163a413c2159009190a2fac97188e70c9a087c41f8ffb015e05ca27cc44906120da427c450d944a40944cc874b07ee1124108830f0bea17c479b89cf259e2c74827842b190a4b8c80f44ff946228943f2816909fa1c0c0b8c9b507ee28a44fd8379235e343481283bf1f1e3fdc3268c851cb2233c7ec827302e240ba27ec0a5099513e63da841d09c913de33884ce89cb07b495287970f2a21ac44d825d0a6e0f444a844d986be107426093071f6a4772267c1ed099b122429b87dc899726d44f3804507ed01360268ce886d319dc3228b27167e28ca01ec03d06d10b8676b879505c224a43294483883a3cdc8a6839d19e63a0424144c7907e33a4262c6410169130668a8425248912ee332902c851345341448737119a453c6f793351a09000e001878c8397000c0e544a78006185a251c0030d6910de00184368743000c1d04233800608ca1bcc00306f1127e0018c468923000c3a6448f800630a2246c0031ce111de0018a7688e3000c75843d780060f5a236c0030c6904ae001812a88cf000c96d44618006437a22fc003091d117600191da88b7000c7d344578006475a220c003237d10e600192208837000c90d43ef80060fba200c00312d50cd600183348473000c11c4237800608da1fcc003141508ae001822a87ef000c51743eb800628721f3c003147d0f96001866e87bb000c3e743db8f5e2a2a13dcadf04f5088645d8e6b05362bfc110402197ca2a942a68045155a38346508f8f152e321447a88fd11fe239c3d880211ffa09cc32881750d3217bc55743b391220eca125c67704950f4e3388488879707b41cf81c1266a0e341e4c53709110ade41f8ce90c820ada1dec5f100290eee21990e51591091e39e90011df61bdc80280371e7a101c6f88abd048d00de39e86f7170640040f38037078624348658842876747241b485ab23450eae1cb83a987723d521cbc2170e7a1bdc5c18efb1f6236047a943958bd63f8a1c8c3891eae2faa0b6c16d1e890d960ff902906ca318a1bfc7372496076c6a3891e86f72be40a9436f828e10621b3c7a110f50cce44187f4864b1ea4324883e86331034592885a85f71a1c5da42f390064bca176c04513e10b8644c880885bb28044ea84030e010b3620f850c83b31e843cb879505421db44948de703b10a863cb84bb10160a8416c42c79006226c76b901b092a1e4215fc5390f3d0ade75180b484db1e8444b424b99d219143d0885e836b16dc3438f7f16863f7459f8be280c300840da82b71b1e0c0422d82e502ea436c0304231907a3be20f8cc3d0f46210408f81790e9e1a2c324824b157e07c47fa8230849730f432481790f461d3c138826d156e1fcc40a88170df2) (q (ReplayFast.packedGroup 6 0x37e0d8864505da28ec5b680df171104ae0d8864510860e9c58381b10c8a210c1da89e6802f00240068a310472005c22d8e05137626fc4e08d31173a2b6c33889b7135e04ac24183a7221e210c320881c802f28c400b8c9d02fa0734512800d08920c240ab80898fa2303c04441cd944a170c00b817d193a28c41848449145202263a387d1161e215c34186811cca34346e88221172d005e1098a310112005c512800d2232399422480450612343408281579472046e71f8c0e820b3b843a187d1173a3744607868302362afc5cb893305362da200bc00d146202240b4835f0472002400b8a51161e0fd402291f113d604ac26c81550fce041200bc08902d20c240048449002e26142fa804506d204ac4f7401782d2084c22487430fa22c3c698885707ea0114095811b23e2279429c8016811305a41848009001a11245298089008a0da44f8812b08f64d7a095c41d098247c4309853309ba005c1ec400987ee0024512410189e61fd2004c449015613f40958157136a06c413c864502fa00244ec89a305be01145f0883f064a10ac4f787a1111e29e451c80131ada201a004c44909fa04ac0558157136a05f40d8864510a609e441f8843064a1eac1e383b5001229e457a8027157e248c49b808102022f3c3a389d113360b7c0f2920b00262da420c8b030e89002627e812b04f211240558157136a06c4322817d0e8e210c1da83c7107e1eac19285c303962f3c01388bb157e24f404089cf05be34fc2f680131b5a0024025c523152e18a40258da48397214c2f889cf05be2bd445d8923116a00544cc81e524161b9c1b7831482af32745188a25001a055c70284c9137e26b44e0898f181e215c58781e50d061a042098c53152e2bfc72f8dd103962da455f85950c9e29fc421415784f2055c11287d1181e0732112c9d913460b7c0bc8be1085624840e8cee11b5e2b020e6c7470fa22c3c42b86830d0234347328dd10396088471541cb8d021a0c3e885f10d8e3fa41378c53172e079457f8b6882af09e40068a6513b626943a582df03ca482c2158be1082a104c2b88c531c5a2a5c97188b5157e087c1de820e825713f409589b50396055c09041cb88520d8479b9029051e34dc1054157825626d421481b106c216ec02289e912be0c82095ca25001a28c40958f3702ae06861f8848b137d055e79b8a7909fa02ac2248d0d02fa39940ab8a2882fb003451541579dc21d1c3e88b9d181e3744341899b1c56009c15981e3126e16545b4412b801a28c427e928f213e1f445878c0f07ea36548f041018ce635ac81140d5957e344c19940b193da3dc44f540af888210da054c4c31499021e2529306808717ac021400d84a226d4006849907ee02cc032c0a50ee5018653c89e9250a2794021c69b010d00f626984d71bee47c2014cd9b0dd2079a010c64514490036002800c802f134c364400d9462094400b803d001a010c01083e708ee3d12010c1cd1369005e518800d00421c7402187e500ca00a401080af02d2099400b4029807a003402180290c1628c427c806080cb0e04039403d807a00840068169008602bc0328a3104a21c743f2847500e706d451040658ec62dbc2d6861080c33d141f3403d82d200847b08017005302bc0b481a1004100360b480af004200f4006806100ca00a41a286a10ec62f440aa8e73007228c439781db108a01cc3d087c7039e0e9c42083f9139e0f5c76a40738ec621145b1871b0962117c0e7406582d202bc0108043007a003403080290f6a1d8c5ea8bd118ba2f1c04d91fd00e600ac29d8794805305a40578021007a003403087630d4239cc4f38bd1218600a43d0850f07ed00a6032834503b6140c4e7809f040a0c848ff8073005600a425881d10e3501963978b6f03b6182c6448311139d00360b4876317aa00fc3b8872d09d21ddc0868bd10e5e3e6430785ff03b6007c1608065015202c43e3800d074902c63b1880d092e0a0a054c9b501521e844f38edd07ed02a664489b502d21d8c40684970e3606b412881cb24e60ab2032c76317a217f404880d90bb601943e386d8807b02bc0108169007a0a1c3a0801680c300e43b18bd5111500f6448876317aa00fc3b8872d09d21ddc0868bd10e5e13441678f991bfe16ac00f87c702563ddc15485fd01220352010c25100c200f40578169136a28c41fb80211451018651889b5145202c4054803d0996010c05783f70d8204040e6806113160552080c039007605a43bd81cd13f6027c2188aa506420c9c3d0822518962e1c38d40b194520fdc4da80af02d202a401e84cb008627ec08080b1068a055c0aac09f08c902c635080b0820317e43bc85ad02a902c604a8b5a815328c44da8a29016202a401e8043015e0fdc12586c10fca04046848e7d0476266403089fb141e0de41df8f8f1fea2aec32490ed152e12f487440b1945202a401e84cb008602bc1fb86c102d21c0c3f2817d047639f44bd89fb141e0de41a083bf154a3e3c3a48649190a0e44493893f1fb209cc2cd8301016212a20bec2b1039902a605780a902d1055e23c89fa82ab34245f28aa51f1e0e2432086490f422fac7fe912902c61724376410181561b04030c9fb13320efc42186491f1e3fd40308390807b28c44da8043020200f4063ca2914420e54507403d8202132c02180af007a108435080c707ee) (ReplayFast.packedGroup 6 0x4025851701663dbc1a48209001228c4224817d008a00d2025c9b5009628940068a3100ea28aa054c001001a16dc075404b944a012c000800d146200240b48a79008a19a400d830908920da405482070186399477080c501ca037c59f8fe90b2a4b9a072c0310d06059c50740c592f225f433e849a8187261c50c89a508f628ec008885b167e392471b8b9681531d9c3b982ef095e386428f903920c2156c687863d02b2023a025ca31009628940be807581ee273a025c00914f20114000816914620d8402589eb146a2dc4884856f00ea08147a5840f09be14cc24e87171005012e0068001146208e4004816900ca012c0558045089205f401a800d1462002453c817d089202ac16d8361000208e420e8b71221215bc94e82050406103c0b1853325a221d2025c3610ece1dcc20e8b710ade4a74358840f040612b406280c30e62386201aca79250a126c4f240098012327401a8517016646b408e4035936a00d4004800d1462012c10380e501de289405480f782f2413c06f40a99dc239944b9899101522732077c03500120394154804b06fa003400081690e0608e4518871d14a641b44ed89a51a1a0b7c76c904f0856441c1fa82b70f42396476b820f02c6080a072ca25006a012c1be817d06120034004820702d2327411c8a3108920da40728483074e443c42187bf1dae1312072cee11cca25d44c989e50153165415980df0d06059a025c001021a05a201ac009193a28c4055800102d20034224804b021a081c01a80a913aa26444e685950e6620ac159814b01bd00d60068a5313b600d44d28d0d05be10ac4908ed91c5619341078ddf1c59012e79b89e6801326d4518800902d205f402580a9a09e02a206fce651a1a0742054c1791cca31b40e88a248097399402280010cd211244ea89c912e6343477085f506d22d744e6875b0b2a3fa40b38683152e037c55f4009801228c201ac0f714a500260008b5d02d219a43b48449008a002473280350eb6284c4e689e51dc234344908331152e2afc5dc87a9098d00d65ae80ab042600d482783310095021634583251581012e6368e65015608445128ee11c5638b4107403593aa27342ca873304de20aa004c00102d201145ae8769001a1c745298a1913e217c40b88bb906ce131a000c3f7145226d40008085000200d428b8009008a2b8c4fb4035806a00041a483470a2e002402580a90166011425180fb008d02a602281fa8097214c006804a806b000401a8085814a02ca01ac1b1006a075a041c62b1c3d00d60d8800102fa1d0c28b8009001a1f4401a804b01062e74348868f01660c242248045094603ec42c89e501522e5a041c04513d1012e0228cc4806b145c004862b1c3e128a000c0011369009e025876b0c2a339c0774001800228a2009c08104ae1daa000c02709f20e1c0b4870302fa002436084490e86399401a83251a1203e40728beb1176021449c81330b6e0e644538189103600cc052800107163fc45984001800222ec45388ad11aa2bd44798abf123a26440df8013010604ac595413388921b041c380f9026504ae4658da50831021601a800909f2009c22486c102fa05a4381838701f204cc0728d09064a399455f904b01a204ac4f089ab010a0c0a095c87f1915039622486c102d21c0c1c380f915c628c2019c5b700661a240728e4e81f334243a183251cca1f44587868b10ae052c55f8beb15ea22ec48e8a9711be24e44798179085a07a414d812b1b5a10ec0df88170dfa0be417e8523046100d60d88a3101a205f401384f900121f44587803513322a6c5104035870e1b0422489990fa2215c0a58743006a2f84510881705ca38341cc8234806b1f4442b814b1cca00d455f8a210f5238342168b96806b1f4442b814b123a072c20b829b24ea086a013c00902fa03e401a802713b213e409f8a6b02030b7c192868b17c239940bc904f158100d600484f9027e03e401385c3070e05f436084490e860c947328d09014a078c4d5830313c2079455f82df0622247449981470832332c01a8b030dce1cac0808b6883c7342473283250fa21a2c42b868d03c62c7456041e393222afc48e812a827f108c5aa40f9945200240d8802702fa034451887430b861b043e88b0f10ae052c96789cf0ae2104c4aa40d1814a13e2013ca29001205f427c80a515c6009c518404b8c5618e407c80b5103a207c06840278e863cdc20e87d1161e215c4cc80271e6e0c241c38449009604fa0e5c14b123a253c3498416827f052c4bd8a0f00221b9c5e68b96804f009c11d412b8e861f4458788570d1a105c7f481e304361b9c279872a81031d6440f803e80971074013d05b027d005e348841110b5004e57a88bb11e604aa004c3f7144a26d451484490012005c27e8221036219140be90b30e8e0c9441f88430f560f1c1da81cb179e009c45d8abf127a02044e782df1a7e17b40098dad009622920e5c747089217d40e5422182fa42cc5188c9d044a02243a387d1173a2c3c16f86830d02104c5f08a971cca374455f412b837e1a64452410583d634fc18a807b209503563a187d1161e04146e8841301a9037e29e864d221e20fc3d0854705161b2c017867101f2133200bc009002e26d451281b1001a191409591b5008a42746868ce910860e9c06f81cd8f522fac46f8a2102af2e247a18d71100d))) (q (ReplayFast.packedGroup 6 0x1e84320885d1f2a037c1638a24808b1e5476b8233203615f48e8403384a20fdc5148045136a01741df8001006601b40b48703036205f43a183251086192c4e78e65154a40cc19582df011601d42f68e2503ca3c6203ac377032500ce019825080bf0004006804ba0b608ca019c3f700ba012c514800d008a06c44da8a2b10a61aa41df800109321d0c19288430c8a192c5108e65154a2afc5f588bb011623a449c8399114e206c17c818906ee43b401982bd1275012e02289b500ba0efc0d888430c8a132c85f8a24808b0944518800113f6017c043808900ea0114360804b203a276202fc087000201b4044805f00e9012e1df800100da1d0c1428b0f1086100c0254087810e28c2045cb0d12b6046455f408787ee000424c8309136a05f402286c11452399402e8be500972a942a6804a80bb00044fd404b877e21747ca87d10e860e440258d89057a252a025c3911b122f8440b82e308762e0c7db404584a228c40008499009601d404482dd1462000424c804b00ea02244e780870426011402f901d00ba2812044c001001a11dc2374087801a28c40008499009601d418d8e6526060b74686868303a205e47ca89ca80eb000400689bf1d9242da02fc001001a439c3808a068097012c518805f07ee084c265838714521d2c4da8001068a1264184817d235e39943e88b0f173a1ea41fa831f03b610ec395881717c23a3c7ca80891401017e51883f709960e1c51489b502fa289402ecb0f173a052c7328d0d01aa3e5406f404b9462012c02e800d015e28c2025c04b1462025c03a817d144a00340008d0300be1ab442c885707ea19c41938b950bc101d602f88570ce2388202fc00d1c7d012e0068a31009602bc02ec00d0342003402e811b144901760068a3b0002399451a89fd1a1a3e547fb81d08097003451884f121dd0006000825080930f3c44f40278c5610f2004c28904ba0452000c0011fe20022000c3f7136a009c28b800100ba02ca01ac4111ea5009e51889b500ea03440008169004e003400486c1089200d402483811442029c5158b430152017a024c035004e034403a800d1d2211240508d09010e12fc1928e6500922afc054897d13362844008804b0185021e51d898712b216dc343807d05f62d0c045403580020024360802701a201d4072816908920e040be8e65010e288402f8999141e00d463689ce80bf2d04732838109da1d9c4e782df209e05e464288e712f6266449884630cd6017c3ae81db02ee2bec05b82190685021e0be8e65070200040b480090d8228840438999141e00d41e38be1117e210c4bd82f5019d00d64bd8b410022031401a8abf0185021e7328767095e03bc043875d1331021e27680eb010d03be1e388bf0dae2102043cb41010e1f6410d4087883a2a5c55f853d10f64bbc04340eb826e44d2067c1190ba9030e31b8a9710b239ac06740358d2200d203ac9b51462030c0be8075001a0344004818701ca183464883a7221e21043d08a9e818726d4518817d018600240c380d102d2009c73289cf05be413c0bc80e514422d0454b8be1157e14f43d4910f107e190443d835d1d75030e00680d11d22000400480c313cd0396006920281870d840c38b710ade1834884910f040a18543ef840e81172cfc5cb40659476261c17d89da8093040419289d109d616dc7328d0916623f7455f8636804f002400080270a2e0194059811d0092123a032c00100bb19a40b44027800205a4013817d00ba019404589c7135a25c4077898f02f204344b389b30022039406180850c9603aa077ce77014a26ba045c08b00cb01944da40eb8172210a072c7ab057221041388d2681873cf480340658002002402e80e7004e05f45188e65001a019410389cf209e05e4636823b12f62664507801101862afc062c7a90b2220fc2a4858e818718dc54b8bcd10ad01764da805d011705f40138a3100eb399468489cf02f2413c042405d801217f40558027000205a42e181f3033a1384271809507d2144c03a805d138e263c4d681dd011626ba02ec0090002009c061804513ee01744f040c3804e0034004800102d217f40f984e1033a0fa4271851300ea025474880c300ba480a061c1f309c62724045cdcf0e320bca03ac3750ed20b2c0e2405d8bfa07cc0ce84e109c602541f48513266a09646e7839d035a40c2013c9b5000200240b4804902fa19a418485c30d821124013897b1462266408683250476283c0088e651a1222ec45688db11d605dc2ea80b700ba022c025c68d0069009e006800102d219a40049203083a009a024c66916f900d671b885a80130fdc0008009036226d402481690e06012c1be8035144a00244da80450362191442183a713ce108c670827a809705a40d8800d061e0114086804a809300244da81b100ea05a4381804914f200d606180351449030e0068d0914f2294c50c847b213a33a46ce8e588093030c03a80ab00124af40be8a25136a39940d88d09008a11243228ce90f522afc024828d0062351c6b686d30b2a2ebc4f240498c8a2f3c54b80490d9a286c6b5813d18de2732061c0010012351453c89b5036200340228a2b006a27ac51a9125096a2eba01ac1b1008a00d203ac009136a06c4006800102d2043453c8045009728ac51280359a12191484e81cd19d100264da804b0a2e00040598f6f0242) (q (ReplayFast.packedGroup 6 0x20fc3208841074e015c03f88e30cf60c1c7d4822d00a614dc2b1407f800242941ab80e7146208e40438831029e2c8a02bc00106ae015c07483070a6e08b202dc001023601ec090805b01a228ac413807b13ce39dc03f40d180f6017c26d8a3100be279c7c380d080ff27dc5208a6314e226344f085b7187a0c942f7807f05ce2ed42e8864b1b4a0c4c7338e8e80b70004413811b00be01ec090844900b60eb402786c101ce02f64f38a31017a273c39d897a809f017c03d8a3113ce013c26d8f87139d016e03d805f023604845ae80ef00be016c31f80f7024b190423340f7800218e4687805501e614c41b540ef93ce043c07b404f9462013c092883f1082047c09589eb12ea4a144e489e913da0edc5a5881501dd04ae07b80f91cce3a1400b873b03a22752092d0730f460492090c05f0236026403d807c813300041ab88031bee158c99b929d0f323d8c102803f013205740dd411b8002017c05d836d023603a208eca311cee28aa08dc07b100601f65158229146101ee002807d02561e8402f807b02362104236860b0eda370458b855880f701ec2d6807d0236017c0958dc10c0e047433287a10d4619c465681208257017c03d807d053e000409987a100fa046c305807b0fca017c38e8dc10a7e19949b4884126da11b42ac829d220e328c5104019800216b43b6860706e200645439085048a135409580670b3904ce03d85ad00be1db440682d309261e5a095d129007d046e03e805f023601ea090d1c713ed046e45c811b023b27ec3558a3082371db43978205226a1cb426a8099022a18fc333829f0c7247f40988664822b07fc5de407d80f63fc4000805f00f601f40078114823322440bf863f0735045608a889104b61e84332883f030a19041cd8a3113ce251c4e741159ce6102c2e4407d8202017a03dc00500be1db403d811500fa041e3c787a10232182c11b880b0a7e0abc6568d39020d04664fb92851959045603d823700be1e3c3d0876d1ec2420c4058ccd05b101f66e0805e80f7000402f876d0202003c09c807b00fa03dc413810f81f228c439d89ce80f7000402f8101001e017c51889e7139e361c4bd807b02dd0406000876d0d621cb460f913509aa02642b140f9948228d451b89d1174e085c37483b71b36103476c8abf0afd03de4c6898112e62e8c4be407d93ee25d494289c913d2307465384b91a7a25b202fc3f70002209c07c8d1d0202017c0d8844900fa112407c810100be214c07b8a2b022a21a435489cf05ce043a07bc001030e0db443f84290d2e2f9a03ecae301ee0c9408a88691452399c1c08a2700fa25ea07bc0f9145501f600687a3187a2d2456b80fd0c962fac55f88bb190a23c403e89d1231e03da08ac0f90282017c0d8832513de27b483986f7187a210432580ee822711ec51d89db176a261a07dc83301f60432080c10107ed02c668880b10c8a294c5009037149d0406000882701f2017c0d88833020204361c98a52820303e402f81b101f7191423340f9800a017a07bd0ab0ab103be00689ed200a3baa075c14d16c9017e000882700bd0396000818706da17f406d403b807618b47ef863a80570004448835700560614313905f04ee37da06fc24b142e1d844d140d19cee276a022c00d00890286413800080db190461f405f87ee28c402f806d14b6487c587921f13da280c06891f71f9a3f1c744406d80be01b44f78a0525160ebc22a884101a20f6c7c6845280db017c03686f70e7a40143e689e7075600a4050801703ce27ec068c3fd1be102864fe8a35075e0ff442e814480bf0fdc5138a31014201b402f80d113de27644548a3881a3017c1d589e680bf28a4050806d0dee1cf48028b8301a21b044f380bd002e3ec41dc884300be273a068c73d0dee4014045c08b13cd02f606189d0816746f405e40a1944e28a451889e700da115c39e86f7200a00a45128efb075602cc06282d507561cf477d86f7200a00a405987a11706288400b8fb10216218a043c3f51bee153c42d406d87ee02842e1806d0d82034452d8a6313da275c04380c3881a0b9c0618d0a81a328c40688a2881873b645a680c281a301b436080a10b861f344f383ab01a10356000889105ae102462040d1939e34cc1738efd1e0d01b65138a31145202842e186f70e7a1f348028b8313ce01b401489d50f920b9c061cefd12a902861fb8a27146228a406180a113ce0eac04186f70e7a2e0c8028efb09de27ec4bd83af07fa091c42e81f48187289c0618a28819f03fc35340c3818628c2062c0010f024baa061c0a10d823bec4f383ab016602bc22b40b7800217e481e820103e502be0008357112202bc45781de81671cf437b9005107e0c1442040af800222441ab87a1115e0a82050c0a107ed02a600083571136141c3ca87970a6e06a46fb83fa814308545188a2713ce28a410b808b80522892044c5370b05021e01a83ab1cfa275c7f382e7081a40d428485ed15b1021610b8029133e48ec4ea406d8756294433b80bc80bf044c658405d801a298c5278505008b191432c4033842e00a2006c2f1000309444da83f7001a017402f800102d200cc55287a100da0114265406d80da28c202fc06d099628c4219805e80db05f4036805d077e000424c88430c96399442e80759f2a0212036c1b11462132c000849900ba05f41df8843154a) (ReplayFast.packedGroup 6 0x167c0d2405d944a28c40008827005229e4007832900ba028c04f806e814714c4664409f8a7214dc000842501460cbc2b1406f889201bc03dc00d0c820f9409383d312fd01be00080870c7a3d8c591405d801a084c1848a790892003c0558353121e244448a88ed13ce1ba46cd817316c2083c6428abf212a085c52d40298892003c03d802900de34b40558c7901320b6c02e4099933e0cec4ea405d814200040378029001e34b405d80df0652279c5188d4b0ce2000402e80990016139c01685d90bc214c404a80c107be48e418387a1035a2322037c0010052279c00788270152027c5188d3300dd02a666e80a913aa0cf44c040a99b361ba405e833d13b202a44eb40bd8dd2366c4c289830153409457b409f9462000401480bb13ce352c33880990002002c02e802d09ce14c42ec85e107be030465b4099805a14e47f6833e805b12240168d0e80bb184c29b8489154200b60938d1a8053000403d89e70892003c014802d104e000402e8b9307ea28c4037cb271449017602e803d00de01141a889aa805b00a44f3800f0652000401686130a6e02a45508489024e199201ec99f06a22602016cdf700fe4cdc1538db9057e141a014c00113ce209c01e920f005200b2044ca51072e2962014c8331452289c5188a250f5e00a2016c001001e00f4212807f05ae0ca41c6802d031617642ed84dd23ba38f418e81c3048100b60008425071a01fc81380970ad2178426e806723fa197c1b5802d1bfa087440e403d884a01fc16b8785007a28944d887e080ff00049228562807b00f4212838d0bc2027c01f85a3011101ee0a18139000101be4c2898d1302366c1cb403180620a742eb817480cb00041ac81ff1626405c8a7801d047e38f2007c00f07ed017e0328a70801f0004413800e809f00041ab8323164617842138f7c806b0004448836d00f2061c16782d504ee120401f815b0c7e034c1c1806b1de1008e8a88f3a801f017c00780350046013c4f389fb206e289a027c00d1a22297447c81af009d008e01a807d004500d60028a310046003c4f387890fca017c38e920d006a27ec41e8d9107fa36ac2298575052a2f8a007c00f0046279c08e80419fe203ea007c04100be05243f28023001e1c74034ca0f1462098c510404180be05243f2804100f5014600086650ede3e645ea8c5d17a200fc034806e8083000402887b907be199402f81490fca008c1ab80411122061482f8c09084e1ff423540518fca017c0a4805100f702f402f40518002017c0a487e500460d5c02088910f023a4c91387950f2e09840288c6524710106007805f0e3a4af451881711449008e02080231a3901c608b8000804706c4020800f00be1c7403d80230f42210441f83a70c8201c40a9807f00020d5c358867b060e107c11640718362010401187a1107e190403d805f0e3a01c403fc07f0d82279c5188099144e273c17380e2813302644ed4023808204940d8807b00be016c00789e7004628c203fca3113ce273c07c810f1746038203dc001008201ec3d0849f107e19044f3807f0c56207c31c80c320e2158a03fc0010082003c02f81b100f61e8441f8641157203b44f3807f02a628c40738357010e0c843588e3c80ff00040d887a1107e190442083a7093e2e2c02c807f0c5618e440e80f380aa0daa03dc05f0362010402d807b13ce039c061c6c10b8606c44e780c31461039e2e1800f036e28c403f80ab139e289c0ee840d03c21184521407b80be0104007807b13ce0494259805b100606c4068807f0c5618e440e80e70f2d01fe03f8a3081a3200c068862b0bfa061c31c881d01ce1e6a068c001036208e42da81ef07be032c3c3818100d60b2c09a80f3007d032e00083df005e0dac16891d500cd01ee0ca81c9096d0106020807b0f421e3a03dc10700be01ec00787950f2e3634068805f020e003c3ca8d8d0a621e5c401804100f6032c92489e701ce18fc07b41078082279c08387a10f11041e02f804100f6032c4f3862b10061e543cb853101ce03de31c86412419039e44d80e7005e494412a8667007d039e44d80f32472197a065c1b1046e07643c7407b8082017c0d8800f1ec21dbc29f843f00f6041c65686711051026e3b7882880f71dbc3968bd11f3231746f7838d0136199c2ed816123fa18e406586e1032101060d8800f00be01ec02080e701de28c43f2805f0e3a273c04c89e681df00043dc83df0f7619943d0801f03620d5c0158373146220fc06e864111c63f2404381290c09039e03d800f00be01043ca879700b63634068c8450e6d010603d800f00be3d8429f88950f4220fc320800f0082017a03dc05f00f6017c3f281b1017b1c744f389cf1462026617382b480ff273c0c5831880f700040d8835700b61e843dc883f07be190451880870ff22f543cc405b80020d5c04c880301d1014e3b78f9918ba1cb45e8838d1bde026c33391fd09120e8425d400f8002209c007404f8f4241cc41e87a30f2e499c4ed824905ce0e3a007c07b1a3a0284000805f00f6013c029800f036201fc7f8883300b6044a03fc4db16ba06c47f8873710662114661405b821a1e8c4c18a3707c6275a029c00d036206bc5718832809f01ec03e8001104e00042248053001e013c07786c10179013e02f807b01ce2d741d6804e80a7000403d805b093e017c3d08357214a)))) (q (q (ReplayFast.packedGroup 6 0x2a240dc826a803300049b48665003100b60078023003a00ac00182370eca00b40078a8904d6003c19480010ede2f4462e806700760fbc6718af1060d00ee3b7803b00a2202201dcbd50b5d00b60078a8916ba1d9200ec001005a008c007801d1a5a02ec02981871122007c63c8329007a00ea029c01d0046003c4f3802d009f026463c89cf06763bba00ec0010006003c194876f05ae013c4488053132a0074204881080a7000444882d70ede292467183de809f003c011806f0006013c0078329004600b41b9800105ae1dbc44a866500d6060455a80d717721ef2021ca310872010a027c001004602ec007802300dd01368588000805b003c011802d008b4afc4cc402d801e008c03780030046003c19480610a7e1dbc01680910e5900b6000808d001e0ca402280a1005a289421c8b2700a5011600081f919b100b600082d7011a1dbc136802d20de2f44000806723fa20cc333402d8ede2f52011c00f0046000c7b0801a8047000c0078f610016000c0078329005a008c2f9804d007b000c38e87e500d1008e00080f109c61a74609804f004638f4293905e805b28c4000882707ee000c02e8f6114f21124007802d007a040402280ef00b500b6001805d14f2112400783290be601fc03d885b0ce23d842f9801f06e603a40428c6500590216000867101ba3244074808501b2103c838853309110216000867100ce471426f85330a4e0f9428a407b8002003c19480e907ea4cdc591820500f6103a03fc045144901ee26f8533093a2ae402d405d9462000c007832900ba002c0008d931922409c04b83f510b619c489c405d8ede2c0416b81b2801726641a8897a8007000c0058291001d011e1fc8337139d00ae1f68a0c8017000c005800f003727ec1a689988017000c00d80010056084c00580030fca02ac29680a1241e28a451889fb144e3e3c23a86f71706283c51086c1194213ea015c0030056002a00dc00f003627ea015c00f042607544fd4029845e2832005c00f000600a40fb800b001e048c4fd400b8002003c0cd857305562e4c0058cf5192a3d62014c003005228c420d802b0087110442d402b800200a4007800307f20d3c4bd8a29031a0aac8138b9307d6076c2218749190e12e45b98e94805300040148827042900a60008003145228c40148827144d00a63c787af0115006e1a7897a80070fdc000800f0006006c01580291a5a31e405d80c68053003c00d8029010a00ac050897b06a2268c4d083ab132500a6184802b000602ac0148a31145228845078687008500a60158029003628c438280a1001e017419487a1008e15543ca404780020f7c253806b0f2e4c64183402b8002006c00180291122003c194802b1a5a31e405d8187003e00ee01a8df3090a0f7c1fa82690b560a5a01ac001059e0b54023876b006a378c1c1402b801e006c1948029009a000c050802b00f626841a8898280570004026802b11220b3c16a80470ed600bc1cd811908e600fc294863b007601547e4407ba20a1b04062883f00f62102026c0010f0222440c38bc5008e1bc430a876b07be0b5403c40478c5a125200dc001000600a40078827003601340448cdd00fe47ac4ca83ab008d0226000804d0036209c001802916720fd41b18a6b13ee278452083f314c5013616b8029112201342d68785102101fe4c2833d13b101360008029009a01fc448801d081221041d3933d11822a8a03fc7a12116007406a404d8002006c00180291122003c19480bb167229241f083df0c2a16ac1c1863f044e111a00dc029003628c4000882705ae031402e401b8052000c00082d7018a1e044488995107e210432083a707062a8c3168df6800700040148891001e0ca402680031a5a02ec2fe8187003e036c04a80cd059e121c1ef82690761000e000804d0052224400783290f02400c042807f0142000c0a882ff00b9000e0009003003617e407f820111020224001855f07be129c0e99344811300042fc80ff0402400c00d888111224c3c5df85c91bee36e482f84ab0a0d02164d58351131901fe00080a1015e02dc0a8862b00561e04448883f0c821bc440882cf05aa11a403f802f266e14a401d820a80f7094c14c404d8052003c194804d00c201be4e7833d12f5018600085fd030e2ce4524806102be111c1ef85ab1f3a0ec2030c0010e4e2922026ca31000200a416b8827018a013402ec83f0c96279c513839714510136212807f05ae031441f80338c82207a014c7e5005200cc02e80a10002003c63c8d2d0176037c05989e7009a0cec04289d680bb000401980290fca084c413805d0176483c0268a1f14d627dc52c89e11482298c2618d9b05ce1bdc394881b200a3e5c0f585de809b000453c80bb241e02ac0268a51149e27543e48a3514261ffc8008ca30aea13ea02ec00f015225d419e89c8809b000400680b3204a29e4224800f015602ec0268d9b212a1ba46428e2d121e083c1a98e2b05ce1034726404d801e4a144f4806113ca216c1858caa806700a42248033014229e402e89130c8a33a402286cb14d6290453185470dee013202eca4f13d60ea4044403394620004413805d001e4414037803d13ce02f41a889a300662682037ca2500ba00a453c800f0652028c03785390a6e00046fb899d0ac636e4207406f80020f7c224807b045a021c6878307266e) (q (ReplayFast.packedGroup 6 0x409c000405d9f4a000202dcaab0001016600681bc80af0f54000404d879a0002023c1c70001010e0e18000805b0d64000401f86b60002009c005002500660d589fa802b1dac019401381420fdc518800700320054544801f0d82000c009802d108620fc1d387a1049a0e7c1fa8ad51e8a2234510402d800e02ac32589fb0c92289c4e782c31fea22b45f58403173223ac42c81750dc9005600a801f00321f940238a3100020d6c016871d044601a2016c00106b6088c0214015803201340168a31000e13b43f280151b82014e4fd89cf1d8e288200ac001000e2a24055910500a2010c41f85c3002a280c4d08a5b13ae447c7fa8b1d1cfa100c76a8fd7117a0bac17b4015800e2a244218275015627ec7fa83c307b6079c45992a91346441c00a8e6310b100b6026801f0032000c01680531462010e882800700a2210c1b189fb144e28a41e084070085014e000835b204e364c04b815501d501464fd86491332289c5148e4521a20e42026c01f0027000c00980030c8200ce0198000808f000c00f81ed012618b41e4403793321d5c513401390860e9c0f681c100260e8a019c1ed009900b601b8000803f001c0018237003e011c41987a1006628c200fca31003200b400f80070575010e1e181e6803f0004001801f006f1db401b401f800e441400f800106b6000c74f8a78805b001c11b8019004a00f43b6802c807b27ec4e78b991332289c5128a291c8a0edc8689320806f44d421885d2803f27ec4cc8a27144a28a47fb90d11c8a0edc01e81e680330fdc028801f003228c410987e5008600dc3b7800713f6273c2018b991e8a19c451085fd1059010e0008fbf1ec2031a00cc01f00a228c400080190a5a084c3f28037800e27ec51389cf14523fd41618337006d007e518801f00a2001c11b800310661e84019c2e10085007e00f8a310fca00ca028c04707ed013e0d18a26809b18f40408531062d01263158d0e808f001c023803b8006008c01ac00103da00d2011c00303da008c01d4047804a28c2022c001038621b2012c00303da33f401180248087483c95e89fb144e283c512825314520b0c1db90431fee40047d8803da6420422016c001000607b401a800303da00b401dc3a303820e7c5a784450912056c29c8793009a21aa01ac25f128a3e943dc879c8067001c10989fb144e28944e78337048e28a45ae8b9f1441007e00384ed04261f940c6820d022a007a016c00100063e942d487b91011009600181ed073e0fd4218885b007e19c41e440238002000c1d38fa510861ee4320896e803f27ec5188a27144a2884514867d048e216c77d844d080e101443386d0800f00044138003003e0074003802307ed001e000836d079a06c459484231dce4c64740830708fa01ac0bd80068047000400f801d0006008c4818025145600a600689991462289c02282a2804b000400e80030046240c360801f08920eb45188a27008a28ac4e78c3d0f46210400681790049008e000801f003a000c2248239004602ec0068003070e26645138a0f144a119c515875f0f460edc3278eeb1081008e000836d079a107423f8e812499007e1fb8001000600740cf836d079a008c00f8029005a061c4488079258212041fa8421019a00d41b18a30805b112400b802b80fe28c2014c00100060f3495e8475030e224407292c1012a0332011c001000600740cf836d079a02ec20e8fb30be6012469786651f923c4405f401d814a000a00bc00100060f340f68aab14620fd427b885a801f00041e683ca80070004413801d001e000c023801704ce17943d1878e8007000c01483f68007008c43280028053007468e4023803a000c0d8801701620fda00ec001104e0fdc00b80031fe2000c07d81b0802f0014001c00f002e006c00088270002003c00b801d04d6000c01181ff227e2c4c0ad84430052019486287368053003c00b801d04d6000c8528023805211c41a7848c803b0004413800f002e007402380031a39007600b80030046405c1218071002f00044138017001e002c00b800f008a0fdc001807d0056000c00e800f065203a401984668057005c007800b07ee003c015800313ce005c027832908ae03a403e853700b63d0422e8841074e015a015c017001e0114001802b002e054c51883ad001e0ca46c983f510b619c47718001000628c400783291b260fd442c8a2905264152015c001150a02ea00bc00f002e01bc000802b0d82084c224808d01420fdc00189e7146228ac0068e771d0a399c0db8467141e289c3d18841077206648d487f6802f0fdc5188001002e008c001802b227e279c1fa8cd710b619c45158e770059005e000800d0046335c2b383090056084c224800f0156400c1a9890f0006279c5188a2b1d0a321400b8a20805b000440f85370c4e18540798488805700044138449042600ac016803b000606dc0218a3113ce273c685847b25ce46dc3d1862f144900ee000802b001e02ec037402d8056003c03783f70002000c016802300fa00ec44987a119f6016201dc00107be12dc02c80ed01a2032c0988127196e08f2016cb5d004500ae0008023000628c4413913f165e0fd442d802b088211ec8db82a5187a1904043402ba2a2458a011c001104e007622b8003801e007401180030c1600ac016803b151209ac00c803d10b619c404d403b801e) (ReplayFast.packedGroup 6 0xc65e8841107e0e9c32080b503fa097400081c1229e198200ccea310f601b405a40178026000c016806900ce41740aa803f09c6458a00ac003000e3a8c43d816b093e19c4691885b19a231a2008c007141a25dc4e582fb13f9002600487e500261c740038071002a066c00b801b12f61b045188a27133227ec0da82c31fea28846e08a0f00223d5c00c883f1082192455f88bb11d2234c031844b08a22164018910680331eb400883db117625044698f6500c61c24815844f1f19005e0018009006a28c40128022802b001c00980090fca1c741098f610a7e09ac00a8a2713f6273c00c8053058637c436d8dc1102e0ba41758a0f1f2e01bc03b40158026003e7b0803a8013001c00980710fca1c740018e8b0012003c00a80731461003e2248021002d002600e8013000e1124001800f1b82008450786c1001628c44bd899900121e843328841107e042c3248a9100f10026026824d20360022009c027003e06c400980070056066c65e883f108233a4324864b13f628ac4bd8a27145226641e08ad718e231cc07e8abf1176429c27a8a9711a617dc0b28062805701040d84027800a007e22b8013000e007c1c08027014e28c4015897b144e28a44cc8a2108923bec01c812e8057001c1c08003070e25ec5188a2704a628a45108c1520020bec0b64027800607b40138033007a1daa013c02b000607b4003801f00260134267914d00b619c41fa885b139e26ac535898d148207940d3401f8026007c0138039107e210c13a89fb0786289c514802f146100e60288a30804f000c0f68039004e00f602b8e9c8073007c015ca310026009401e401f8006004c224800f0042007c751883f10861e8413a80cf002611240108007047605444bd8f49001628c45138a291332283c09b8e7d002202e47d84021800e0c3c015401f8006003c22480070c82008432286490c9625ec0058a31144e28a44cc889103be007c507402f9fea079a00fce4500f1004e009801d000a06c41098007000627ec4bd8a2b197a289c1298a29069e0c9461e8ab70c96210480283a7157e01bc0cb881b020a029c58389ce8027115c3f2801d0426001c4bd89fb1462289c0098a288037001c4bd802113f6289464b8a3080270d3c123400787ee028400380130a41001e00380a1144d001e0238007005e01644fd801b139e0cdc41f864b00920c9442083c1115a23ac45d8b0511e22afc5f5801f014e00e436080ab008a306c15e8c730ada165c1ff85eb08b205d409d86890b9d011642083c1066e230c40d8edf1d96355480c401b800e004c001804b146202840238049000e01643438a27008a006c006c00d133101160228b4500cd016600f8a20808f004c023805901420eb202cc04700721b04003804900b220fc420811f13f626642a283c11b110166024801f000e011c02c8a8903621eac3d489fb144228c44e784031f2a2d046508df115810166050800300d60234024804700721b0400389fb1332289c41f8841058615141824047802602842908049005e011c0508213007206c400f86c1000e27ec5108a271462273c00c8337107e290c42082c310b2328418286370a92235c02c8710808f0114001803900ce10bc218808d107e190404040458142011c02e802f003e00e436080070026000c03e804900fe012c41f80450c92192c4fd82bd065a28845148a27139e1fdc3e981030b2d012e219804a808f00bc10980a100c2011c0454061803e004c0038003011210cc1dd823280bb004c05081408093004c515402f8142021a00fc0a1003d00a67fa8074803f00e42fe8013000600bc00f804900ba28ac1aa802880bb00bc0098049000e28ac109871d003e00e42fe800313f6273c513833700f60d545184049803e00bc01c86c1000e004c0a0808700922a2441f89fb008a28ac513825314520af4639870b259e2b5c10f84f51d550126043801f005e084c023c83f008b004c0a080070c92192c4fd8a2b139e289c1298a29066e2adc8028ad7157e01bc1ff8a42803f00e4001801f00c2364c0aa85b916c900be0018039008a20fc0098039010606c400383350c56000c2fe864100921d6437786eb030615442bb805d005e00fc127839d233603d4023935c808b1e8485c80268073028400980fb0142021c41f81b11462011401c8a2125b2001c00c885a8073004c3208087000e06c40018045010a024442083a7016a00e412e905b039e466c1bd40918c82021c00180b5108209741d38001057e19841d14087802632f2022c0a1010a021c02280a70042004c00380030456311451888331086228c08640458142000c042806b000e01140438013045631145188999075a0234420883f1456288408f8a25000e19f45a389fb167e101c1e085b2811b1e84179406b886201aa043c01f000601846c9809702aa3df41fa84330bc22cb45184045810a007c001806700d241740ff8431007e1cdc26f8045081d0216050808b010a29e40098833010e0432045c1b10113028403f40878026000c1c38645092233a45c48157108619cc2db811111ca09d43118541115902160508007002608ac001843500ff004c22b407d802606c422b400d801a0a8a03dc00d03e101e6006827c800303240004063801a018a038c09d000101be006926880d7174c000406996260002033d13f0001019686e800080c3))) (q (ReplayFast.packedGroup 4 0x25ec5138a2b08ce21041e183c1069e0c943228abf12c2000c4cc8c73196615b43f1871f214d000e0038841078625ec1a781b1064a0f0445d88f1157e23dc5f583a71066000c109800b014e28841b28045139d002e00182130d3e2b7c5838fa3139e37bc461837e80130014000c0010012001c008800b1462289c0068a2a8023000400380130012004400a80170696007c41f8641000e01c40108003000e18e40b58d0f00aa3b5c298806507b9005e0018013197a210441f83a70c82006400b881f058a020200bc003015a023c00b81530f81006607a8aa122a634ba00bc003000e02b404782f30a6e15ec2c084010ac20e1200ac003000200240268ea310f61e8441f8641010228c411c80148023004c0018001000e002400c8011197a210441f83a70c8202d412e81c10f3e073c71886330a16054a008c003197a20fc32092470169000600e8007002600240008335002e006c65e805f002221047ab83c1005228c200dc0030026006c004800700e2000400e8335002e007c41f864101ea008633889fb146228844e786bd12f5007e0048cbc8037010c43e401783fe000c003802d00d2019c218905d007e3d8c852873723a6063c6c685791e82122409688328003005c003801d04d6084c00480130e3a00045188a27145601ec4e740018026) (q (ReplayFast.packedGroup 1 0x2001c0a1000a001c00e8003000214fc7b080531b82013a003c01d001e000e0508215000302841fb8009000e004c00081b110a61c740158cbd13f6) (ReplayFast.packedGroup 0 0x25107ee028400180370001000e05080030a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h106 h119 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u117 := (R (R (R Z4118 u42 42) u53 53) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2900,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z4094,Z935,Z935⟩,Z1540,Z2258⟩,⟨⟨Z487,Z3301,Z487,Z487⟩,(R u70 Z1097 70),Z1636,Z2390⟩,⟨⟨Z625,Z3521,Z625,Z625⟩,(R (R Z1295 u58 58) u154 154),Z1826,(R Z2511 u53 53)⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1425,(R u71 Z2002 71),Z2690⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),(R (R Z4113 u42 42) u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1563,Z2289⟩,⟨⟨(R Z521 u67 67),Z3319,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u71 Z1139 71),Z1696,Z2415⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1371 u89 89) u123 123),Z1852,Z2607⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),Z2042,Z2753⟩⟩,⟨⟨⟨Z368,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z368,Z368⟩,⟨Z999,Z4131,Z999,Z999⟩,Z1583,Z2329⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,(R Z1186 u8 8),Z1752,Z2435⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u6 Z1915 6),Z2651⟩,⟨⟨Z872,Z4059,Z872,Z872⟩,Z1496,(R Z2086 u42 42),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R (R Z3258 u119 119) u123 123) u125 125),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,Z2365⟩,⟨⟨Z586,Z3443,Z586,Z586⟩,(R u57 Z1223 57),Z1786,Z2474⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,Z1407,(R u70 Z1950 70),Z2667⟩,⟨⟨Z903,Z4076,Z903,Z903⟩,Z1519,(R (R Z2222 u105 105) u123 123),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2906 u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u67 67),Z4099,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1545,Z2268⟩,⟨⟨(R Z496 u3 3),Z3306,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u70 Z1103 70),Z1640,Z2395⟩,⟨⟨(R Z632 u69 69),Z3546,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1322,Z1832,Z2560⟩,⟨⟨(R Z786 u72 72),Z4029,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1430,Z2016,Z2694⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R Z2998 u106 106) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,(R (R Z4117 u42 42) u106 106),Z981,Z981⟩,Z1567,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z526 u67 67),Z3324,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u71 Z1150 71),(R (R Z1718 u2 2) u42 42),Z2420⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,Z1880,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,Z2049,Z2767⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u122 Z3196 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z4137,Z1004,Z1004⟩,Z1587,Z2337⟩,⟨⟨Z564,Z3386,Z564,Z564⟩,Z1193,Z1763,Z2450⟩,⟨⟨(R u7 Z704 7),Z3743,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u6 Z1923 6),Z2655⟩,⟨⟨Z880,Z4063,Z880,Z880⟩,Z1502,Z2185,Z2792⟩⟩,⟨⟨⟨Z453,(R (R Z3262 u119 119) u123 123),Z453,Z453⟩,⟨(R u6 Z1067 6),Z4156,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,(R Z2377 u106 106)⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,(R u57 Z1231 57),(R Z1796 u67 67),Z2480⟩,⟨⟨Z749,Z3854,Z749,Z749⟩,Z1411,(R u7 Z1965 7),Z2677⟩,⟨⟨Z911,Z4080,Z911,Z911⟩,Z1528,Z2230,Z2862⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2910 u119 119),Z161,Z161⟩,⟨(R Z950 u67 67),Z4103,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1550,(R Z2272 u106 106)⟩,⟨⟨Z504,Z3310,Z504,Z504⟩,(R u7 Z1116 7),(R u1 Z1653 1),Z2401⟩,⟨⟨(R u6 Z641 6),Z3582,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),Z1844,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z791 u72 72),Z4033,(R Z791 u72 72),(R Z791 u72 72)⟩,(R (R Z1451 u61 61) u157 157),Z2023,Z2699⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 Z3091 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,(R (R Z4122 u42 42) u106 106),Z986,Z986⟩,Z1572,Z2311⟩,⟨⟨Z538,Z3351,Z538,Z538⟩,Z1168,(R (R Z1741 u66 66) u106 106),Z2425⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1379,(R u117 Z1886 117),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z849,Z4050,Z849,Z849⟩,Z1486,(R Z2060 u72 72),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3208 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1034 117),Z4141,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1601,(R Z2351 u42 42)⟩,⟨⟨Z570,Z3413,Z570,Z570⟩,Z1200,Z1773,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),Z3754,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u70 Z1935 70),Z2659⟩,⟨⟨(R Z892 u66 66),Z4067,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1510,(R (R Z2194 u59 59) u171 171),Z2811⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3293,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u6 Z1074 6),Z4164,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1626,Z2382⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,Z1269,Z1803,Z2485⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1415,(R u7 Z1976 7),Z2681⟩,⟨⟨(R Z921 u3 3),Z4086,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1532,Z2240,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z2928 57),Z187,Z187⟩,⟨Z957,Z4109,Z957,Z957⟩,Z1558,Z2277⟩,⟨⟨Z512,Z3315,Z512,Z512⟩,(R u7 Z1126 7),(R u65 Z1673 65),Z2411⟩,⟨⟨(R u6 Z648 6),Z3599,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1348 u59 59) u155 155),Z1848,(R u122 Z2585 122)⟩,⟨⟨(R u1 Z802 1),(R (R Z4037 u42 42) u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1462,(R Z2034 u8 8),(R (R u117 (R Z2749 u113 113) 117) u119 119)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3103 u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4126,Z995,Z995⟩,Z1578,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1176,Z1746,Z2431⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,(R u117 Z1895 117),Z2647⟩,⟨⟨Z860,Z4054,Z860,Z860⟩,Z1491,(R u57 Z2078 57),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1041,Z4146,Z1041,Z1041⟩,(R (R Z1612 u64 64) u160 160),Z2357⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,(R Z1210 u72 72),Z1778,Z2469⟩,⟨⟨(R u71 Z727 71),Z3811,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,(R u70 Z1944 70),Z2663⟩,⟨⟨(R Z897 u66 66),Z4071,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1514,(R (R Z2217 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨Z478,Z3297,Z478,Z478⟩,(R u70 Z1089 70),Z1631,Z2386⟩,⟨⟨Z616,Z3501,Z616,Z616⟩,(R (R Z1291 u58 58) u154 154),(R Z1822 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z768,Z4020,Z768,Z768⟩,Z1420,(R u71 Z1991 71),Z2685⟩,⟨⟨Z928,Z4090,Z928,Z928⟩,Z1536,Z2254,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2902,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z4095,Z937,Z937⟩,Z1541,Z2259⟩,⟨⟨Z490,Z3303,Z490,Z490⟩,(R u70 Z1099 70),Z1637,Z2392⟩,⟨⟨(R Z627 u69 69),Z3522,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1312,Z1827,Z2541⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1426,(R Z2005 u119 119),Z2691⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,(R (R Z4114 u42 42) u106 106),Z978,Z978⟩,Z1564,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z522 u67 67),Z3320,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u71 Z1142 71),Z1699,Z2416⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z1875 u5 5) u53 53),Z2613⟩,⟨⟨(R Z814 u145 145),Z4042,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1479 u89 89) u125 125),Z2043,Z2764⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z4132,Z1001,Z1001⟩,Z1584,Z2331⟩,⟨⟨Z558,Z3382,Z558,Z558⟩,(R Z1187 u8 8),Z1754,Z2437⟩,⟨⟨(R u7 Z700 7),Z3694,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u6 Z1918 6),Z2652⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,Z1497,Z2170,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),(R (R (R Z3259 u119 119) u123 123) u125 125),(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,⟨Z1057,Z4152,Z1057,Z1057⟩,Z1618,Z2369⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,(R u57 Z1225 57),Z1789,Z2475⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1408,(R u70 Z1951 70),Z2674⟩,⟨⟨Z905,Z4077,Z905,Z905⟩,Z1520,Z2223,(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2907 u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z4100,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1546,Z2269⟩,⟨⟨(R Z500 u3 3),Z3307,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1105,(R u1 Z1644 1),Z2396⟩,⟨⟨Z633,Z3547,Z633,Z633⟩,Z1328,Z1833,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z787 u72 72),Z4030,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1431,Z2017,Z2695⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3052,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,(R (R Z4119 u42 42) u106 106),Z982,Z982⟩,Z1569,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z527,Z3325,Z527,Z527⟩,(R u71 Z1153 71),Z1720,Z2421⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,(R u117 Z1881 117),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4047,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1483,Z2051,Z2768⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3198,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4138,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1590,Z2339⟩,⟨⟨Z566,Z3388,Z566,Z566⟩,Z1194,(R Z1768 u3 3),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u6 Z1924 6),Z2656⟩,⟨⟨Z882,Z4064,Z882,Z882⟩,Z1505,Z2188,Z2793⟩⟩,⟨⟨⟨Z459,(R (R (R Z3263 u119 119) u123 123) u125 125),Z459,Z459⟩,⟨(R u6 Z1069 6),Z4157,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,(R Z2378 u106 106)⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1232 57),(R Z1798 u67 67),Z2482⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,Z1412,(R u7 Z1967 7),Z2678⟩,⟨⟨Z913,Z4082,Z913,Z913⟩,Z1529,Z2231,Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2911,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z951,Z4105,Z951,Z951⟩,Z1552,(R Z2273 u106 106)⟩,⟨⟨Z506,Z3311,Z506,Z506⟩,(R u7 Z1118 7),(R u1 Z1655 1),Z2404⟩,⟨⟨(R u6 Z642 6),Z3585,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u59 59) u155 155),Z1845,(R u122 Z2578 122)⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1453 u61 61) u157 157),Z2025,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 Z3092 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4123,Z990,Z990⟩,Z1573,Z2317⟩,⟨⟨(R Z550 u140 140),Z3352,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1170,(R (R Z1743 u66 66) u106 106),Z2427⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1380,Z1889,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z854,Z4051,Z854,Z854⟩,Z1487,(R Z2061 u72 72),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3211,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1035,Z4143,Z1035,Z1035⟩,(R (R Z1609 u64 64) u160 160),(R Z2352 u42 42)⟩,⟨⟨Z574,Z3415,Z574,Z574⟩,Z1202,Z1774,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1396,(R u70 Z1938 70),Z2660⟩,⟨⟨(R Z894 u66 66),Z4068,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1511,(R (R Z2195 u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3294,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1627,Z2383⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,Z1274,Z1806,Z2486⟩,⟨⟨(R Z760 u8 8),Z4017,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1417,(R u7 Z1977 7),Z2682⟩,⟨⟨(R Z924 u3 3),Z4087,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1533,Z2241,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u148 148),Z4110,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1560,Z2280⟩,⟨⟨Z513,Z3316,Z513,Z513⟩,(R u7 Z1127 7),(R u65 Z1679 65),Z2412⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1356,Z1849,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z804 1),Z4038,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R Z2035 u8 8),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4128,Z996,Z996⟩,Z1579,(R Z2326 u125 125)⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,Z1178,Z1748,Z2432⟩,⟨⟨(R u7 Z691 7),Z3663,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R Z1900 u69 69),Z2648⟩,⟨⟨Z863,Z4055,Z863,Z863⟩,Z1492,(R u57 Z2080 57),(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z421,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z421,Z421⟩,⟨(R u117 Z1043 117),Z4147,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R (R Z1613 u64 64) u160 160),Z2358⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,(R Z1212 u72 72),Z1780,Z2470⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1404,(R u70 Z1946 70),Z2664⟩,⟨⟨Z898,Z4073,Z898,Z898⟩,Z1516,(R (R Z2219 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨Z480,Z3298,Z480,Z480⟩,(R u70 Z1091 70),Z1633,Z2387⟩,⟨⟨Z618,Z3505,Z618,Z618⟩,(R (R Z1292 u58 58) u154 154),(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z771,(R (R Z4021 u42 42) u106 106),Z771,Z771⟩,Z1421,(R u71 Z1993 71),Z2686⟩,⟨⟨Z929,(R (R Z4091 u42 42) u106 106),Z929,Z929⟩,Z1537,Z2255,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2903,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z939,Z4096,Z939,Z939⟩,Z1543,Z2266⟩,⟨⟨Z493,Z3304,Z493,Z493⟩,(R u70 Z1100 70),Z1638,Z2393⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u122 Z1315 122),Z1830,Z2548⟩,⟨⟨Z781,Z4026,Z781,Z781⟩,Z1427,Z2011,Z2692⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,(R (R Z4115 u42 42) u106 106),Z979,Z979⟩,Z1565,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z524 u67 67),Z3321,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u71 Z1144 71),Z1705,Z2418⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1373 u123 123),(R (R Z1878 u5 5) u53 53),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z821 65),Z4044,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1480 u89 89) u125 125),Z2045,Z2765⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z4133,Z1002,Z1002⟩,Z1585,Z2332⟩,⟨⟨Z560,Z3384,Z560,Z560⟩,(R Z1189 u8 8),Z1758,Z2439⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u6 Z1920 6),Z2653⟩,⟨⟨Z875,Z4061,Z875,Z875⟩,Z1499,Z2181,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z448,(R (R Z3260 u123 123) u125 125),Z448,Z448⟩,⟨(R u6 Z1063 6),Z4154,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2371⟩,⟨⟨Z593,Z3446,Z593,Z593⟩,(R u57 Z1226 57),(R Z1794 u67 67),Z2476⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1409,Z1952,Z2675⟩,⟨⟨Z907,Z4078,Z907,Z907⟩,Z1522,Z2228,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2908 u119 119),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z948 u67 67),Z4101,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1547,(R Z2270 u106 106)⟩,⟨⟨Z501,Z3308,Z501,Z501⟩,Z1110,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,Z1835,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z4031,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1434,Z2019,Z2697⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3089 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,(R (R Z4120 u42 42) u106 106),Z983,Z983⟩,Z1570,Z2304⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,(R Z1158 u119 119),Z1722,Z2422⟩,⟨⟨(R u70 Z674 70),Z3639,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,Z1883,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z845,Z4048,Z845,Z845⟩,Z1484,Z2054,Z2770⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u122 Z3201 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4139,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1593,Z2343⟩,⟨⟨Z567,Z3390,Z567,Z567⟩,Z1196,(R Z1769 u3 3),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u6 Z1925 6),Z2657⟩,⟨⟨Z884,Z4065,Z884,Z884⟩,Z1508,(R (R Z2191 u59 59) u171 171),Z2794⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3291,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨(R Z602 u5 5),Z3473,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1234 57),Z1799,Z2483⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1413,(R u7 Z1968 7),Z2679⟩,⟨⟨Z916,Z4083,Z916,Z916⟩,Z1530,Z2232,Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2926 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z952,Z4106,Z952,Z952⟩,Z1553,(R Z2275 u106 106)⟩,⟨⟨Z507,Z3312,Z507,Z507⟩,(R u7 Z1120 7),(R u1 Z1656 1),Z2409⟩,⟨⟨(R u6 Z644 6),Z3586,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u59 59) u155 155),Z1846,(R u122 Z2581 122)⟩,⟨⟨(R u1 Z798 1),Z4035,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1454 u61 61) u157 157),Z2028,(R (R (R u117 (R Z2747 u113 113) 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u122 Z3093 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4124,Z992,Z992⟩,Z1575,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z551 u140 140),Z3353,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1172,(R (R Z1744 u66 66) u106 106),Z2429⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,Z1381,(R u117 Z1890 117),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z856,(R (R Z4052 u42 42) u106 106),Z856,Z856⟩,Z1488,(R Z2062 u72 72),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1037 117),Z4144,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1610 u64 64) u160 160),(R Z2354 u42 42)⟩,⟨⟨Z575,Z3417,Z575,Z575⟩,Z1204,Z1775,Z2463⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1400,(R u70 Z1940 70),Z2661⟩,⟨⟨(R Z895 u66 66),Z4069,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1512,Z2205,Z2813⟩⟩,⟨⟨⟨Z474,Z3295,Z474,Z474⟩,⟨(R u6 Z1077 6),Z4166,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1628,Z2384⟩,⟨⟨Z612,Z3498,Z612,Z612⟩,Z1277,Z1812,Z2487⟩,⟨⟨(R Z761 u8 8),Z4018,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1418,(R u7 Z1978 7),Z2683⟩,⟨⟨Z925,Z4088,Z925,Z925⟩,Z1534,Z2242,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u122 (R u121 Z2973 121) 122),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u148 148),Z4111,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1561,Z2281⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,(R u7 Z1129 7),(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨(R u6 Z651 6),Z3608,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,Z1850,Z2594⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1476 u89 89) u125 125),Z2038,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z997,Z4129,Z997,Z997⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z555,Z3376,Z555,Z555⟩,Z1181,Z1749,Z2433⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,Z1905,Z2649⟩,⟨⟨(R Z866 u2 2),Z4056,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1493,(R u57 Z2081 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z424,(R (R (R Z3236 u59 59) u64 64) u191 191),Z424,Z424⟩,⟨(R u117 Z1045 117),Z4149,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1615,Z2359⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,(R Z1213 u72 72),Z1783,Z2471⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1405,(R u70 Z1947 70),Z2665⟩,⟨⟨Z900,Z4074,Z900,Z900⟩,Z1517,(R (R Z2220 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨Z481,Z3299,Z481,Z481⟩,(R u70 Z1093 70),Z1634,Z2388⟩,⟨⟨Z619,Z3517,Z619,Z619⟩,(R (R Z1293 u58 58) u154 154),(R Z1824 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,Z1423,(R u71 Z1997 71),Z2688⟩,⟨⟨Z931,Z4092,Z931,Z931⟩,Z1538,Z2256,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4098,Z942,Z942⟩,Z1544,Z2267⟩,⟨⟨(R Z495 u3 3),Z3305,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u70 Z1102 70),Z1639,Z2394⟩,⟨⟨(R Z630 u69 69),Z3545,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1316 u89 89),Z1831,Z2551⟩,⟨⟨Z784,Z4028,Z784,Z784⟩,Z1428,Z2013,Z2693⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u122 (R u121 Z2981 121) 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,(R (R Z4116 u42 42) u106 106),Z980,Z980⟩,Z1566,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z525 u67 67),Z3323,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u71 Z1148 71),(R (R Z1715 u2 2) u42 42),Z2419⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1374 u89 89) u123 123),Z1879,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,Z2048,Z2766⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u122 Z3195 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z4136,Z1003,Z1003⟩,Z1586,Z2333⟩,⟨⟨Z561,Z3385,Z561,Z561⟩,Z1191,Z1760,Z2440⟩,⟨⟨(R u7 Z703 7),Z3703,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u6 Z1921 6),Z2654⟩,⟨⟨Z876,Z4062,Z876,Z876⟩,Z1500,Z2183,Z2791⟩⟩,⟨⟨⟨Z450,(R (R Z3261 u119 119) u125 125),Z450,Z450⟩,⟨(R u6 Z1065 6),Z4155,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,(R Z2376 u106 106)⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,(R u57 Z1229 57),(R Z1795 u67 67),Z2479⟩,⟨⟨Z746,Z3825,Z746,Z746⟩,Z1410,Z1958,Z2676⟩,⟨⟨Z909,(R (R Z4079 u42 42) u106 106),Z909,Z909⟩,Z1523,Z2229,Z2860⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2909 u119 119),Z141,Z141⟩,⟨(R Z949 u67 67),(R (R Z4102 u42 42) u106 106),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1549,(R Z2271 u106 106)⟩,⟨⟨Z503,Z3309,Z503,Z503⟩,(R u7 Z1113 7),(R u1 Z1649 1),Z2399⟩,⟨⟨(R u6 Z638 6),Z3581,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,Z1842,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z790 u72 72),Z4032,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1450 u61 61) u157 157),Z2022,Z2698⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u122 Z3090 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z984,(R (R Z4121 u42 42) u106 106),Z984,Z984⟩,Z1571,Z2306⟩,⟨⟨Z532,Z3328,Z532,Z532⟩,Z1163,Z1731,Z2424⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R u117 Z1884 117),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,Z1485,(R Z2059 u72 72),Z2771⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u122 Z3202 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z4140,Z1032,Z1032⟩,Z1595,Z2345⟩,⟨⟨Z569,Z3412,Z569,Z569⟩,Z1198,(R Z1772 u3 3),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R Z1926 u166 166),Z2658⟩,⟨⟨Z886,(R (R Z4066 u42 42) u106 106),Z886,Z886⟩,Z1509,(R (R Z2193 u59 59) u171 171),Z2805⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3292,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨(R u6 Z1073 6),Z4163,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨Z607,Z3489,Z607,Z607⟩,(R u57 Z1235 57),Z1800,Z2484⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1414,(R u7 Z1974 7),Z2680⟩,⟨⟨(R Z919 u3 3),Z4084,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1531,Z2233,Z2875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z953,Z4107,Z953,Z953⟩,Z1555,Z2276⟩,⟨⟨Z510,Z3313,Z510,Z510⟩,(R u7 Z1124 7),(R u65 Z1670 65),Z2410⟩,⟨⟨(R u6 Z647 6),Z3598,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u59 59) u155 155),Z1847,(R u122 Z2584 122)⟩,⟨⟨(R u1 Z800 1),Z4036,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,(R Z2033 u8 8),(R (R (R u117 (R Z2748 u113 113) 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3095,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z993,Z4125,Z993,Z993⟩,Z1576,(R Z2324 u105 105)⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1174,(R (R Z1745 u66 66) u106 106),Z2430⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,Z1382,(R u117 Z1892 117),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z858,Z4053,Z858,Z858⟩,Z1490,(R u57 Z2076 57),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u117 Z1039 117),Z4145,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R (R Z1611 u64 64) u160 160),(R Z2355 u42 42)⟩,⟨⟨Z576,Z3422,Z576,Z576⟩,Z1207,Z1777,Z2468⟩,⟨⟨(R u71 Z726 71),Z3767,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1402,(R u70 Z1941 70),Z2662⟩,⟨⟨(R Z896 u66 66),Z4070,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1513,Z2214,Z2814⟩⟩,⟨⟨⟨Z477,Z3296,Z477,Z477⟩,⟨(R u70 Z1086 70),Z4167,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2385⟩,⟨⟨Z613,Z3500,Z613,Z613⟩,Z1286,(R Z1820 u164 164),(R u57 Z2490 57)⟩,⟨⟨(R Z763 u8 8),Z4019,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1419,(R u71 Z1988 71),Z2684⟩,⟨⟨Z926,Z4089,Z926,Z926⟩,Z1535,Z2243,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u122 (R u121 Z2974 121) 122),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u148 148),Z4112,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1562,Z2283⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,(R u7 Z1130 7),Z1693,Z2414⟩,⟨⟨(R u6 Z653 6),Z3609,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1370 u89 89) u123 123),Z1851,Z2601⟩,⟨⟨(R u1 Z808 1),Z4040,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1477 u89 89) u125 125),Z2039,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z4130,Z998,Z998⟩,Z1582,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,(R Z1184 u8 8),Z1751,Z2434⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R u6 Z1912 6),Z2650⟩,⟨⟨(R Z868 u2 2),Z4057,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1494,(R u57 Z2083 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z433,Z3247,Z433,Z433⟩,⟨(R u117 Z1048 117),Z4150,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1616,Z2363⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,(R u57 Z1220 57),Z1784,Z2472⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1406,(R u70 Z1949 70),Z2666⟩,⟨⟨Z902,Z4075,Z902,Z902⟩,Z1518,(R Z2221 u123 123),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z484,Z3300,Z484,Z484⟩,(R u70 Z1095 70),Z1635,Z2389⟩,⟨⟨Z622,Z3519,Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),(R Z1825 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z775,Z4023,Z775,Z775⟩,Z1424,(R u71 Z1999 71),Z2689⟩,⟨⟨Z933,Z4093,Z933,Z933⟩,Z1539,Z2257,Z2899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
