import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2268670 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 572024230268092478) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 15435874376) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548590) (lf 6913024035)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (lf 7449600047) (lf 44535120453701) (lf 66527500738633)) (node (node (lf 119309428007061) (lf 14362402902) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 87045020344130017658339344) (lf 11274715176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 122060556427466) (lf 8121131109))) (node (node (node (lf 565253) (lf 141304358969537) (lf 565253) (lf 565253)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 4280131071041755430980)) (node (node (lf 12013707411) (lf 10201636888) (lf 12013707411) (lf 12013707411)) (lf 11215908654132681342992) (lf 129206509478091) (lf 61030211084363)) (node (node (lf 120409073885339) (lf 17046757502) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 14765719700) (lf 140203773485263)) (node (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 14832853149) (lf 66527500640313))) (node (node (node (lf 684626317392527492) (lf 3260685) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167038635) (lf 136354877866086) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 1062977070778040484)) (node (node (lf 30238650343447) (lf 786437) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 3984911095072614334532) (lf 1062978719843958954)) (node (node (lf 14832345243) (lf 14362484822) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 119311441649815) (lf 15906709681)) (node (node (lf 125905424130211) (lf 12214599734) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 52232909938767) (lf 8523849851))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (lf 12684992683) (lf 1630279) (lf 131407143526599)) (node (node (lf 118209782210711) (lf 1187975) (lf 118209782210711) (lf 118209782210711)) (lf 4279914870218672078868) (lf 6375989319) (lf 130307900350669)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 4501284810151336230954) (lf 66526963769369) (lf 958547)) (node (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1144036915261587614) (lf 563017030879117372)))) (node (node (node (node (lf 1597573) (lf 141304358887615) (lf 1597573) (lf 1597573)) (node (lf 3837174995301750325284) (lf 17046683720) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371806279240076607646) (lf 15772459235)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 57729796874311) (lf 15638257893)) (node (node (lf 7969822190145161576596) (lf 1106016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 114912791199888) (lf 16040943847)) (node (node (lf 725166411895472272) (lf 11274879016) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026805) (lf 120960977551514) (lf 7852564533))) (node (node (node (lf 1613957) (lf 17249050817) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 15301640288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 4280131069392286416932)) (node (node (lf 801725406134829203) (lf 1089588) (lf 801725406134829203) (lf 801725406134829203)) (lf 106114751783081) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 120409073868947) (lf 11275477032) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 786484) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 16980353181) (lf 4464643554372395663416))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 138554169589866) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 1892455)) (node (node (lf 47832447049751) (lf 15435874309) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 15906480331) (lf 59930565189709)) (node (node (lf 12684861589) (lf 1187936) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 118761685827734) (lf 17248886993)) (node (node (lf 1026913085091496068) (lf 136351656640566) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 35738356211759) (lf 69825364418591) (lf 8523833451))) (node (node (node (lf 9961593105864873607174) (lf 3309863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 47834058006599) (lf 1071984270166999238)) (node (node (lf 7896026205551489900678) (lf 11275395112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638441930775) (lf 14027448519) (lf 16980484325)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 136903762043033) (lf 974931)) (node (node (lf 127005338443943) (lf 119859653066816) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 53332555735073) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 140754603065534) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750308872) (lf 126458199326806) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064398032928) (lf 15504007363)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 3246987285079943315464) (lf 15638257833)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 6107586627) (lf 17114718439)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 68725987057755) (lf 8121147447))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 16912449632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 128108474425509)) (node (node (lf 10182728842672787832836) (lf 12483338298) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879686313) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 1286173) (lf 12215001142) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 4353854988144777773126) (lf 17248936169)) (node (node (lf 55528088969251) (lf 16643981364) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 53332690034767) (lf 141303956185273))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 1053944579064422562) (lf 139654889193596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 4353900032388126785574)) (node (node (lf 100615582834835) (lf 16643981317) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 14832738501) (lf 68726792429645)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 53332287348809) (lf 1153052362330144944)) (node (node (lf 30239321546787) (lf 12482838586) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956063) (lf 140202699612367) (lf 8255266875))) (node (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 118211393151171) (lf 1071983720075411622)) (node (node (lf 3246879172297385738248) (lf 12214919222) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353683833214512447510) (lf 14966972619) (lf 16980484269)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 4501428942933745877066) (lf 1007667)) (node (node (lf 127005875298467) (lf 128655746220096) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 436900846807679008) (lf 140754468831420)))) (node (node (node (node (lf 1089541) (lf 141304359002361) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 139652339056726) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 8634112179769926238370)) (node (node (lf 5570207763) (lf 1187845) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 1663051) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 16644104312) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 14564237461) (lf 17114718383)) (node (node (lf 11208532131) (lf 138549740404776) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 68725987057693) (lf 7986798679))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 130307766132901)) (node (node (lf 10537345173) (lf 14362001413) (lf 10537345173) (lf 10537345173)) (lf 1466419) (lf 5436448837) (lf 129207851638955)) (node (node (lf 6241361941) (lf 12886089792) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 4353854988144777674774) (lf 17248936113)) (node (node (lf 55528894308389) (lf 105565330604086) (lf 55528894308389) (lf 55528894308389)) (lf 1135012671898730652) (lf 69825498701911) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3211543) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 125907840311491) (lf 128108608643271)) (node (node (lf 118209782161559) (lf 17046683653) (lf 118209782161559) (lf 118209782161559)) (lf 2213861519564692815892) (lf 1695823) (lf 16980484331)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 1116998273120780440) (lf 48934106505241) (lf 1153051262549885104)) (node (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672815) (lf 1144036915530088654) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 963883583311200390) (lf 57731273498665)) (node (node (lf 101715094462613) (lf 12886007872) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 16040845519) (lf 1957999)) (node (node (lf 53328528793625) (lf 128653061865496) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 122610379350219) (lf 4501537042519412064306)) (node (node (lf 8486322021408760414342) (lf 14362001480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866527) (lf 7181475939) (lf 2089087))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 572022031244836926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727649128485) (lf 15704342600) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751548574) (lf 7181459523)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (lf 11879702699) (lf 48933166964805) (lf 66527500738601)) (node (node (lf 119307817394313) (lf 14630469639) (lf 119307817394313) (lf 119307817394313)) (lf 105015642841255) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 106113677910173) (lf 100066832859176) (lf 106113677910173) (lf 106113677910173)) (lf 846779546229620890) (lf 999920078253801626) (lf 8121131061))) (node (node (node (lf 1122437) (lf 17249067201) (lf 1122437) (lf 1122437)) (node (lf 128104447385737) (lf 136354072559706) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 4280131071041755430948)) (node (node (lf 10403111059) (lf 11274616837) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 10200743953) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 14497120404) (lf 140203773485231)) (node (node (lf 12013854883) (lf 589876) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 139103053766861) (lf 545000433883349080))) (node (node (node (lf 756683911430455428) (lf 3293453) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649251) (lf 138553901154406) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 1044961022799544484)) (node (node (lf 47830836387863) (lf 1089632) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 14630469649) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 122609976533143) (lf 17248919761)) (node (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 69825364451415) (lf 8389615723))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (lf 15906218155) (lf 43435608825923) (lf 131407143526567)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4279914871868140847124) (lf 7449731143) (lf 130307900350637)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230938) (lf 66526426767385) (lf 958515)) (node (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 53332690051161) (lf 4612235521360850026556)))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 1204359) (lf 1204359)) (node (lf 3837138962656239321096) (lf 119861129461846) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1581121) (lf 15369789635)) (node (node (lf 1319057) (lf 3309935) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 57729796874309) (lf 136904835916005)) (node (node (lf 7969822186296669536392) (lf 15301640199) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530086) (lf 6107619411) (lf 17114718443)) (node (node (lf 864779649745649808) (lf 117659019165736) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 122060489179290) (lf 8523817079))) (node (node (node (lf 1105927) (lf 17249018049) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 15435874400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 4280131071041755185188)) (node (node (lf 1220629) (lf 12214255621) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 426001) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 52232641470535) (lf 16040960233)) (node (node (lf 8338730055520019054755) (lf 15301640244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 1135028616763637916) (lf 545000433077911608))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 139653681234026) (lf 837765199746654370) (lf 837765199746654370)) (lf 1017924579749298371) (lf 61029942616103)) (node (node (lf 84022336846697872777953286) (lf 15436128358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 14027432133) (lf 59930565189677)) (node (node (lf 14832345237) (lf 15301640209) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 999917878962077846) (lf 17248886961)) (node (node (lf 1026915284114751620) (lf 138550679928886) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 35738356211743) (lf 122610245099727) (lf 8523833435))) (node (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 56630151028807) (lf 1071984270166999206)) (node (node (lf 7896026205551422750854) (lf 425991) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772698647) (lf 14966989007) (lf 15906676941)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 16711884953) (lf 974899)) (node (node (lf 127005875314855) (lf 12885688384) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117047) (lf 436900847076180048) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 140754602934462) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 128657222615126) (lf 97318121824421) (lf 97318121824421)) (lf 292766964886405152) (lf 15504007331)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 3837319124235667931144) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 15704342535) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 6107586579) (lf 16040911055)) (node (node (lf 6644080675) (lf 126455112319016) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 53332555816989) (lf 8523800679))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 17046683744) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 12885426181) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 1053955576194228418) (lf 131407411962059)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 3468384250458863616022) (lf 16040927441)) (node (node (lf 55528894275619) (lf 16912449588) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 69825498701915) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 55530505183301) (lf 4353927054535982366758)) (node (node (lf 118207768879251) (lf 16644087928) (lf 118207768879251) (lf 118207768879251)) (lf 837769598262853778) (lf 15906480325) (lf 68726792429613)) (node (node (lf 4228128799) (lf 15704342545) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 66526963769431) (lf 1071986469257216176)) (node (node (lf 56627600613411) (lf 117660227125306) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 140202699612319) (lf 8255135803))) (node (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 127007486173379) (lf 1908841)) (node (node (lf 3246879176145877778440) (lf 12482723847) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4353710855362368028694) (lf 16040714443) (lf 139104127590605)) (node (node (lf 14966841503) (lf 10201333784) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 4501428942933745877018) (lf 811091)) (node (node (lf 127005875364007) (lf 136352327729216) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 436899747296051232) (lf 140754468700348)))) (node (node (node (node (lf 73733) (lf 17249067261) (lf 73733) (lf 73733)) (node (lf 101716705222823) (lf 14630518874) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1876069)) (node (node (lf 5570224147) (lf 1089553) (lf 5570224147) (lf 5570224147)) (lf 35737416622121) (lf 58829979623499) (lf 16712016041)) (node (node (lf 120407194837147) (lf 16912449543) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 14832672917) (lf 140203773485287)) (node (node (lf 11476967587) (lf 139649252048936) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 12839366271999406604316) (lf 7986798647))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 138553766936676) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 128108474179749)) (node (node (lf 702645114753925252) (lf 14362386518) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691421747) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 589841) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 4353854987594686316566) (lf 16040730801)) (node (node (lf 55528894341157) (lf 12214403126) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429847708) (lf 53332690001951) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 15369543875) (lf 128108608643239)) (node (node (lf 100615985488019) (lf 17046741118) (lf 100615985488019) (lf 100615985488019)) (lf 4279914871868140961828) (lf 5436465223) (lf 15906726093)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 66526426882073) (lf 974965)) (node (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 1004422578034032798) (lf 563017031416119388))) (node (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 1035941177349128326) (lf 66527500755017)) (node (node (lf 119307280507029) (lf 589831) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957911) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 53330676293663) (lf 136349643374616) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 122610379350171) (lf 1859763)) (node (node (lf 8486322024707362447494) (lf 14630469704) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833775) (lf 6778806339) (lf 572024230805094494))))) (node (node (node (node (node (lf 1204357) (lf 4686022498755334094910) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 16643981384) (lf 31338833158153) (lf 31338833158153)) (lf 9371810785588751483038) (lf 7181459491)) (node (node (lf 401425) (lf 3195245) (lf 401425) (lf 401425)) (lf 11879702695) (lf 57729259987013) (lf 57731139051561)) (node (node (lf 6789122479188201341064) (lf 14630838362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841239) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 122060556427418) (lf 8389566565))) (node (node (node (lf 1220741) (lf 17249050873) (lf 1220741) (lf 1220741)) (node (lf 128105521160329) (lf 138553095848026) (lf 128105521160329) (lf 128105521160329)) (lf 106115557171377) (lf 3984965149814424109092)) (node (node (lf 12013723795) (lf 11275378728) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 10201735192) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 14765555860) (lf 140203773452495)) (node (node (lf 15235080355) (lf 14362001460) (lf 15235080355) (lf 15235080355)) (lf 68723570810909) (lf 139103053766813) (lf 545000433883349048))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 139653412798566) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 1062975421309026468)) (node (node (lf 47832447000599) (lf 15301640197) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 13758980293) (lf 1941613)) (node (node (lf 12684894365) (lf 14630920282) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 122060287959238) (lf 17248919729)) (node (node (lf 125905692598437) (lf 126456051843126) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 69825364451407) (lf 8389615707))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (lf 11879686309) (lf 47833655337027) (lf 127008828350631)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 7449862223) (lf 139104127639757)) (node (node (lf 12819112095) (lf 10200973336) (lf 12819112095) (lf 12819112095)) (lf 4501275802401721630746) (lf 16711885015) (lf 1007735)) (node (node (lf 127004935774371) (lf 12885491776) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 53332690051105) (lf 563013732344234044)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (node (lf 3837174991453258285064) (lf 14362083414) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666533936) (lf 15369789603)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 57730333745221) (lf 128108608659625)) (node (node (lf 7969822190145161576584) (lf 15301927012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 5839151171) (lf 16040943823)) (node (node (lf 864779649611399312) (lf 119858042454056) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738222026781) (lf 1810525) (lf 8121147495))) (node (node (node (lf 73735) (lf 1157564759124410560) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 15704342624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695649) (lf 130307766132963)) (node (node (lf 29138736029715) (lf 12214902838) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 981871590655615122) (lf 1187892) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 52232641470487) (lf 17248936173)) (node (node (lf 1351717) (lf 15435874356) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 1826911) (lf 544999333566283832))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 138555109113976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 4353927054535982596166)) (node (node (lf 84023517438318590189256710) (lf 15704342533) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 14832771277) (lf 68726792478797)) (node (node (lf 14832607389) (lf 15302008932) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 122060220711062) (lf 15638077617)) (node (node (lf 1026915284316102788) (lf 139650191573046) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823350956087) (lf 140202699612375) (lf 8523833403))) (node (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 56630687899719) (lf 1044962122311188646)) (node (node (lf 1253401) (lf 1105972) (lf 1253401) (lf 1253401)) (lf 4353710855362368127014) (lf 16040730831) (lf 15906676909)) (node (node (lf 14966579355) (lf 10201137176) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 136354006220952) (lf 1007715)) (node (node (lf 100617059360931) (lf 125357211287616) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117039) (lf 436900847076180000) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 1153061708313116862) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 136353804124246) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 15772442819)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 3837319128084159971336) (lf 16712016101)) (node (node (lf 10404368998033204142098) (lf 15704580202) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 14832836805) (lf 16040911023)) (node (node (lf 3422871587) (lf 128654135607336) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 68725718605853) (lf 8523800663))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 125909316706469)) (node (node (lf 10268876947) (lf 12885991488) (lf 10268876947) (lf 10268876947)) (lf 12953460905) (lf 1053962173398221003) (lf 131407411962027)) (node (node (lf 4093911069) (lf 12483436602) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 4353854988144777773078) (lf 16040927409)) (node (node (lf 29140078370853) (lf 17046683700) (lf 29140078370853) (lf 29140078370853)) (lf 864795044787617948) (lf 53332690034719) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (lf 3288703013) (lf 11953940561512599404548) (lf 4353927053985891008550)) (node (node (lf 100615985504407) (lf 16912449541) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286643) (lf 15906611405) (lf 13429788191944442740780)) (node (node (lf 6375612447) (lf 15704662122) (lf 6375612447) (lf 6375612447)) (lf 864792845495894168) (lf 53332287348761) (lf 1153052362329948336)) (node (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 140202699579599) (lf 2072701))) (node (node (node (lf 1695879) (lf 3211577) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 127008023044291) (lf 66527500755045)) (node (node (lf 3246879176145877762056) (lf 12483354682) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710854812276670486) (lf 14966972615) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 4501428942933745811482) (lf 811059)) (node (node (lf 6715398561535624495238) (lf 138551351017536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 1859683) (lf 139104060407996)))) (node (node (node (node (lf 172037) (lf 141304359002305) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 125358956118106) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 59930430971973)) (node (node (lf 10134659219) (lf 1187973) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 58829979607107) (lf 1117020816129425576)) (node (node (lf 102814874558611) (lf 16912539772) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 14765719748) (lf 131407411994831)) (node (node (lf 12013838499) (lf 12214255668) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 14832853197) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 139653278580836) (lf 102815948431523) (lf 102815948431523)) (lf 3615931174303144902723) (lf 130307497435301)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 1187912) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 122610110881991) (lf 17248919785)) (node (node (lf 88255274378863047984037892) (lf 117659958689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135012671898615964) (lf 69825498701903) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 15369609413) (lf 131407277777095)) (node (node (lf 118208171532435) (lf 1187847) (lf 118208171532435) (lf 118208171532435)) (lf 4279914871868140961812) (lf 6376005711) (lf 15906726061)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 1116998273120665752) (lf 66526963769417) (lf 1007733)) (node (node (lf 88858040197222780681601030) (lf 128655343566906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251522628260181950494) (lf 1144036915530088606) (lf 563017031416119356))) (node (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1035945575395639430) (lf 66527500754985)) (node (node (lf 119309428007063) (lf 1105992) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 1712209) (lf 61030076833839)) (node (node (lf 53330676293661) (lf 138548666662936) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 121510733373595) (lf 1851570)) (node (node (lf 8486322024707295297670) (lf 786504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833759) (lf 7181492323) (lf 572024230805094462))))) (node (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 16912449608) (lf 57728185999397) (lf 57728185999397)) (lf 9371810785588483047582) (lf 15504023779)) (node (node (lf 663569) (lf 3342701) (lf 663569) (lf 663569)) (lf 12819243183) (lf 40136939708425) (lf 66527500509225)) (node (node (lf 7969714099905612644488) (lf 786439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 14027448525) (lf 13503516619794991923246)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 999920078253801626) (lf 8389566517))) (node (node (node (lf 1351813) (lf 141304224751809) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 4280113054993776934948)) (node (node (lf 12013756563) (lf 425989) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 120409073901723) (lf 11274616849) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 120960776175764) (lf 140203773452463)) (node (node (lf 12013887651) (lf 14630469684) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 16980353229) (lf 545000433883217976))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 136355146301546) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 15301910628) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 14832738507) (lf 68726792478821)) (node (node (lf 14832378013) (lf 786449) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 122060287959190) (lf 15906513073)) (node (node (lf 774711505958748292) (lf 128655075131446) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956091) (lf 69825364418639) (lf 8389615675))) (node (node (node (lf 385055) (lf 3162407) (lf 385055) (lf 385055)) (lf 12685025453) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 7896026202252887867526) (lf 11274616839) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638441930791) (lf 14027448523) (lf 139104127639725)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 4501284809600976371738) (lf 14564384921) (lf 974947)) (node (node (lf 100617059377319) (lf 117660629778496) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 53332689952801) (lf 141304224653533)))) (node (node (node (node (lf 1597575) (lf 140754603065566) (lf 1597575) (lf 1597575)) (node (lf 3837174995301750325256) (lf 125358687682646) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533920) (lf 15772475619)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 3837319128084159971396) (lf 16712016103)) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 5839151123) (lf 16040943791)) (node (node (lf 1335331) (lf 11275075624) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 53332555817037) (lf 8121147479))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 16643981408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 128108474425541)) (node (node (lf 29139004497941) (lf 12482723845) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 129207314768067) (lf 130307900334251)) (node (node (lf 981886983818403986) (lf 12214255633) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 52232641372183) (lf 16040960177)) (node (node (lf 29139809902627) (lf 15704342580) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 53332690034775) (lf 141303956185305))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 139654620758136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 4353927054535982596134)) (node (node (lf 84023517546408279781031942) (lf 15704563818) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 15906513101) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 1777753) (lf 1153052362330144976)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 122610245099679) (lf 8255266907))) (node (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 3246879176145877778452) (lf 12214255623) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353710855362368126998) (lf 13893198023) (lf 16980484301)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 1794139) (lf 1007699)) (node (node (lf 127005338427555) (lf 126456722931776) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 436900847076114464) (lf 140754468831452)))) (node (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 15772442787)) (node (node (lf 3422724115) (lf 1106053) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 3837319128084159954952) (lf 15638241449)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 14832836757) (lf 17114718415)) (node (node (lf 3615787041520735256611) (lf 136350717116456) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 68725987057741) (lf 8523800631))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318609451) (lf 128658162139236) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 130307766132933)) (node (node (lf 10537312403) (lf 1089608) (lf 10537312403) (lf 10537312403)) (lf 7084346957107568115856) (lf 1679437) (lf 131407411765419)) (node (node (lf 6241394717) (lf 12885426193) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 4353827965996922093590) (lf 17248936145)) (node (node (lf 55528357437477) (lf 102266795671606) (lf 55528357437477) (lf 55528357437477)) (lf 1135012671898730668) (lf 53332690001999) (lf 140754200363224))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (lf 7315267629) (lf 13758931139) (lf 131407277777123)) (node (node (lf 118208171548823) (lf 16912523388) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 8707854109071898132676) (lf 15906726117)) (node (node (lf 2080595991) (lf 16643981329) (lf 2080595991) (lf 2080595991)) (lf 1116998273120780456) (lf 66526426882121) (lf 1153052362061512880)) (node (node (lf 56628540153895) (lf 12483035194) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 140202699579551) (lf 68727329366109))) (node (node (node (lf 1433759) (lf 3277119) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 84122774184073) (lf 12885426183) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091763) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 126454038577176) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 4501428942383386017818) (lf 679987)) (node (node (lf 8486285992611741450374) (lf 139650862661696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 6913040483) (lf 1153060608667254972)))) (node (node (node (node (lf 303109) (lf 17249067257) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 126458467762266) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 59930430971941)) (node (node (lf 10403094675) (lf 10200743941) (lf 10403094675) (lf 10403094675)) (lf 11215841098488869093392) (lf 120410416455883) (lf 1925227)) (node (node (lf 120407060603027) (lf 17046683655) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 120960776175764) (lf 131407411994799)) (node (node (lf 15235063971) (lf 12482723892) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 16980353243) (lf 2039929))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 128658296356966) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 1062977070778040516)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 14362001425) (lf 12684861595) (lf 12684861595)) (lf 94300641436780481776779288) (lf 122610110881943) (lf 15906709713)) (node (node (lf 95119098552483) (lf 119858981978166) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 69825498701855) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 118209782145171) (lf 1105937) (lf 118209782145171) (lf 118209782145171)) (lf 4279896855820162596884) (lf 7449747535) (lf 139104127639781)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 53332287234073) (lf 958563)) (node (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 1144036915530023070) (lf 563017031415988284))) (node (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 1035945575865442438) (lf 57731273269289)) (node (node (lf 101715631349909) (lf 14362001415) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091735) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 53330676293657) (lf 139648178307096) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 122610245001371) (lf 8389599349)) (node (node (lf 1384489) (lf 15301640264) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 6913024067) (lf 572024230804963390))))))
set_option maxRecDepth 524288 in
private def p2268670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8e1a287b885b30b643b182e2960b20743f74b03868a1eea580c68b0f6d2bfe36f87f08b8320ac3dc446f8f32142c2e0846f0a612bf6388875695f71e0c3d44af9857a0e5416d4af785760c6416f4af58bee188a571c4c715c52bce2b2854695e3190c32084d30dda017a56cc4f715b12bbe39384f700f92bb612486c295d70794349866c95d31c243614ae78f161ff256fc6c714f92b6614a807c957f207c4074a978c26005a53ec78714f92a2654b8a2d0f8628c43e48a3315b22a2455f8adf15b22a5c51687c914661f0c51887cf1436252448488c3075e0eb402f8ae70b0e127c56d881695cf2a5c5168abf15be1f24519836d102d2afe54b8a2d0f8628c43e48a3312921f3c50d8adf12122afc1fb8acc95bf2a5c51687c9146624244a487cf14362b7c38c8abe95cb075c3274adf95b22a5c51687c914661f0c51887cf143625244848adf10122b6c279858706da1fca571c4c90fdd2b861b8858495bf2a5c51687c914661f0c5188add9036204a56dc3f907ee01f256cca97145a1f3c50d87c30b3e28c256bc6130ef92b56306877c95a7206c567c717101d2b1e06480c703b2076c53bca7700052a5e54b8acf14652a86052877c953b0fe42eb8816952f2b1c5188a9d152e091c12482411292242446187cb1542286c25784ad094e005c03e805f02520b442d28ac895a302ac16f4acf958e28c454b8a9d0d6e091c4a48909159e0fe403e84f11036203a567ca97153a2b1c51886b7159b206c4084ac7953a2a5c12382490482252448488c30f821f145198a1b095e12b4253801700fa017c563812905a20fe4565c14d06fd2b261bf81730b092b1e54e8a97048e09244a4890911861f043e28a33143612bc55f8017158b04a42c24ac387c60dfa560c0c505dd2ab60eb82ec953f031429a4a9d952e091c12089491212230c54f8a9d14661f043e58a311436049c094812100fa2a4c372805f0d76168c27c8580953b2a7c54b82470482252448488c3155a28c43e28a1b024e04a40908abf153a2a4c02f85811573135435d4aad953e2a5c1bc8ab8953f2b0c54b8aad153e162c50d87cb14661f145188ac1158a1f9c4074ac5955a2a7c2c58a1b0f9628cc3e28aab14612b0e54f858b14361f2c3858a3295832b043fa86ab102d2b061ba87f50d5e1df254fca970482091c54f8a1b0f8a28c455687cb14662b0456186d90d752b0e35588070fe12b063bd86af0fe2202c1bf4abd86ea1df254fc9491212230c2c48abf14661f045188a9f0b4a017a556ca97048e25244848373155a28cc55e8a310f8a286c2c58abf8ba6174403e4abd955a28cc54b836b15712aee307877c9573206c557c70b10212ab654b83730482252446187c10f9628c450d83af15712a7e2d18588952f25244618a97153e1dec1c18aad155e28cc3e087cb1462286c1d783ad15731624559c5a300bd2abe5568a97153e1dec1c183851292242446183f907ee2a7403e86bf156e28c43e28a1b0ba2162a556ca97153e1dec1c18385129224244618aa114660fe41fb807d094212b45564a9f952e252448488c3153e28cc55c8a9d0d862acc1c18381059e0b445578016956724244a48a9f14662ae454e86c30d7a2a5c4618ab7156628c43e28a1b095a01f41fb8aa307092ae654f8a33152e252448488c307f20e041c282cf05a2005c55986c1156e28c43e28a1b0ba6162a55bc3af0dc92ace4a488c3095e1294556ca1b0f8a28c41d783ad00bd2a7e54b89491212230c3e087cb1462286c54f84af15420e0c551c2cf05a2005a550c7c114620ebc5514a9f8d821b942d28588952f252448488c3153e04fc54b812702522a4c5538a9d14661f045518a310dca2a82553c6bd0d8609bc264805e952f2a7c09f89491186286c55387c5152d2a7e4a488c3153e04a408e8a1b0f961f145198a310dca2aae40d87f0953f252448488c315262acc0938121153e005c167837d15561af436186e5095a28c403e87c115592ace559812d0282286c3e28a31156b1b643fa4ab394361f1451887cb1466230c4848a93129204643728aa8953f252448488c3024e048454a84af0dca1b0c51887c1153d2ac614881aa955f252448484af0956286c03e87cb155b0fdc5194aab82d6252448488c3052a01f439084f314662a843e087cb1462286c09086e4954f286c3e28a3115422524461813f075a017c2638aa695531c2c35e4aa794361f1451887cb14662a9640d87ee9547252446187c10f9628c450d83ad094e017a550c9491212230c36086bf0c2a185c00b81290246286c3e58a9f94662a76391872100f92a6e4248a99809620d641a883c952f1b94518482f905e000a54ac615095e1b02549c6150c2e005a548c003009620bc447883a951f20644074a8d8de2017a545c54f0f452a2640d87f28dcb1b9c372805e950f12b4542c5d10b012a0e3c182da95031dec5334a7f8f2e0f4c3fe4a7d873e1f7253dc7990c9929e6254844a94ef01a44198891109129d6424806894e304445384a7386461e92538c0ab015129be22184410d751eb63d6875b0f5529b6230865094d707943364a6981b21522533c1eb0cd92996332831294c70cbc4dc4a6193720ce44c14a5f94ba28342ae89f894bb154c2ab89fc94b7295c4dc8a59865e267252bc31d0646268252aca0f0aa628a2529c025013e04f4095806b00bd) (q (ReplayFast.packedGroup 6 0x32264aa85f918b225743c28622990b2e4c4a84c2592ba1e144aa85f9188e2584311878b0f0a19cc3418675125225443d3808d01120c541948c24988f25542fc861b0c4619cc33a8c4698d7321440d8c6b191132360f8867099171a1449e4c8598d63214644c5170fe532164b0854f1909321e340893c990331ac2a789550d8a1b1c4ae8aab12c23204642c8251052256449c87810f1620c2641c4b30b15320663586c512aa1b1c3f8895c98d731ac4ac838701563164496833505b131c604680890ce61a0c118892898d731a41c38c6b18e21b1428b8c4298f718643be4c71929203b463d8c7118ff1e244964c7d878e2d0a63dc95500de0144026889d0f9e251405d85170026027c259858898e30e1c635882518b225542fc8c7118f319cc3114c71927a31644aa85f918e2188a63bc46d18eb1bec3264c73870e02ac18a82d9125931c630d808f011a19dc4a88c450eae30ec37c8c5f12c131ae4aa8c4f12b9317e2dc87fa989f1e146274c59835a31644ac8c6b18bd31b619b80f498d731ac62c8959125a1ed418a81ad011a02240dc892906920d4c1158931124a073c15d82f1018a31a262fcc6d18bd31be16182ee98db0234044869b046131ae62c89590c363114634c5651281319e0468089069208c2632c78118b71e346324c598a9e316c49c8781035a319c62c895118cb19d43d14c598f0231643d4831506460ce4632893098b31e0404680890ce61a0c62c892898cf186c3c5878d12c2254463387ad0ce630ea633c79112621e344a8831506723196494808d011207ac1134c63877e0f4c21a83ab1269318637d864e98b706b462d8c5f925231760dc892c98b702340448c5b0f1a1e444a8893103d60d041134c5b8f02023404487a30ce6316611883150f4d315e37c864e98ab1a0c3d14c4f8f86313a629c4530c41314622784650925313e36387dc989b075c3284c4b811e0234624c6c50eb1311e61d8950988b1e543cc896112a21a3c61d4c43904a1fba620c0c501e520ce4488832987f05f454dca9b00d130f62d685ec9877023c0468051009e1c4457e8c398dee1d4a61bc25904aa104a61ac0c505e130ce15d82ee983f0234045832f063a307c49c4c31815e0b72617c389081d2a0e19782bd07122a0a57ec08f011a206c57e483b9076012a616c5f9011e023436287590e2219cc326895098570e1c3ef4c29872a1f7a613c3e50869309611781eb126120c619d87a6905f20c44174c23877e0e1c21a4c2188da14c260fc93107d610da60ec39f0fbd222e1998afa8e0f01a4383884f1106222a60dc5f907731b1c31043b7877201641db4b259052306458886ef164930663f987f1182f16a45b64c158bee17e45208709148d304e3e087de982302940714c0f868230360f5822e96230ecc5884c0b899e132c31f4c098e2a07bc3354c0786820c2a602cae30961300e407881307de2b625e0c4771781300623a8bff0cd2153438a871301c201f25ffc01508ea19a4336871503e92ff638a875697f71c444a84bf9809e014404786f70eb12fc6504868514792fb65f686f30dea2fc25fbc673004e00a445b867f0d0a232c4638bf58c0e190a5f9cbed0de21bbc5f8cab300be2fbe1d987f297db1fbc3f883b115652fae1988be9807e03d25f3c56514312f965f28a010d0a264a5f2c6770cf22622559c5a515652f8e27984e70ead2f861f6871910292f7e1f5881297bb1e4457d4bdb86721eb25ecc5670a912f5e0e7820c96df155c5b74bd58f961ffa546c14709aa2a325e9c2b508612f463c1832f166d2f3e2a987a6979b1f2c5cb4bcb83c60c3a5e4c78d178f19ec3d14bc58f9a1ffa5e1c6730f452f063898668977f1e0c4284bbd8f061e925ddc6730f492ee637c87fa976f153c3d64bb58f221e925d9c6870f592ec6388866a975f0f4c5a14bad919a1b1c4624bab84d6017a5d4c54f0f4d2e9e34187a4974b15a43de4ba3879a0bb25d0c70b157d2e5e3cb8b96973f1a543dc4b9d879a2d0a5cdc46d0ca12e662a787ba972f0f343ff4877909a222443b4b95878e1ffa5c9c46d0c992e46304877c971f0cd43c18b88971b0cd45a34b8b8f161e8a5c4c78b0f4d137e26e84de90a31e443d3483980d220e44284b87872a0d8a5c2c3bf16852be63c38af897071dec35e4b81877e1ffa5bfc1290b152df621f847a96eb1e4c5ba4b7b82fe03d25bcc6eb00bd2dde33e87a496eb1c0c3fd4b738dae1d4a5b8c39f081d2dbe3c787a296db1bbc5464b6b8bee19325b4c46d0c5717dc32846258c4a1d7c3154b6787be2ce25b2c1eb0cd52d8e2ea8b618e4a203a5afc7050ff92d76148807c96b716442f64b598d1e1eda5abc4610c99137e26f87fa96ab0e1c2074b538df619525a8c2c305d92d3e2d687fe969b007400d80f496971e4459f4b498ffe13943fe4b478f061e9a5a2c2c907560dfa5a1c5b916831e543ff4b3f8efe1e9a59ec2c9061a10a41bf4b3b856a10da59cc2c906192cde3c787a6966b170c3ff4b33871e1f7a598c5cb165f12b42c54b2d8dea017a595c693069e1ee2594c71110212c9e23a854c964b169c3f74b238aca1ef2590c5650f752c7e2b28548963b16b42a34b1b8b9e153258cc6f90cd52c5e257858a962b0d3c589c2b5045d2c461d8805e961f11842a44b0d803e007416f4b0b8b9a1532584c5910fbd2c1e16682cb002d) (ReplayFast.packedGroup 6 0xdec2c54d2988b6197631f865d0895349e303894c9a4b1f0c3ef4d238b1a2cca690c0bd0a71347e2858a9e9a371f143ef4d138f8a1f6a688c821011a022c1f58345086d3416046808b085e202c21c4c298f8e30a267dcd17166d33961918b4a96671f1c5994c4799ca33ec40f89591046252462389391282154c5e8892c99f734144ae8ce5188e25042d6858d1a2624e467d89591a361a544a687851a2234144ae839f125933ee4ae808f011a1dfc68f870b12aa1f0c67d877f1a39347e3bf808f011a1d5c68ec6731a331e3c68c4d1b8f6e153c2b589251942252268cc7a31a2f155c49e4d1392ba023c046892d0f0e344c40683e50eaa24d43628d158f8e0e543f14d13925a25743c3808d011610d41c38d11811e02343ef87e50f861b14687c9550e161d52686c55b166d341e388870b12a217f44aa4d05988e01bc0358d018b3e176a677c1b9041933966238cb180de01ac2f04c49807e0832623cd05188e34045908958988f34146588cef188e33944ae89610b5a163418a8d0718922562685c7c1011e023467d4c498efe1f04047808d0f4a1f6c3398c489a0f24c42b287b71a0e1a544a64d0980d6238407c809d01c5341e3c287c1011a022c3ff8b97077e24e461584349a0b32c46238ce50b5a34044ac895d105624c44b087c11a072e5c49c4d01929232c44988cf5188e33944ae8cef19ff332459f4cf5863a24b2658cc4712c233944ae87c10b1a02340458cf512b21dfc658831518e624e43ef8387085e0f7c49a8395125933f63e0808d01162e0421b4cb1988e33944ae8cf512b21dfc4b087c119de1634047808d167e1e943398cb119f71d6467cc6c50fb532c62a78cf512b2311c672882d129232c42b0892499eb16b42c6856519d2249467a87bb19a2252267bc3df126933464158cd1127933d6623896119ca25743e0858d068a24e44968cf3873e33c63c387de99df311c4b085ad0b1a1e2c3cb879312b224c44a88565127a33a449289490abe1a3c3db8ced905633ae650893899d3022c04480d919cf0d2c0864ce580de01ac2cf85de99c70b2c3be4ce18bfa193266fc3bf05d92c3e05e8b0e99bb0af41c482da99b70aec16d4c5798ae204266bc3bf1021333e0558cce99a324e4662c17f0abe17b2639c08b01120c54191833b1262249406c85670219311e02680510b9a16ac4a4808f011a206c64c8c4715561d643aa8cd10ce61c446628951127231cc66b89590f02253434b893d1252157419c87aa99b303645ec4cd78d2a31fc4a64c7392aa17f43398cd712b2159434a869b0f7625344948c731259335e5e18cc98aba24f2623c04d00a217342d5881b129233244ac8c470f221e34498895115fa1c443488673102224f449483eb19a715745ed8938988f013402885cd0b56206c64c86c50dd225346648959188e1e044a4808b0112331449c8cd31062249408680d9126224f452b8cd58aba1e9a418c5611061311e3c08c59188d334e18a804d00a217342d586e9129a33244ac878119a62bf44a886750f49334e18a89590f022eea664c04d00a217342d5881b14db32642b287bb0f6e33243958a6c999315943db872b0d1e20444a88cc90f3624c2668c81b19321734047808d00da01ac027804d15561d643aa880d0e2225443cd878d126225642b286950f760d141da82c90efa32a46684c73837231ca668c12d070a06a41264c738c4e31cc667c44d0a4529b64aa87b70d1e25442fe869b125219cc3dd831510220efc664893103ae29b42a480bd05e53336654877c99971e240dc8af494db29b44a84cc980de238417f82f70a921df4663c44708f5331602885cd009a16ac40d8949011e02340458cc5197e1d5440886730fda1ba41df83eb07ca10e44a68931126a0c546638951197a256449e87810aba1ea2663c2c3062a331c4ac869b1991331e16183151992331c4964cc9955a24a2662c5cd009a01442d5881b1292023c046808b101a10dc21a8315070e1fb41d58759126a24b433982bd198a256449e855d15f5331e3398315069a24f4492855f15f5331618a869b0d2a24a44a681b90f120b6a661c1b90c4d330635a8384997f023c04687570fce1d4a65ec08f011a209465dc68f0ead32e6643894c996f1f243fd4cb583720b6a312c1b90c4932ce2fb87789963022c04480d906860432656c08b01120c5419a8cac995f183c35d4cad924a03640864cab8f323082654c01100261862653c67318593296610893c9947075c4944ca182fe17b254bc8e1113a184454b4c9f8116022418a833b021a249264ec7570eb21c4437489510cea253264dc931153f1e7454f4c99811e023438586d90ea9325e4aa87c9011e0234028804f104a1fec37b8c958df21d4a649c6c70c4530b6616893c99231be43264c6b811a02241a48c0c988b167c2c04c2d98b225542fc8c2d0c462554047808d00de01b43628c6b0f5e1a3c3948754985b312c30d8c4518b22554047808d103e1ee4347895108da2bd436287550df230b2647c6f9101d312e62c89550bf21ecc3da8c4b0c4532261a2893099030d241874c6b8d8e312c412895c984b3094492854f0ad6159c4ac8941127a1e043c786810f45309662c861b0a9e023c0468051009e3204635895d0dee30944ac8c890ce61d642b289410ce62524047808d0ea6207c37c896112aa1f0c30d8c4518bd))) (q (q (ReplayFast.packedGroup 6 0x1edc4a4881f12c216e43ca882b12722d0c5ce8c97078e24c43038d7d926a34d6164877c9a5b20943db4ca7952e36044ae8d2d0d1625343c28ca69a5b153c54b858d1a5a25242b58925103e20ac4b089390b723282696cd8112aa25743e1808f011a1d5c388896112922a5c3ca808d011e1d5c37c8c5e998f05fc2074b898f9a29fa54bc7ab0b3e2a5a551c1b915ed2a5e54b8b8918d2256254bcd3512ba16344968787152e2a8c6148934954716343d58c471282151c2a2808d011622744708aa3088a10fc2c5852306e20ddc6848d2d085e25846c88938952f1eac69a8c471282151c2a288e100de35f4069877d152e331a6ccc7c3129a365e36387da9b2b20ac5ac4d7d8a8e01ac44e88e100de0144071809d0a46151c009877d1afa182422f4d9399fe0ffa6c8c7c119e534d64a08b8912b2311c2b28af30a8a037c69a4d8d8d2a1ef269ac56519d2013444e88e100de363469a4d8f8bee19e46614d8d88ea2a5c6c4cb070ef934d65be80bb0a452e264a0808d011232e44b0878b1b0225743bf8d351b122e243d1867318e6359449c8951181e24a46c5c68712792e2669a8d89197225844ae877f17113626623854f0a8e03644928561129134d6498895d19ea32e44b0877f0f1634d44a44d878a9e2d2a6c2cd650f49360e67a8b4a9b03167c3d54d5798ca254268ec77d0d761af425781a71aad32e63d5859f12ba1dfc6238949197234726bec0130146320a65cc08f011a19cc6b289510e221d4c6be86d7197135f661d86071afa30ea68ecd810f221e3449889510e22205c1f5893918e634726c0c7a30f4a153c2b08cf50a8e35fe49280d9126135f63be8c4700da01ac3888689102e203c335882319fe0c0c1ff4d7b8f921ff26bcc6b9070934b66238d2c9aef01ac0268d73814e04aa583c89d11c22c1a6b5c01308ea038c2a64d5d8e36203a6acc78d0f4534fe1a6842e9a3b24f4445c55d0f591eae445894d1ab225643c08d6b1292311c3d58ca512c21e2c49e8c87197f15743d14ca590362d5e388880e8f5735644ac8949128a25443c687ab1282142c2d7855319491eae6b58d1d197e1be46ac895912a21e34445894d0bee19d43d58c4716ae151268ec9511a7e35644ac878d111625343c08d6b12921eac4a28c470fd6206c4148961127216cc6ae8d1d128135764a287cb1aba1ffa69fcd5912b225446b58949128a35cc69f89609aeb0b4c3be4d3f9ab225643c6888b129a19d43c08d6b1292311c3d287a31a7e154c4a04d738f1a1f2c2d987fb1adf023c04686f90df61d5436c89549ab335ac445894d0f56311c027804d1ade35644b088130f761edc40783150d361cac49487f1070e10541da892d07ea1e240dc8cdb126135666b58949128a16cc3e58d6f0f5635c45ac89510f261fea644c6730d363562631c08d01160efc6318c89086d35c6047808d0df21d5465e86d912a21bec4aa4c63811a022c6314d6f904a35aa6b6c5b317a935ae02680510b5535a63ed808f011a1b1436387530e1225526b3c1e50cd5222e0268051111616aa6b2c67b127932b667a8cad1261358e37c87fc9ab71a2c3354cd38ac61eb2445c88b1aaa25646ad8cbf0d2e20a43398949127a334c4944d618aba2f6a6afc50b0b5e154c2984d5d877e01ac02683cd078e24c449a82c906fe04b405185469ab7222c6a4c08f011a35226accca30c9d355e551824a9a9f1e0c3d1488b8df22514445870b0e1225844a88d4f12913556374808f011a20946a9c6950eb1353e2d987931a9b1f2c3fd488b8dd21be44a2808f011a25543e7888b0d121c443ac8961104a25644a4878b1a8316cc3fd488b8dd2023c046806d00de2544394881b0eb2252433986950d2e256449e89290f1a1574445892c9a770f1c3fe4d078bf2188a64dc315183e24b2425c84b00d12e3e3398b8e990b1be43888d071909312e344863e971f1d5c33d8bfa8f57153c4a2808b0112013402889490b56145c69d8b8f020a15ac18a893d12b21eac6a089608f5715ac4ac856712821f2c2a785af0f1e1fec37c8cbf0ce61eaa5c7c949188e24945c789590aca24f44a0850b0b5e353462589610f2a153c6108950989720942d7850b0a9e023c0468cbd0d1e1c243dc87590dd2253464d868f18d624a449686850f12312a6a6c565128224f42a78819101e1c4465589509a8b1ba45554c9d811e02343398c9c971f2e3c4b08c470f3e153c49e8d450ad92e3e492854f171d34ee05e8d3b12c2353c6a64d518a1614d26a7c5b30a9e159c6a74d4d9a7625842d980bd0a9e35346a7c9410a161e5429a4d4d8a9e15944b08959124a2e3e5c7892c9a971bec3fd4d498dd21d526a3c3d30ffd34ee2a78c471a76159449e89591a8b34fc6a04d438f02188a6a0cafd0f5934fe67a8c73126234f449c4afd8ce619ec57e89509a7701ac47089410a1616bc69d8d3f0f1e1e644ac89510ad620640728813101e029417f877d0cae1ee269fc941017a153c29a4d3d903a2f7a69dc9410b5e142c05e854f12621e7429a4d2d9a5a204a69cc79d1a6f142c2d785349a4f349c4a84cff9292257469683f512620f9449c8809188e2afc4ac8791064633fa69accc90f4d34ce0098129190534b640f8d2c9a630e7c3c387e49a5b311c4ac881b104625746968d2f8e16205a696c77f127216344aa87c3183a24b2695c4af152a) (ReplayFast.packedGroup 6 0x388a2e4c7970b91397e3c38e289bc71e746ee4d778f2a35da5fcc08d17f12ebe3e68bae967b0fd459e4b538bfa2d4a6ecc78b0f49373e01d8dd899970b2c6f14c9d8686373a614c7871851307e33c8cca9813206c64e4be190462f825e8c61318112efe18a8c1e95df0c745df4ae98aa62f4222ac03b15dd033601780cc85430214150429f8c1e2ba20c0c085053d02c60418180803b007405841bd803e06f2067c02f019d032e01780ca83bf00c40ef41dd80620772010c02108a92bae3098aea8a0b021c2824503810e140a72ec7c114f9383e12f8e0e899f023c2674ce98ad233a25b9c68916e52df601d8b7c9933206c64c4c6b8d2631aa608c037182111e601d847888fb00ec23e447f807611fa23dc03b08f5010e01a80428a13023c28440bb804a02ea15bc08d056d0636045818c808300d402041898116062256cc03b15b1038e01b80e281cb00dc07240e9806e03a2073c03701cd07ee01c81fa83eb00e40fa40eb806e03aa0e6c0270399062e045818a83f300e40fc41fd807207f20fbc03903ed117e014845e8397009c0e541c9804e07220e3c027038d37f60458dfc9b3713146cd4e5b859237ba72cc17f065a103a72bc05d0779395625685809ca712b43604e51877e1ff2727c4770ce1393623685c30a163212725c6d90fe12a361d58a8d087139260c384389c8f13e427587569c8b1d4427687589c8712b4307871d0d7539063e08ae69c7f1f043fe4e3d8b861fea71dc1cf1c1538e61a78df69c6f15845c64e25838a1902424c13b086520f63e08e290dfe01a44248891107a389436786cd009538d63bd866a9c6705b41bf4a8d8fe22a343f94e318db61b7402f4e2f84820df2423c84700d138b6131824c99c311b46704e2b89fa17c2714c5991c4f0e943ef4e258fba1f6c1d283a30b2e012a13fc28104fe0bb2711c3db1c4316fc3ff4e1f815e0e9416e4e1d83360df2421c04b1106210a70dc5c31c33142c2984e0b85761e740628e0a9bf70d3c6fd4e178d321ef270ac7c10fb921de43b8068906720cc0014835809620d44384b8397060df243dc88d10f5384e05582dc9c230eac3f84e0f8336072a706c1a303420df2705c31b05e138263e28e078b221f6a702c3870fb9380e14583849c0309241be4dff8b9a205a6fec161027606225e3c557178d37ee4158df98d361ee26fbc6990f7137d634d87bc9be712ac2254df1870a0df409f8aa68a5f14bc1784b798dda2de26f7c1eb061537b61e389b89bd737ac3cb879d143137ae4de8795139937a64db879d13a5379e3c787911379379652287951421378e0f883129bc3167c3f98ddf8b0a1604137813f15c6017a201c16f02e62bca200c40300ee10022e4c3db0b921ffa6eec0c50ab214da6edc47909d213dc3a94dd987e62b626ebc28f049937562d485a700bd10a621484190615374e02d805d076937460b984049b9f0fa406a830c9b9b17f43bc4dcb93ba0e3c4f84dc98052190a267c4cf0a11371e2fe864e9b8b0b0c1e082ec9b8706b41064dc1838219026ddc2c31b6f1e6c5564b5d807e124a56dc69519f929b601c8b5c882f36ec40f8a6d0aca105c6df8db715b536fe38c8dbd87ee20426ddc5d515a536e615587190ead105e40f841714da30646d7c0250052148a20bc81f14da105c38b87191b6e01f42eb881302de2bca3f6c6950c8d105e40f8cfd103e29b4408880f0baa175c20b8daf0fda0fec03e8db7806e00ec58f47ed87fe0a1c3aa87ed1b2636ca6dac2bd057626da6d9c5650a4136be39f8509099a1fba20bc3ed07620ecc20b807d112e2db402f87ef099a1d52536c81f0a522a5c5368aa495b701f456d8dae9b630ff46d7c5d7102536b648c807c9b5705bc2a64da9802600546ba4da78a161de26d2c5f70bf228fa6d1c13f0b1136860dc8622908f223c4234d9b888212ca6c9c02502922db26b4c46d0b5e321268cc0250052149267ec5650f6d30ee61d87ab12b225343c08a971a32256261dc95119fa25846c0894d0f562564623808f011a01b403586730d0624a43888c3b0eae205c30788230cd607ac6c94cfd99fa2522685c7810f4533f66c087ab12b225444a68781152e1e3c2c685530f4625743e089590f0219cc6b44ced857a0b6a64dc81d193533ae1fa8312992f0ddc0954c858f3214c2549c1d70ca51eae3d5859f1292257454b8c9712a21e64623858d1526153c2b58925127a321433987b50f5e1a544a68785185a2e844b085b919fa33aa642c95d190a25842dc8ced011e02343ac8d0b1b361e144a64c85903e2afc40987b9077e0c543cc8c850cfe24a41a48931125a367615d8ac095271eac4a48c97152e311c2c68a930d2a36744b08d9f903e1eda6cec58d188e1eac54b8c9712922a4c34a895112ba1e64047808d1b361d4c37c8d769b371e6436b89550df635da549c95d129a33444a885f7127a11b43cc8a930c99365e3e18d969aef1f0462f4d1d8f821f6a668c9510cee24f2549c9510df22afc4b086fb12aa16e43e0894d0f0a01b4027889d11c22a4c67c8d1c9527023c046889d11c20144549861508be148c05a809f124a162c3568cd10ea9329e2268620992f1a3c64b860f0f562a5c623877d194e183c29488e100de11e4696c7090cd1329e30784af0b1635dc1bd8ae896e7023c046870916e5325e3478ca712aa2a5c696895d0f86)) (q (ReplayFast.packedGroup 6 0x3c3c4d4855512ca3c9475a89b49e1f153c2858f051e1e155478c899b0ffe3ad41e38f289e330af47828f2b1e323c743bc4f2b9bb23bae7948eb59e0a0d7c7758f1f1d693ca63dd8345069625aa787ca33118625244c78dd913d63c0c51687fb0df62d6451544db8a163c1426d8f0e9e4f15ac792c34b0f753c762fc8f1f1e39136e78284db136a26cc5a1892d11520f4c1e3899d13420d1478187b9135e3c8e3fd86fb0d1e26b2790cc7d1341136e78284db1336266449488a50ffe0f1c592898689b73c1426d8f23057a142c79087789e472d0c5284f218bf22d0c78d4f1f8ad63bea78ec979124a228478144db857a142c78287790bee136c5288a431bb20f4c4fa89cb068a3c5e34787b89e23236c4b08a4b1e0627da383c3d31d5a3c5c4e344db8bf217dc2858f050a6214d40ad8f151e2217ac26d87071e37236c4b08a4b1e063c666ec89f68e0f00cc1ea87070ff53c4628585311e0a3c4278bc8ad12623c0a78ac087010617c2788c58d08c217e47888a4b1e271b643f74f118bee17d46ec87fb0df23c4446589511b4a3c0c4f74f118d1e19a2787ca31118625244c789a91bb20af44f58f03145a17e43bc4f0d8d1e28aa781cf030b52169c3728b110fe13c2e5148a0f0b5e2872784c945001e002c00688829e0f0d2c3dc4f058f9a1f4c5134f038fde1fcc1d986e49e03216c4254eff839e083a77ec2cb03ed3bee1a887ba9df33a744e04ef7816220dc4314ef5934e16bc4d24ef3870e33b2778cef106720cbc4c04ef1930e0ccc4d04eef9dde0c9c199899c9ddf260418e89829ddb0ccc3d34eeb9dd637b26ecc3891bb13bae3e687cb13a93ba63e68dec9d473a8c7748a1b0b862832774c5b30b72282a751ca33143216bc5134ded9bda3a8a773c23b0d7d3b96291843f0a913b8e517859114453b862ea85d7001d3b7e1248df094ab1e9c3d28a550d06263c2a9898a9dbb031429c4eb59d6a25fa76dc9c70d8e270a76cc98f0aba262276bc7a30f161e444e64ed582da04b2769ca330b22289a768ca3d0d06266a767c16703113b365bc805f08ba1912765c28f052606aa764c1ef0ce13b1e1248e310d793b1671886ba9d8701ec2788ec18d862d4c1254ebf8f8e1f0c4ee4ebd9bce1e8a75dc4f509e2112a75cc07100ea176a75bc03b006e152275ac9691d3a259a759c559153d3ac63e287c3144131862fe879318c13abe7518ded1d3a1e4c4e24ead878e0f4c4dc4ded8ffe3a746f64ea79d4e3aae52586c714793aa60b6812a9d4f292c74f8a3c9d4b30944a643b99b4a0ee2751c9cf172e26da750c8e1111a3a7e2fc86209b93009c6e44e9d8f2e351a626ca3d133629144e685f70f3631322eec0770bc117662ee80790bb13a6e03a80710bc13a66398873d0d753a5e3e387c113c53a5630a877c9d2705c40724e799cf23a46748855d0ac625ca748c9fd0ac225b273cca2f12f6157c5024e739cf239ca747c17101d53a363088668808702240214e8b9d16260c19089629d170cdc18f89669d13001400382d29d0f28a42c88a1c9cff25c406289be9cf339e4506855b12e5247673e891d1cfe1f6a742ce830b561472741c52302961472730cc470b3a3982740c0df061939fe3ee8395135216444d34e7d8f8a1f1c4ea4e7b84ba1af273cc5530ac225ba73bc8ed0aa6005a73ac8830b2223b2739ca2f142a15544bd4e71935226942a989b09cdf0b4c01b8039062139b601d80390ce139ae3228a8d83362a32734c96506962672733c6090d7a19040d38a8c9ccb06e457c4e6393860d2c4ba4e618af216845a9805e9c1f12bc25385791a27117c28e491d923a344c4ea4dd9857a30061958cb497ff26ec16582cd11bd2f1e257844a96a71aec13186c2968b1e6c4904af582fe0cdc2094a8d84be071a490c2c307820c7c556491d93ae16444ea49198aaa2a7a48ac1b715e924464148a8c921b1e345e349098c223002482c61117fd24063c98b5291fb1dfc6ec40179176005a47cc8b511f123c645688f091eb235c47a48ed918623b2474c8d311d1239646d88e491c3233c47048df916e237a449c8a9112522464508890911f232c447488d918e2232444c8a5111122164588884910722fc441489d87be2d1203ec89d00f921e644e887890d7226c4354035804600d2015c8950055219e00c8866912f009c70740438046010a020c023008101f644b807c801f003c03e400d801a01f2005c00b00f9005e480801691f323e400b48f191e2005a47ac91d002d23b6484801691d3246400b48e59242005a470c915002d237e47e8016912723b400b489191ca005a447c911002d22364868016911323a400b488591ea005a441c905002d21e6470801690d7237c00b407380e6005a038c071002d00ee01d8016807300e400b4035806a005a015c02b002d219e449801680eb01d400b4037806e005a025c879009501a64418068908322244204837911220da001c88d0005216e446885a90ab223442a485391222212427c89110a52136447886a908b223c4334069909e01a2420c84d00d1012e422804a907f20fc02548379082012a001c83700052bb630b8aec99131e6c6444d298c2234a232ec6110cb930060078c0097ff003c5ff4ac7805e2b1a6edc03b1bb533360538ccc9ad7003c6b54c038076300a5f9c82917e52b7e3e18ade9c3f1e1c70f4e238f2e) (ReplayFast.packedGroup 6 0x231c50e8a370b663c0c5ca89ec917f0ccc5d347079e0a1c1c51d8a1d147216cc62a4707917e376438386730d0a3cfc7ae48bf8b6622fc4a28a251e562882383cf051bb21c1c78e8a4d1e1f3c3c4fa4f1d9bb23c746ec8f3b1ae315945ac47079bb23a743838a4d13ea272c2b28b028e0f376478e8dd9037215946d787bb062a1ffc3fd8b7507ae0f543838d71068a3ca479f89f1126e23dc01f86d9108e08443f7886f1baa094c1504f619e323c6c7828999125222944c689950b663c0c5ca89869e333c6c66a84c11e0a3c644c8898d1ec219cc67e89970d0226227b0c5b31ec2265c2b28d4b16b2264a7b0ced917153d6e77787a49e333c6c66a84c11e0a3c645128a3b0b663d6c33986831ebb33f45264f5b9bb227d47908a4d1e1f15943dd83451e1d3c667ad8f190b5a16cc50e8a230bf2159467e85450ce6118463a8b59143d3c667ad8f051e323c146ec87fb0df606e47ae4f5f929e243c54d4f5d9ebe3c143fd86f9057a0b7c0558f5d0aca36cc6d785230b52169c3d58dd508be10fc772854502e2177c2758b5916da1d5415989ee9ebf0c545908f5d91a6256459289f29eb73c843418f598d0e27fa78dccd51e3613027a3c17f01e53c6e4da8a51133628f47a38a4f1e3615943db86730f760c540dc82bd0bf2189c2268ad10a453d5e24184810bd53d1e4cd8ed11e430ccc3d24cd59e4233544c789a9145e0ccc7a389fc9eab159c6a4c0d90a8d33566a48f211eaa16cc4c689a714460ccc66a89fa9eab3c8452789b513360ccc66a8a089ea702c42f94f5183aa074c53b4d499e42352452789b513363d3e1998a091e8f1a1c3d24f458ace147279bc1ad1505352679084c11e0a3524518898f145e26a41998f3716ee28aa79bcbbb12921ffc1e38f4713d5352679084c11a9226645268a071e67157434387a29a933c147998f370ffe1fec1e386f90df61ba46a4874f0ea23d3c1598f511b923d1279bcf371e65140628085ea9e6f19cc78287ff0ff60f1c37d8f37197e3cfa7a8c609119e2c927a7c8b51b9a27c2799cf05172a3cca7a3c6071b921ba45e0863f181611743ac8b11056637543fb4f339e663c143fd86f91e8e181c334847718163d2a7a6c6430c7e09b40e34f4b8dd21d3a605cc0b0a113d1e4658951164a27ba7a2cdd518163d12799cf05172a3ccc7828f370aba1a245004f1d9e3a27ca7a2cb110fed3d0e06c830c9e6719cc78287a31e6d3c8656d84c09b9b1b7c6e68dd50fdd3bae0eb8c609d6b27345a289f69b9b1bd430487f104d6098432286bd0d82116c2798c0498fb1a541714c218ffe3a741e389cb05c627d252ec4fd0bd5163e3ff8e9d078e267417189a089b71ffc74e83c713820b8c4f544c189b63a8c7828a5d098228c450b8a510d2a3c3c1718c7d13e913067518f051d6a28cc4cd8a19144e26d426085511411130615e850b12c2236c61084c1148a163c6e68a4a8b1f182436f86410fde1fc41358dd48983142c15e8c211dd627dc195838912be247c46c86070f6e15ac4bf8a0902fe00fc7908a4b0ef203cc5f58ced0c06181405f80af035a06d441786430c8220ec22686c50b1e126c28084c09e431b7c7a1863e9dd70b8c4e6850b1e3e2a7c4bf4c218d1629146108a089d6b3a8c7828eb51352269c4d28eeb0aa2268a775c50b1e423bac1718e9d13393bae34589ad1956268a75acea31e0a3ad47758b9513d53be634a86409dd725244618f03145a352c515868b05c63be275acea31e0a3ad4799854f0aaa3c1463e8eea9e5b0d443df4eb59d463c147998f051e5a3ad463e89e89d6b251445f8eb49e830f4c1774f2d98fa3cb42fa8f411e8e3d127a4c4f708f13d1e285853108c22ee45e74f459e5a17f42fa88cb12a227bc37486950c7e11743db8b110a2a1fda7a0c50b0dd21a5431f8f4116b23d0e28a87ee9e833cec6108f3f93ca280c45b893d1e053cee465895113de3c0c51f4bcf8c0e1a2c3344a5d89b6297451889b3149a285c5e7899894bb29744d88e711e763bc43d34f3b915224b45924f358d0e2e2a52eca5d149e28cc4cd8a19179f0ccc5e74a5d9d463c1452e8f33928222ec3ff87fb078e1be44f38f0314261bec79a8a1094bb3a8c7828f3b14ba229449485f50ffe1fec1e386f9130e3c0c4ca85fd13261a243748f3294bb3a8c52e4f3d88b6112a79dc2bd1e0a29746d3898c94bb3c143ff83c71e6e0ccc52e87a69e73181c31f4f378ff61be44f98f1d0df6290479ac6e90d12181c799c63f0e9e19a422e8a5589d2142226dcea31e0a136c51d89ab147a295478cca3918ab231c4a687ff1d3a1fec1e389c313da0d1478187b9146e1bec3478a3494ab3c644c844db89b629544d98a4d1e32266252aca55142a262c78c89a494ab29544c089b11ce2315252acf0514aa3cb44c68f1914453cc61eb83d515353cbe3bd830c9e5b0af46d34f2b9e0637644f44a558bf23cac49488a5132e26547818ef114a93cae6ec8f2b1e3227ca795c5f91e323c7646989591e06291a78cc33314a9136e7518f0509b622ec50c8a17131625044d28dd913ce3c0c5098e9d0ff626f437d83451e2e284226dcf0509b6289c45f898d128a269c5128dd913d23ad67818eb5144120d641a82a09d6b3a743fd89bf0df60d1478b8a1e89b73c1426d854f1d6a28c44d9899914a215546ec8f291e1f3a744e54eb58a9e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e744518a748a03165c28048a39146249c1ca8c290fba165c7cf8a989f3b16e47ce87fa9f3f1b4c34a89909f3b1c0c347899298c7213c18a83351db20f4c1ea83d7077e21664c1896310c20e5461487dd0b2e21643fd4b998ace3e7a42cc6c51cbe260c4b1886111ce22944518929124e1be441e89951f3a262c2718a990da6264430486bd151a19043448993121a2622271c85914ea138c065c5390a62026c06548618b5a16e47aa898a90af158459f484f9db22cfa102c35f09823a5c42b8315040a2e641e98331062a213c7568f1f12cd213e1e38c631e521ee42b58f8d12da16e444f8923078e0f541eb83951852397c3ee8597109e2a64430484f8da61a544ba44df9532137c53a420589820d7c74b885706620ccc18a884f04093e1637d8a40909f153c1e989c912f6234c1df8c290b1a3e7c50a82e18aa22812102c4c106be3a5c42b81b586be3a5c199833107a627244bd8f9b078e0f541eb82bd072a30a472f858d0b2e0cc41998957122e23441028a0510c2213c54c8f85036a0b82430c86114ea02c4103c4ff0be108161998957122e234429080ab0a3a2814170844d040e06d41028a99092e13fc53a4f9f81b20c345ec831105960b3428e843f00713e767aa80d90b9e172c18683110ef60b2c35e828b1e1d3e6e2d685b91eaa285242bc46310ae153c7ccc2bd072a3e5e16e8f9581563e4e2908f918b1a30a27c7c0ab1b65215e1e383d310ae24dc49783450f763e1e2b2893f0b723c5242bc3c707a60efc2b78857109a00bc016803111ee23bc079834502ee10dc3dc82990ce6083a426c395057a387c1c88ced161a0f541eb8c290b2e02541b28b0d1c3e165c41d88470b7a21340d78f870469215e2b788569f1b15942b5896e89bf16f452984df0b2e3bdc2f84857872a33b40d782bd05ba0e4458683d507ae30a472f87dd0b2e025441d8837109a215c00e80990ef20d94352c6a504693e2e25385089f13130c2844c6391ee3c7c4714463857a0e546148e5f0b1a165c16e80ab18c6118a7c3c83d0ff5118e7c182bd161a0e4441b8857072a0b740558a9907aa0f5c59f891714ea16f42908525089a281427f8f85015a00fc7be846309213e1600e897b0132024c2b3853514293e0e4ab8b3f1f03157449d4f7f8aa62cda7becced072206bc5484f7b88b6147204ac2bd07220b7441b809510ba045213dc7fd057a0e5413d83609e570ccc517898f11fa1a1c4fe4b958ad23522571ce651451294e2de8f2a89830d7c2608a53136a22a449689b30f9a167c6ef85ad172a167c3f787f315c6377a7bccb4313491bd63f987f10dea2aca7bbc1d71339294e260835f14a628c44a48da29eeb181c3048a2b1ee71bec5164f71878e3d927b7c6090c813db60d0824a9ed7272c7b4c2ef0ffe2c7605e8b1c9ecf02f429a4f65871239627b1c9f707822732792c5691e493d8616582cd11c93c0678089f29ebb3cfc0f8854d0b963c3a79fc1f108ee3c3a79dc081010a0842780c95911a62fca13fc2ef04fe3c040664f2b89be17aa791c931124a33a44a04f1d82ee17b2788c69513d90e461c881b519d9308630b823f0d792fb61c4817b081d294e2608a530f9a1f444cd8a511496167c3f987ef1e220e1c36f832b1e3228f2529c4c11842294c5f64f0f801e002c01c4bed933229341998bec9bc3181c36b8de09e0b181c6f0c6890c812fb63d28687140d294e1af8a5311b625844cd8a4f0b3e0ccc3f987ef1bbe0e1c1378f19147a2fb436f8f1d0769294e2cf8d191e0a294c199832b12b22fcc4f94a539e0a167c3f987ef04de0e1c68c835f1e1e16b46f085850b0201440378a531e3214944a686df1b353c3e782859f0fe60e1c3f7835f0ffe0f1c7878f190dd2167c68c894d17e53c660dc8cec9e1f167c3f987ef04de27cc1da814917521482571c3b316222b8c26985891e321492782c59f1a3224a46ef85ad0ffe0f1c5f989869de70b743d380ab18c7153c2904c218982318c4cc8a51184216b42dc8a170aca33f457980bd1de61a5451d4ef38f763c1415e8dd913ea0d147a089ca98433bcc6108a3a9e0b0c641958f0498431a546104ef39332376477983191e0b0cc44e5897d0ad63ca2779c9991bb227d47828a17175e272c78f897d068a281c01f8c210ce62d0c1df81b91de610c414c82109e0b37647874c6386be318c4b08da29bbf1fcc6ef87ee98c70af41af859f0fe6368c7828c629b47167c3f987ef04de34646f08da30dbe1bcc02f8f1d827e05242c485251e3713c46cd4c638b3e1fcc3f7826f06be01344a083b518c62d0a6d1c59f0fe61fbc1378d191bc2368c0a4805f15c6162478cc09f1d51368e137859f1a321494269845f00be11046d14f05870e15946d987bb01560c5416e4efb8d0e268a66ac9eb168a270226dc69509b52516166877c917f15242a3847508e2177c03b81f68e0f15a477d44c189823c1466a87071462263c51489a9128a22fc5174945931e252446185650f7633f44a28a2d1e0637644f54945862a0af4519894513d60d144e08e9d07a60bbc786c5ad017a2bca4a2ca33078e1ff437d8f0c8e0f33542608f051e361c1c4d588a9125a26cc4d385b3128a26bc7818b95972a26824a2c981128a26c434187a318ab15744d145138a26000a4a2c5b31e4633f2383cf1b19aa13047828f191ec21c1c45f8a3b129a) (ReplayFast.packedGroup 6 0x3bb42ae88b8897717c425d85ec914707cc33844e3827a027c05d4133857a019c1af88a3132e293409984e31229247609e8524922b16cc51185b9142a16b442e897b0632229e2b388a682670f1c09948bf905226e245cc82913c9228e451855d140e15742a785b30b5a0af41af88b9131a318c45348b98b5a0ccc4fd82bd06be229e2cf8d190a3a14842c28581015604f404f812b0882131416e807900d60e1c25986e50fe9228e7768c630f4d22064dc896b1eaa279a43dc7ff078e20a44f5485f87a61a9e6a489c08b3720a44c3458f8dbe1fd21c9c2bd072630c2271cf650265130606c830d0622332c16681f31cde3d7423a8b1a89232934099c82913e5019e1af84c11d2e019c4da8133092226a44d385b30b220d7c74e87ff0b1e26741eb83d5078e268463e89ab123a1f7c2cd83990d4d12464c089a9134e16cc3ff83c707aa0f5c4d8859106be24743ef825b07323bec248833d11f9124649588eb114e26a427184908bc70f5c1ea8a7489bf13fc23484948267019c260835f1d2e26d4099892b11d6229c4d484df0b1a165c2cc85e31d3a1ffc2c7899d077e0f5c1ea83c71e4e26841a28c7d0f7626ac2b2885f0fba1a9e49588eb114e1b4c353485f870e0e5c2198a991bfa29d42c284d902ce17822f1c58d0b5a16e42f285e3134a15945798db30f7602f4055831501f203bc4b248578da62452426c2c31e8120de1e3861c89bf24ac47588a70fbe1f6c59983970732268426f8e9d0ffe163c4ce83d707aa166c353ca9914ea1a3c5ba89ac89bf2ccc4d089a90b72137c4d28b890aca2c0c4ce413380ce26c4260835f1d2e26d44d4898102660cf442b44e3936231544d4413392ca26c449588eb114e22a44d481330b1a165c2cc86a71d3a1ffc3fd899d077e0f5c1ea83c70df226841a18b991ce226942718a99072e1f7436286d30d9e26ac4d786090d7a2a343208689134624344d646a78b5a16e42f189a51eaa3bbc3d3413392ca26c449588eb125a229c45489a90fbe1f6c5998387072e0e644d086a71d3a1ffc4ce83bf07ae0f541a184911ce2036409982cb06191a9e4b285ad0b7226947aa8eef0d4b31543d344df8fbe1f6c1cb839909bd18761c78cc68b8b24b4005800f001a224a26fc9a90b7226942de85bf0d8a24ac47588a70df2137c53a8a990da21b344d589af0d2a1824733877c89bf1be43828701135a26bc307868f09bd166e3688c7d1355137e35d874f17823e2a248ca53108e137c42f84bd1ea504ce06c8343086610c41888185050a3d740fb40678982019c0998ed3185110f62a98a188267019c260843d02660cc41998319092227045178f2712e5124609983310632019c2608491012a26fc7938970892304cc19984c100ce124226dc0d906220c3416582cd117e39ba248cee3185104ce03384c1026610f64c7843b812a2632099c067098204cc21d843d057a0e5416e80ab06be3a5c614858d1b663a8c3ff443d84f628ba21dc35f1d2e0f4c1e389c113d610ec1a287bb0aca3a8c26d8ae288770e5467681ad072228bc78c8a2914360f541eb89471182241c1af891d18521b1425f8595153229d42e288fd0ff619cc0d7cf750c8104ce033835f09823a5c09980951286240c45e88a282b315744fd4021907e21ec0104133826602541e98903128626fc793884d12e104ce04a827b144502562c88c2880cf04cc4cd806706320ccc19889cd149e3c9c4bf40678266266c519856f0982056413d8a4f072a0af416e80ab06be3a5c72f895f123e236461487dd0b1a165c6d98521143215ac4bf80ad1efa14341c8884310da33b40d782bd06c60d8404a80670d4a1de20acc133146613044cd827b149e15bc1ca835f1d2e30a472f87dd0b2e0562010c23514ea13fc23482790a62125430e843b004109e627f8469092108d60af85b714e908162fb86790c4d05662c6895f123e236415e8ced07220b740d78843015621b46d985210a4a28642b5844d12fe28240568f7d0a1a1194102836502b20252102c279046a1a94353843c826715bc1af84c11d2e08144c7883702660ccc1958331145e22044f54133928e230415e839518521f7425f83910b3604cc1b14837878e27ac41b8333066228bc440cf1f12e520de1e389eb128e230413d8a2f1e3e25cc15e839518521f7425f83911c3e166e2cd8837110109ee1ca82bd18521634779420589820d7c74b820504f622e47c187fe9f3b003c0058f9b801a22227c1c3150b72262c6318b21132d318e777833510c2258a45cc7ff0b72262c15e8395185216342f187a7132e384c6d9427b86be3a5c13d831506320ccc19888b90ffd2d364ac88d31eaa2e642e785cb07ce36b2586c00d11d122e62dc885d1f1a1eea42ec9c91f3625ea13dc56f1cbe2bbc000c7ff057a16e40008b0d04f624bc49f85651ed109ee72f82bd04f600bc17788ee800330a42f285e30b7216b445c8001010224fc7aa8af31246045605e80f2800330a42df83950722165c72f82bd04f620dc000885d022a0d8a577cb4d1f061ffc6148c630bc6234457788aa969b3e0c3ff8c290b5a16e42f185e518c622e65a688b91eaa227a631cc290bc609ec3d389169147397c3ff827b8b7a16fc614859707222a6413d8a74840b0d7c2608e9707ae0f4c1ea83c7040a260c4c38c63132e0d1417187bb0aca262c72f88e7124e)) (q (ReplayFast.packedGroup 6 0x19a423c80790ba213bc40b8c970b153f667ec854f0f5e1a3c34d88c700120014003888f0bee22dc3cc86730f0a0ae44448fe311b61f043bc850d0a1e16e43e085f708da2dd43cc889b112a006429c865101863d427f1cfdf0ba2174c03e87191b7e20447f0c3fb1d113f7e0048057157e2e8440987190e2e12cc03e8fdd82d6162a7ecc77b0052009c7ec4fdb868a17027ecc6950c853f5e1cf87e49fab32ac4474fd389e216227e8c0250046061406a81049f9f15946d74fcd86423f2e3ce8ac09a0f059c0c546e38376341a370c6e30dc2017a7e4c05b00b21bda7e2c7991f893f1e2368de297571fc43f78641029a2eaa7e2c46d1f8719fc3284fc1875a0ebc6ea805f09a61fba7dfcda30b3e1fcc3f783ad075e134c02f4fbd824216227ddc39f05b53ee6062897e9f6f0dfc13083849f6b1e141cf832b03723ece3118fb18eea0b6a7d7c3f506f93eb64a4800d001623b2696c60f1a593eae3c283a30da61f727d4c5d50e4a205a7d3c8210e0d3e960b480e29f47184430988e09f43057c53a4f9f85de09f417844658a1a119429b4f9983d60d241164f97815a0b0416e4f95873e0cb43c282d905b602bc0568775057e188c31386d10da6113c5484f93905631f2760c77b1d813e2e006800f006d3e0e384866a9eff152427a8b7c9eeb11746254497810e020424b893a910311344404f6b813a02ea7a9ce130a413d3e15987549e830ccc799c68711f93cae21f845e965b00b40188cef12151bce3798b2c9e2308441068275054139c6199832b13e5019e1af806704f626d44d486011ce220ac4d08f110b5a16cc2dc89a7134a2ccc2c685651b662bcc28e8545013a118c06b80b901f204ac77d858309de2df2788c82b1ccd3bee34787bc9de70cdc41b43998b320e643ef4e7184f626c44d489811e66268a737c20f041a0954150460184f6019c4d988250c01399e46b89a08d4b0cdc0bf84108c0309ec35289b283a718040e9864e9c3f1474673c44118c7131422f4c319de21e92352c27b1362019c35288291de11a9613d89b10d4a26a2577c4e30a490e4e1e38cc684f7019c099899b15de09ec5278393065620ac4fb43939862266c13d8a4f12be247c46c8a3318c627dc7cc856b17ce25fc2dd85b70726165c6144393872629d41e18f6498c709ec4158a4e98630e5415e82dd015630c44cd827b149e0e5415e82dd1412257c48f88d914663e542b58be712fe387c0568c290b2e0e447be4c318a9e3e4a13dc33304f52bbe099806714a220945774b4d88da14e2577c13313363d3c5274ad18aba28221c8c465072104e60be81390bd922060558524819b024c0664861835a2b42427c5670a4106be2cf85208267019c0998001131e2094518882b13d61f341e387fd06560e543ee86c51bb22be451481ad0d2a06ba010c44d09250006000884f02661f3415e8067004220ac4c387ff168616b44c58af3017a217c4b1886113060c5c177485f865a18721eac4c50b110086099800100ce0f1c41589868003213c09987cd00ce217c01085ad0b6616e41ea8aef00020cac18c888095df16cc3e6833100010f561e38ead13d2279c7aa8b4c80431f3401087ff0f9a0f5c1ea83c71d5a22cc49b88f712d615ac1a587bd0d2a1a3c4f68aef13dd00863e687ff06621f3461887fb078e1f3472f8c630f7a153c2b289e7004227921c8c50d0a6100861e388f7126e22cc61485970f9a0e543ee803f07aa0f5c1988e5f07220e4c0104c63878e23dc49b88b30d1e3c444f78c1f0da61c0c3688f3098630e5415e87b31f2d2e367aa893e969b3e442314aef96ea211c1ca8c291cbe1f742cb86d31075294e2b289158d161ef2427c1330f9a0af4033884f1332209c4c383c7122a16b42dc898b1eca258c2b48b9513060c5c7b44915904e235c4c3484f82661f3415e8067104a20ac4fa83c706563d944be88d70b72285c42785691ed5235e1e38bc4917303642b48ce690f70b3416588f890c717d43bc485f826620ac033439386620e4c1c88a9890b3019c4128132909f16b42dc8b95142d118e6d984e30b0910ee6d985e0836b218c2c04133887604cc51781b5109d0b8636b863e836b04cc614843b132e04cc03387d5105a118c18c8a2f066227244bd83150b1a2d3450a82e1087604cc4cb846306320cc451787cd10ba06d43ff4463945e118c4cb484f812a288a21dc13308763cac4c7443b909e0ccc099843b0666318c19a831d1dde0c5461487cd0ffe0f541eb83bf12c622942c68b991316154c42c484f8266213c09984638f9a397c3e6846315dd130634486070dd21902248ca470bf228e2099c2bd026628c44c78a2f066612442d684c112e621ec7518f550ace270442f8547114f02f4177487b92e616b44c7833314620af41af88a7131e297c776459b8596136e30b877c898303b45178e79171912463e6887b00cd04ce3e6806702661ffc1e384910f9a04cc74e80670b36266441689cb1c6e25f41a184c11eaa22e450b44c192fa1f3474e89cb1332235c3ff83bf06be136c4be87cd1d3a272c4ae88d70ff61be43ff83bf06be22e450b80d91732130418685a10af2290c3bd8ec50df6292245cc3331efd21060b680a88b371f3409987ff078e019c420859a89b7136c2ec486382da162226dc56709b521060338133117102c6058884110c522e63e687ff078e) (ReplayFast.packedGroup 6 0x3f8646d87970012001c0028e3711252fb600280070012218c46d88ad11262fb418d8fe11fbf3f3c00b4bed800a001c0048bed11ea209c450856b1fbd3f864588fcb87a60b0c7e54fdf804a008c00283510e0e043c085818501d52fb64588009000e00144498d191851218e4568009000e00145f6901b1fbe23d47f083bf10160f941f683ef00fa22a40028009000e174444185d51176142c3ce84f511621f1c1618787202e402447088631d854026161877905da17d42fe81cf0ce2232a7f0c82317da20427efcbed103a204480d800517da3f7c74788ad203a402446980070012224c18d88a1201e20747f088a516560c54011802707da07f420f8226a03b22b45f6901b000a0024003901f203a23a280fc007000a002444982bb1fbe22ec40e8811077e3f2c78f88a09fbf20747ef501d915a406c5f68007000a002444987830f220aec40e80570efa20442fa83e507da0fbc458807d0baa174445d88830fa6369a80dcbed2021405e18a831d0632234c6fc88a4a023208c407500d819214d25f6c8a90012001c0028fe307de2fb400b85d720192fb60048007000a22b47f18bed202223a403b8023004e405c3398711111e07f433e88a5056a08aa80ccbf51195405e0038009000a404447485291cee40563c1831d0f221ea2809c5d30b0140461f78009000e001441088130b5a175c0b88167118622ec80789191121403e012802306a204125f6cfe317da0fbc806c82310252fb60048007000a174c2eb8beca01715744615009863a22a27f0c31911513a261f2881297db220c28588ba878b0f145f643d78f9a0f5c7104dc9882204d42064d4f86de092a64bc1e707ce0c4202bc009000e001402b88e91fc2325c6e48d4f11ea20a445a90031d121e9a7fdc8f1078e0b244424e898012001c002805711d20cbc4544d4f8faa3a246e48c971fc20024003800500ae23a441690031a9e1e8c18a8ffaa00f091c35e4d198b1a3462744cc97104622d40028007001237247f0805711d2224c73ac32f175236ba6e4cc970012001c002805711d21d943c5878d0f1e236c46580171036208c38888f5116a224c6e488170b9a39d46794dc9800a0024003805711d21e3c00b878d11961e44478878b11b6202c1fd83fd060a153423b807c992f0024003800500ae23a464b8e891b921e2c3c888db11e20bdc4084dc9992e0c547f08009000e001402b88e90ef61e943398dc9118e401634088de9d13325c18a8009000e001402b88e90052009480288db0f163a246a74d3b8f9a34ea802cc97062a3f840048007000a015c474877b0052009c388888f0f1a401c3229004a00f002400280070e22223c02b88e90f1a3f843bd872b1b92401646386750f52400e01480251d113f860048007000a015c474877b0052009c3bf878111ea231c37486449d13153c2914d4f8012001c002805711d21dec3d387ad0f0219cc6e488c6992f001c00480051126325c46d8e8911f23fec02b88e90f1636bc2a78d4e9d130024003800500ae23a43c58daf0a9e3ff264bd0031d123f848018c97116a0014004800700ae23a44498717101e17544618ae91175400e01280050012001c6d7854f00ae23a444987830046204440987110e321c5c461888f00fa1e340b38171020a224419a883111f23fec57d4ff98046009c7fc4ffb8012001c002805711d21dec01180270ce6372446386831ff540063c18ba69fff05cc0b683809fc301f46df8fe09d130fe41fe8e889ffb0cbc5a34851864621427fdc8a51ff30ad41184ff788f615327f1c7191fc53fd63348ff38cda1c540fa4f698f2e3da27f8c1d70f36193a7f5c3530f753fa603c847a9fbf20442eb85d507da01f202bcfcf00ad3f561cf82dc9a030e7c65a40578052009402b852290b3043c08581630315015e2a78d0111b622ec4618005000e002402b88f51fbe34642cf856b110622dc28588591faa1f2c34787951fbe1dec68fcbb90cd1216645d80050012001c68c805711ea167c441850b1a02236c448879511863f7c3bd8023004e11f468f82c9112622c43478dc91f32231c3c488589a3f2a7c4564d019176340416488ad1a320014003800900ae23d44618fdf0b3e36bc2b588830a9e347c4484d01800a001c004805711ea20647f588110e2234027ecc77b05f21ed43364d01800a001c004805711ea22ec7ec88c31fbe223c68085d31fd1340645d8009000a001c68c805711ea3f6440c8feb102213e46804fef87823f2a7f5c8bb1a320014003800900ae23d47ec88c31fbe20340b98c971fd6223c6808009000e00142e88fe89fd705cc3bd8feb00f613d41ff8fed860619c27f5c77b001201f414884790ce13f66547871111863f7c0048007000a223c7ec8fe99106142c6d7854f195622da7f1c71700f93f7e0048007000a16b42dc85af11b63f644414c9787ca0fac74440579a32230c45d805300ae1f542d58c970b5a16e446d8fd9903e3f7a64bc8bb118634642c6805300ae1f542d58daf00120014003856b11223f6445b854f192e223c2368fe30ede32aa7f1c7991fc63b744564fe38012001c0028fe29fcf19dc2fb8a7b88da29ea7f1cfdb112633cc45a4c979176325c46d8fe31fcb1be46bb4fe391761dec0298009000e00143358669039e11e403c84f509de162c09582c91126382c4564c978ef6014c00480050e22))) (q (q (ReplayFast.packedGroup 6 0x114c13a8a9aa09705a4072405580ae0094465840b00aa00a446380530012001c002904b114b2294474504b8052231c0048007000a008c4448bf71f69015601488c70002002400380050d8a1b1c47087090c1e015480dc69116c90156307870900020154004835d1f9e1a3c696866b03e60adc6ed5005800a00240038029118e000402b80531b5f23e41a283411a3323a444488b58d061eb2452d0050f59009602b8029118e00040048007000a00941a48d1890ef173c2a340259186229445d87990052231c0048007000a222433c8daf116a406c44981b9116e11b443b88f5004a220c824c50b0b5e14c243bc009000a001c0008057069622444498029118e226c44a80191f290f7643b83dca08b163467948a5914a3f3c469503f8f12376280dc029118e002400380051a3136be01488c700ae00040048007000a0d1468ccc6511d1236e07083128b830e9405782d880af014c0048007000a170433980570f5a23a2458c4330e9610ba13dc50b2089015e2e08d190052231c00080570012001c00288930f123f3c6d788bb203640fc8248b67061a22c41f5827b0f2a236a824c007000a039403b868f03ed40fe0008057000a0c2c18783e901c9170668c903f0b82234a102c029118e06e40048007000a189431382050d8a17d42fc88cb11c21c24696866b08c2073c247820909fa0a643a945fb889e17ec3135047839e08b2822c5c30a69410633987ac9a3322d4820904511b6002400280071b5e22447e788bb118616e40bf8d190bd941160048005000e41047e788bb112622d4461904511ea206401287b91106142c2d788b719561a3c4655045800200a44638009000e00141cf8d191852313c44288e1103e1c2c821c3f510212cd63e58b34a0830024002800711d240fe0298029118e22dc7e8c6810f5922960148c65118d014e0048007000a3f44474889300a60cbc45a40538012001c0028fd111d200a4463805318ca223a029c3150012001c0028fd111d2224c19988a5207e0cd44508029118e1e0400080571bde0fac0294fd1862a0024003800511263f446d7c56b1b5d3f464488331065a229480d88f880a7236c00083df11621f344618007000a0024449805304f53e6641087b8919f207c3dc40278b5a204a011c0010046009c03ec6931f31014e0008fd100ae014c0048007000a0efc1f583df07ce236c095807d0ffe2d0c3fe85b3002e220c06c8b31061e233c0f586fb111d40fe00080570f1a1e2c46588db07d637ba81ec58102ab13e435d415382a605543ff503b8612153281cc3950fb940b619787a49ceb205c398881298fb0d0c06c8b66805300a40138e7511a631f437487eca02f1e4c033500b852207da7fcc009000e00142a78ff9007e237a7fcc0f302fe230a63ecc7d11b60014003800911ea39d44698893000200a40138f930fda22d47f1c6c51cb931f60008e7511a601540148027103e31f434a87b917ea0d2481683fb07fa0adc03e8fe31c8e2afa73ac8b70012001c0028e751112405c7fc900b0f5940de0e78312a05b000402b80071022204c7f1871902e207dc1895029977a224a804c82320113fe619988a89ceb002400380051cea23e400083410d2e3fe2804c3eb102139d600380050012224c3c19009111e1e3473a419584fa40a20c8c19503220b6a814c2750819402601480272011000600088a8915b20945ac42558ad6041a11ac39b05b609542064001915a40b445d879d046a228400088b5062e002400380051b5e153c2b59028a05b08d481688a0a06b1f2c2d98b96a067159c29150318d2219aa817c247070940b62b38daea05713843265029968e23a2813c2bb062e229a812c295080d408e12383f707093f7e12683828b8f171c2348530985f0c5c1e08c2e90c71a4c3de4235846a230a2dbc7c519e508d60048007000a08d447488ad0f2238da11ac8ad000222d47ef83cb07920014003800910c623d41cf878711860c5c6d78fcf0a9e22ec11a88b688cb16dc1034235818a1e7415d889b112a00647cb82db05e211940c88833046a29d42348edc9fbf000445a8005000e002443188f5073e230c0bf88ad062e103a431c0050012001c4318fdea03b0a3c1c24863918622b40048007000a1e742aa80c5004a34dc44140998d360d52000c00111a622b443188db000e001400488931b5e15ac448831b1186159445d88b70a9e0aec80e888917ee00fc2dc80c50f2e226c44a801901e22f4c1788f9f09be14d4232809903a229da611c1770532308a810c1d71c15407e3c387dca03b0d3c80dc69b1ff1000600088a8a01f07d43384001915a218c46d8001201d406637f8846a02f00a40139018a01f002400380051112405c4638029004e403c80cc6730cfa406280bc683201f0c743c187970f493f863cb83db05de05743ff4bed851609325e9c79707b603041774ba98a9e2cfa000c00110c6236c45688c30012001c0028ba90aba237a5d4c31d0f2e2cfa000c8ad10c6236c3cb8009000e001447a8001112238dc4614025805200942cf852480030d3400083ab0046001c01382b51ff22ea4113869107c207f25d4c82917a50006456886311622fb47f088a10012001c00288e9000e00140048893063a1e0c46d83d305861e5c0128023118600041a682ef017a2ea40854fe18012001c00288e91fc2230a804c68d17e9) (ReplayFast.packedGroup 6 0x30e43ab881f12c2315e37d8d7698732bdc4a686070c121a5461c86c512aa35544ae87c300da01ac03787290e5a315c83089389873023c046806d00de1d4c3ac881f0e512bde83887ab0ef617d4036806b00de014430d8c3919a225442b29073128224f40558ea508da185c30a8879013a17143c48fa719221ed434d8929201606e457b89309f4f01bc036806b00a21eac838861b20e63a942e28cd1127a15944a08c3920ed32463cc808f011a32443a94cd18c3641c43d580510c1e3a948394c3999a219cc30d90710c1e184c61c866319163e9c4944c39811e02340278051197a30e283bc95108da185c027861b03961e6483885f50d8a307c4948ecd20eb073c3285073a0d21492838c7ab00a21474221907108bd0ee63c283b8a0e31eac28e84430a4201b4035806f00a2181c304860d12a211ec2598879127a027c05a809d0b1224942a48f091282142c82885af129141be3948752a0db0f34401506b82521622687c08f011a1b143638d0ea0d3110c22f4c27811a022c61350678886331a7d3c04f03963b32682c67b0f51315e49689511a2224c483387d5011a022c027804d057641a44a08fa7124a0c6c8358c571a0a337e21b83e50775315e49e8fa7124a344449890670f3617d41a789290cfe315c688893106360aec66f506b9a2224c43cd8cdf102541a64a88d111262419c78f8e0b1249419e0468089039e075c494834f0d3608ba67bc2bb057a33dc498505f9c1a07d267dc52905ca33ec045808900d6417a67dc06d00d601bc18a85c50f0633ea832c08d011207ac1a3822ea0c701b4035806f20c329f42e2505f821e043404e80ea90d3079411541dd80d221a40ee505d856a1d4282dc69b06921ee2631ca6f18c5402e187900b061941663c98d7aa0af09243604ab18c2e1aa41368ab11831415616782d111e1414e1d48121029d3b563bd837d070a04fc76a50518ab232aa827c5650a39144e26a814d00bd14462888512a09b0eb43f850058fe61fbc1d78b6ca0073c0c3134ffb8d223fe60f4866a98a71e143688c5290af1e1442b41358a0217ac2f684ff026a2a6a7e9c5d71f9f0fbc4094fc18e4e0fb44084fbf90422caa7d8c931001a002c00788f09f43182c30688f09f1720a415a87589ebb1a440fa4f3f9fa61612787c925001a003c005889099670aec3ce878919650bb615d831705d93c0e3af8fb09b7728446dd89d29dbf013c02683eb07ea0ed2766c08d011208ac3da8226800300047df4ec780023f02762c0011f151bce00086f28dc300043704eb980023c0a5d5c0011755377e0008dde8deb000437a4b9980022e6275bc0011e7d3a6e0008f0e9cdb00047ae4e6180023b326e6c0011b9938f60008ec69c63000476f4073800201ca6f8c0011d3537560008ec49b5f00047304071800201c201bc001006d01d600080748073000401c4d6980023ada01dc0010075353e0008e6c922300044884d19800237525bcc00116f130660008df097ef00047184bf3800230625b6c00116d92c960008b24962300045884af180022fca559c00115652ade0008af080bf000402f4aa780022a9a372c0010dc92a460008ab6916f05340a0838091532a4445b87f31152209447448a980022fdc01c803b0ef622a4336888f111a34642a78c64916f2a4445b8bf710f2353a454cd1917ee2a4445b88a90ad61ebc66387f30a4a052405d4d4f8dde364c22f8524915323a433988a91a332fdc54888b70a3a331e269845e982f142c6b44bf78dd222da454c54f11512f663e58e3c9523000445b8879182d22ee00088ba91a71f2c2d988009197131425848c384c2353a45dc5651d6d22de0008071006e00ec03a8879164a23e447688b70fde1fd45528825070e239447488bb1186232c2f08bd911220cec66348cb8b0a2b84463c13f0255230e0008879164a23e447288bb0f1623b46b6888291770f347fd48b7800223b443c8b2511f201c401b803b00ea167c45b8c19155620942ef88e90a9a005c5748892916f000403a859f110621e46ea88ed164a23e4038803700760eb444287d3116e23942ef83c70a9a2d0c00b48b7800201d42d3859f09621dec43c8dd504c21b0447083ad05a6221444987eb0b1a23b459288f9006e00ec45b854d1d6e2f642d6854f1942224245bc00111061f4c47682b9002e3ae42858add194a0bdc44785fd0f321de4574878911d22e7c44648ad84a209c2454c7ad062a22a43d18783112522a6000877b007200dc01d87910f161e343c788f111ca223c00b83110ce22296406854c9143097c125489b828610d244ac1470311137618e8bb4840b13747d041b78c1e1c6c33841b18b7217aa02bc1b703622a42029c001007200dc15c82bb057a23c4675888480530fac00cc3410621002606280ee800f038418640058d361efa000d0030052231c0008009000e00140298057003222841a583471a310156307871f200d006600c88a8804b1c6c40840238fba1db4311401980ae014c01488c70002002400380051b5e00a446380190376001400480070f120094465805307360b6c3b587a711a6008c44488c3053a2bd200cc0050012001c01488c701da00944658053200a015447a88a5118605fc01488c70012001c0028023111206e47e788bb0f12226c44a80190d1e22b47fc88b717ee030c01f8beb040a137c1068211015e)) (q (ReplayFast.packedGroup 6 0x134028825b187614844158c588b071f04702425b818224e441585651282096c49e80c112722cac4948685185a023c046868f0e121d5a12dc7ab018224e430d86f700a225442fb825b18ce160c009845f20fa14922c1c56b169a01ac07289510f26250449287f900de17843d5808d011601b4027804d00a2171405d852508be005422081cb19120d145b38437126a04ac67b87cd0b061de42858f0899132544036893103fa382c7668ca298d73b744984c678c36030449c825b0f5601340288c3b0a42316678f80ba9877004c6894b4d8f5601340288db3209e1c1c22f8861802602ea12dc0c1105624e2060c25b018221844a08ce90f5601346d980bb0dee2512430c861127a096c61d86f90182023c0468c6b12a217dc644867712ba1a6c3c28c670ea606b4842486184b624f44a48b4d124a05fc3ca8529018230ec62c87ab0df2102c3fc892910c20cdc01f868521122544236888181ea220424950898f561bdc047808d00da01ac037868f0eae19a423c843f002634d4072851d080a1ecc1864b4d8182096c1a58b4d12a2322e2b58efa969b030412d834b0f2a25242dc8c59011602242b5810d127a02f45a64c59929231642a8893c98b30b944a48f230abe24f212dc9590f021e2c62c8c8b12a1095e12b825b0825322e33a88dc98b325643c5878118761be40608c5911b9321e6648948840f16f41034c598dee19cc3418c589877030461d86730c36013c64389591916254433c89290692319c65ed0890395322e643895918d6322c4944c3b81820b9420587f900da01ac61d878b0f261e544ac89511e46423c8468cbd0809424605580f4a11f2524036806b00de0b2449a8f710b8942364a480c105ca3c8c49e855f18d624a401f833702fe045401f806d00d601bc18985c5039e33ba6bec5f70c9d35be37b877c987730ec0604cbd8dee34d261dc6f71a7635f25d3c9590f0223764a487a50f46153c2a98c3a90c301b4035806f059224d42e2878900cd0306498879710c224a418f88dd197a25440608ba6997b1e5c2fb867915c9030646e80c112621e5c1e68cbd0e1235ec4aa4c89904a35ba46ec8dd12a2030437c8cbd191142163628622991324c43cb886112520c7c5d3c95915831e045d348dd92621e5c060886112520c7c6b7882515810306498886112520c7c1e6840b0ff2023c046895d0f82423484287530eaa19cc41687af0d1e1ec44a8893d0bee075c64487030e0a1e5c1e688dd0116022403f889917460bcc32882c5058e02f4233810d00062494060884a99131a3c6448950a11b42344ae4ac195822562846c6c52117397449650858f2e358a430c931210a256434d892d0f2e0f344305089811a02241188199045d421e118822f0332072a842c9310f2e420e1918ac0a103111423d4ac18f02321c3d248618f5602340448789062e0aec1768ac1039e250411588611b652b060468089062e0aec1768ac1039e24941a9822ea0ff1a4c0fe8226a0fb02843be507b8f2e2b026c4c6f708b6362283cc77f0f4541de1cf82bb05b92cde19d8b36971f023c0468b8ea0e71e2c046808900da01ac03787a3167e19cc33d868712a224a46078931063a1712838c7c10ffd3bf61868efd06212ce61fa8b389977023c0468711197541be34587b8a0c306841c24d2786420aec6934fa7868237ba6ccc2cf10f135fe3e3838f0fb9355e1d0840c9a4f0f345604c9f895e1602533c68d14cd32460d682d898b32d944944c3b8646327c19d8d7f12813096223847a95ef0c4c10e830c8def014461d90690dee257461d8d810a4a253428e8c2515ee25642a78d2698772bdc4ac8c3b0f0624b261dcaf712b2181c4a8878d187619cc62c4c3b95ee256430389510f1a30ec62cc7a30a9e31646cc4c3b8c0e182437b895d15ee2564047808d00da01bc60486e920dd1bde37b8c910c92181c61d4d1782520e0a62ccd17152d1bde37b8d990dee2bdc4ac877f00a214748348af712b2181c4a8878d16df35943d146f78dee182c306887916de25046ab8925016a31642924cf58116022418a810501a233d44984d5795ee25646ab83351259355e37b8af712b2181c4a8878d1751316657b89590c0e25443c685f5127a19ec236864d0df23e9a5b7c06f16de1bdc3058af712b2181c4a8878d0c1a21e42a7877f18b224943d3860b0c1a21e43038af712b201bc194893101be3fda37bc54f15ee25644a686f71a4f183c6ab4c5981a63fda37bc7d50dee253457b89590efe17d44aa8c5919251bde4a68af712b2023c0468089009e19cc33a868312a224a430986f70ea6198c0e5822a99a31dec1a0830c96df2bdc4ac893d16de19ec3408d2696df24f45b78cd112c13e9e047808d00a241a431786330ea5366649e8af712b201442b189250a3a148405a844320d2183443c4cd195ee25643c5877f0f4615744a44b6f8faa2dbc37b8c9192a2324449e46f7809e014430786070ded324657b89590cf61dfc4a4855d1ab130e605a856c96df2bdc4ac877f187224f45b789491922254430786071b322552648caf712b21574339877f1ab12dbe49e8c390ce62bdc4ac877f19222dbc4a04a8b9516147243ec87d0a053246036806b00de17347848591129131a62ab8caa9873023c0468753100e1d6257bc94920e231a457b894d0c0e182434a8d5512ba25544a8808f011a) (ReplayFast.packedGroup 6 0x17143c3895512b22d344a08b73188e1df45d885230ada4194169871119fe203a5d8c04f129a1a3402680bb0a2e419467d893096e72564037806d00d6013c4a685c50dee1a3432181ad0a3a14942b680ab20ca24c415d831d05bd2d360268cb90a3a14942b380ba92ab1eac8278954960f2bac1d0804f129a1a3437b806f160e11e43888668960f0e8443488790dee14a454b8b4d160e25625a6d07d1b652c1e1d08aeb160e07ac498893d129215746c14b07809e253434686f7176121a6027894d0d1a023404481c110d129ae23c8a6a95d725843e0806d00d601bc2e28aeb152624d2575c04f129a25846b7806f00da01ac2e28aeb08b6004c583837106ee01bc036806b0b8a1e1c1d0808d0116013472e8d1d127216342178525069a02ea583c04f129a25846b7806f00da01ac2e28aeb08b6004c3c38949009a34742c685910a3a149478480bb0b0a159c6584aeb95d624d41688d9895d71f04549c78720712556027894d00de1eac4aa852508b621e423c8aea92ab01344aa856b01752556027894d009a24541a980ba925315ac1a987bc91331dfc3ed43a192520e8444c8d8b12b1226649483a115262544339804f129a2dcc5a6895512c21f0c58389311f2624e444c894912521bdc037854f0ad615944928941066e05fc3ca85b9176a11e468f4bb59252013c4a6893d124a00fc3d5845b21221492583c3a10ce624a45498951009e25345a6896105ca2ed45b989550f86023c0468b070df21d5c4158d02976b1eac4a485ad0b7225046d985650f7a34245794b0792520e845498951009e25345a689610f2e2dcc4aa87c30ff52a4e33f893c874324a41d08959152625443c6892d0efe3c82549c04f129a1bdc5498d6f160e0b2c22d86891e992e9e1648b9095270e844ac877f125224c43c883270f4922060d181f4874324a45d38565128222044a883a108c2013c4a6868b0dee19a437c8949169a35dc4b043a192522e9c44089510aca25044a4893d074224942af803f169a25842dc879509261134635804f129a2d344b08941074224944a48f9312723f9419b86f7009e25343458643035a24f401f8bd70cd52206027894d127a15944a0846d0f32023c0468695110224e44158f930eae24c437c8a92910324f41d089250f56252419b817f08da157c01f8880974f013c4a686951133013c4a6808f011a01b40378d9f113224e44158b010eb21d5c36b87289133422c4b043a1809e2534036806b00de15ac2e286951b3e258412d8e5d1271096e4158f2c80ff208478f404f809e35ba028c3531bf1013e0288961113201fc49283a11032013c78f8938809f0e8444c87ab00a2258440c87f30fde1b14037806d00d6171412d861b009e013420583b5059e072c5da8929183e2d344a843a1913201444b0881f12ba226403f892500a225841d08ba712720d446334ba780de01b403585c504b624c415c8c7f0c36013c18b839f174e24d416781cb176a32d44944bb5913201fc492808d011201b41a9907f04612e9e63f8d7e84b7226463f807f124a01444b0861b011a02240278d1106960b2c49c81cb174e0c1c113825b12512e9e44c807f124a022c044856b0219226602889611132208c49c8c7f12b22ed45d388dc97f3092435e4ba7974e01444b08899104624e45da89590f1a2544643869118dd2e9e02889611132208c49c8bb512b201fc4928ba70f221e34498895120ca321c6374ba780a2258444c882312722e9c5dac89912b201fc492805112c219cc33a868312a224a48328823126224e43c89082913325640288961113219cc6048bf89133256444c8bb498df2f6c4944bb592ba0e845da893918fe23743b29062976b01444b0806f00da01ac2e28bbf18fe01fc4928c6706862ed2633c08d0116013c0268cdf087130b60f1830a976b2ed44984bdd878231ba44cc959129222644a8805112c224f42ae8711102236043f9806d00d601bc2e28edf177e2f744984899929233243c68c7f0f450e860288d0f12c101fe1d089510bee01444b08949185a25743c2807f191225743c2805112c2343c63c8bf880ff30b44ae878507422544076805112c201b4035806f00fe24e44118bf90ce617140dc89290d36256473c8d5880ff30b44ae8785129205fc03f806d00d622640378c670b8a06e40dd832d073e3f5c2cb8599153221c46564c67874225440288961185a2574687881f12b21e344a485610c3e319a656c40f082609dc0c04ca38e16208c64cc3e51021322640f89590ac2316a616c3a112a217dc02889610c36360464c881b0fde1b1449e867718fe18842268c2c98e316bc8284bf980a2258430d808f011a1d5c3858bf898cf1e143d14c5d8ac231921d0c3a1127931660628c3b85760bc2616c51d1d4a14921d0cc2d00a225845a689591876208c49c833b19a5008e1d08c37004530ee0288961169a256438889490abe023c04687570d2224a419e808d011e01444b087110eae1a4449487550d8a2d344ac8781185a30ec62e8622987701444b08b4d12b21e043b387a8985b01444b0868112b22d3640f8cba84b701b4035806f059217146ec893481830fac603405180de01b403585c500a225643c589490f0238dc49280c10f461e942a78553195a2502060c05112b2030449c861b009e19cc3418929069a32f4638405198fe1eac06089390c36))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac23a8a44a0ff01342d0859d00bd41f60a38520992717e4649507384d6072a79ec04d1e79419e1a38f429f2f0cb47cb50658c26184447450638c1618344744b0d809a003c58650598f0e02b416e4dad809a17442e98daca0af204463f8312a097134c26a8524a0731e1c09950018c22184c4444ffd8ef62b5430588889f3b0134408880f16c605cc1fd8f9c9ff7013437286bc9f3701340078f9a990f0134187866d190e19aa7f2c58b161616047ebc1411a053f0e04e80e29c6705cc7194fb38cf217dc661c78919853ebe2a88caa9f4b16742c44fa38ede16e454f4f759eda29443e28a269edb1f043e58a249ebf1b0435d828f04953d46026800d0016003c4424f238d763c8c35f4f3d8082089a796c04d0e16375435f88111e47185c146824a9ddb075c7e14005869e20ac00248418ef605c44204ee989de11142584edf802a12ac1264edd8d2619aa766c0df06253b260e08eca9d87004c0724ea58e4e205a681c1691a053a76344866a9d371bec4d74e81816a034c0844e4186522672432ce411365211642288649bf31e445394dd987fa0fec2e24d9d81ba01c252eca5d0ead36662c68d1c9b2f139c7c44d8b80ce267a6c4c7c1172d361e12e82b6980f079c6034d858b1a2dba6c1c1f30cd536061e988049adf11b437d8b6a9563013425784a7024204a402f8ab100e535963e08b809ab31f043fd4d5588da2daa6a9c99f0586267268fc4c70965344e4ec81b91309344618b832b1305343e0b783fe9a13162c2c081410255340e051812a99ff01344098c87101d33ee4d0899d12ca267c67bc32119eb0f0430e4ce9809a002c7624cdf851a1b0a66dc24306f933260f3830a997b05241de4cbb86920e140d081f699731f4c6594cb58fa61de2658c3fb192d326e2ea8721101d325e391881099130134006800f001623d2643c16f15b131fe149808f809a023a63cc04d0bae3b84006800b1f6200e401b831280af07fc02b4c758f26319a1dcc69f07712ed618d8bb48dc71b2c3714b738f262dca639c2cd1d0131be026813d00bd015e3fc8066803f007c02b4c6b8f1e2cfa099c7f90265319e3e48d4a988f15846504c3f80623d42613c7891f65302619990008163020c0584c0191923d7a5fdc35f1dd12efe3c587fa97471e5c5d14bb58f3a3672232c55108c9171e3ca85c689bb1e0c26e43998f8e0e625d8c6eb1ee91b8e3c486e289bf154426f42798aa209e25d4c4f91d852e3e3ce8edc96e717f463a48578cf2215a5b7c7851b2d2d3637d905896971c547fd4b358f2a2cd213dc79504f508160438204960f184c7644aff8f9a3a7257ec61720ad2a5e1a08c9694db0b247d749618c163cf24aec28b1ed925662779080929b18cc83348c3834e230a450c19b114125260518fa49283183c7d1493d809a0034005800f111d24e61958e64926b0e7c3b5875b180124c6026800d0016003c47c492d8146412a46ec04d0016003c0068d4e8def265c0f58a408c0302d405443a1809a29b2047c00d1d3502361e98b50809b013449e406b8f0e0e7c027404d91ba0132027c31719b50136035895d07422564026892d103e25843e0808d011e013c4a686950ea61be430089390dee34ec3fe8935079a34d449848dd87422564026892d103e258437b860112721e543cb89311e46423c3be43a180d60134300808f011a1e7c1d08673152e20b43ac43a191ba25043008939129215741d048dd80d625743cf89490c020134047808d11ba25844168fe50ea923763c7806b12ba1dfc300893911ba2a5e026808f011a19cc33d8bfb0ea501ae026806b12c23604552406f879a01b60eb82ec80d7013c4a68d5512b21e2c4a4860112721574036806b00de3ff42e24a93859e1df20bdc17b187d1806300804d10561804496c04f129a023c0468d528c03180449647298b6616442f5460192b21e0c549895d152e25843c5804d12ba013c4a6808f011a01b403788290eaa1d6434b86890c021ca449a83ab15fd2a5e4a4855d15fa326c3d64a9392b225242ae8a9310462e3c5df87ac952725244ac87830aba41cc4b049558f061712492c7831dd921e616483f5061521a606c83431df91eae00880ba809b013c4a686c50dd201344ae43a198e61eb2045c7c1173902263e38a92809b013c4a6808b12b21eac02683a110d2149422d8955124a01bc036806b0b8a1a6437b808d01121df46c4893106362a5c43c81fd05a208ac49a8aeb835a2be254bc04f129a023404481c1034608aa026c08b12b20e844aa86f7009a41f405d4955809e25344a8c6991251022e4348951129201b4035806f0f1a17140458e3712491f962de8b74811725541d0804f129a2a5c0e08879016a33d43f2804f129a25541d08a97038221e443480b519ea25443c6808b01122ea40874a9780de01b403585c512aa21a44a88949074202340448a97016a21e4575822703c624f4498855d063a2d2a575c78d0efe0c546c24a9787422a5c18a87e5868e24c4037806d00d617143f28d870a412a5e43489510f1a1dfc1d0808d0116022408782310a9e2f0a4aac86912a21e343bf804f129a116c4aa85291aca2a5c54547e58b1a1dfc3ea8d1d1fae30a43f28961127224d41c38cff184d25564a489410aa621a44a8878d0efe2dba434c3a1009e25343ea86f700da01ac037868d15d621a4583801308b6) (q (ReplayFast.packedGroup 6 0x220c03885ad0ace3c3c4548fad21ca3222889c1eb0a821e3c4d291130ef60b34165889308ea19c43938ebb2199444e2a0878f134a07ac3be88db0c261844538889307f643b488285d71939443600784712199442e7b28976a2130b341fd81e71d99433e3bd8fd0a0830ff4818c0d506213f4638890309ec312bc35d4f3788ea00ea75dc0e1219d327688285d5001529c646d83131d9a433c86b9121006d236e1fe88da8a831e2c4da878d148a1e3c50c8c9d13ee0cbc2a08a7101b2038406f897f21ae3cdc0e781f303d607c475b808f133623942a284f91d1a3aec3398a09007e445a79bc78b141229c43c5878d148a1e3c50c80df21ae03644bf80e1136a32744fb879f0ac63cdc7e8847708ea33a47b0830b16960d727e8c78b0f1e28643c68a45136a32744fb8a7101be435c19791089e6f037c86b832f060a0bfc8208c8694e31e3c3c58a190a82151c3c68a450a9211d47b08fd1062605cc23b89b5193a27dc1978f3714e2239287fc3470086041a79bc613001a0fc414689e31e6e06aa538c3bf0ed61d6c3b2800b07e2278c1c482dd14e20d8a7e8c78b0f1a291450489b5193a27dc19781eb133628cc6e7c687111515063c589b5193a27dc197854f1412442c3c5878d148a1e3c50c8fd108ea3d8429e8541136a32744fb81eb108a0c4c1a383bf12fe373c4f18f651465373e23b8dcf07e20fcc8734fd18f1628243c590ff147a153c4da8c9d13ee0cbc7e85101a21e444a87fc78b0a9e26d464e89f7065e1e345228a6713362ecc5044a678c0e299a87ec68d0cd932763c5878d148a1e3c50c8c9d21fe07cc0f581f12202443488f8bc1011e03842a4854d0a9e05b487e8f4d08b6146405488e4a1fb1e2c4da899b066643f288fc78b0f1a291487f81eb133632743c78a190ce6282488f854f0ac6152406c897ea23f1e2c89189b4a21b1e2c4da878d148a43fc0f5899b066607c464e878f1432184430388e51da2037c5db51018f161e3452290ff03d632743c78a19060e15242a7878b133644343c59125136943fe64e878b136a1e34522878f143243fc3bd82cb0cda19c433986910e261c544cd9111066603845dbcbb70a9143fe64e878b0f1a29143c78a1919a63e9c880911107ce1c5488f90ff062544063c5878d148a32743c78a1922020d0c4bf83150e26449c3374fa78c2619c438987150019334e07083e9062532763c589b50f1a29143c78a1908ea3d8450491031f4e266c1998687193a44041a18cd2a20711dc1f483e7220532763c5878d148a1e3c50c8a090d0e26d419984751ec207cc75b8c9d19a7334c4bf5127941219cc66951259336448e19987aca24311d4338511f859a07cc1f38ecca23b0d04422511b87be0dfa880c30f061603841f3910108ee33a288cc03f01e1445e22d8cef147944561438754a20f19cc883897ea22705cc27c82952223002c00788e4a21f13e40b98295001944363438a08a2172ecc4cd5109a08219b2883ccd31411441606f854ca2070034876510181be0c2487d90ffa1ae19c287eced10f5943ee389871519d143e63ab874f04d20ada87bc5d701c2199c2a650f58e22205a879c68719a543c63888823102943be2578f5ea1db11d423b800b007543ae0f88613001a1c9472750e9801e002c0068016a1cf421446e86590a9943962c88c46a1c707cc75b854ca1c319cc3438bc113f1033e04980cea1bf1c5c63f50dda192436e38c87171d8943663908816a1af184c3088036a1ab13a423c50d38ada1482868c1f307f60c2a867c7250e4e33a2866cee10a99432e1c78362a1930fd440b50c78e1e0aac3a946618cc21522862cdfd070140663809018a1870d0c5b350c18d223e2a85fc3ef102142f66df88110e2e33a2422c1eb061d08d63a5873d04e1077e6d9904f0292134c02f41bd8b0a160409084a700bd06561cf8195081a1e1c16d82350402077c42281bca1772d4c4ae50b98aca1512717c3ad1c5d42de1a487bca16b1e343c889c4a16742cc4b5832312cd42ce19d8329137142c63e887cf13a942be1fd8ea4a15b209c75c4245848a0032855c727102142a63c98132a14f297c3d650a587520e9c02f50a38fea42861d7909f875a017a84ed09917e6426e1d68d18a133206c8024f498cd63d24336509787be0c2a162c31f058a07445d15095825a017c0b583ad212708f41be50918f0a1e1c4d5508f8e1a1c3c005508da11a185430b8888a11b1aec360828f0e1a3e6a845c56f1cfa2c22844d089132219f451a50898cea1a0c4c9451394761a0c4cc404d809a144a802c04d2009000602680009d8f01347634ec5809a3b12379c04d0de51b8602686e09d73013475c4bab809a2eaa6efc04d1bbd1bd602686f49b4701346d14eb7809a3ada736c04d1cd939860268e609b9b01346e64e3d809a38f2718c04d1c6137560268dd4801b0134006400b809a002a007c04d001d3b860268ee0922301344884d19809a34625bcc04d16f1373e0268dce9833013460c4bf7809a2fda6c9c04d1b252426026890897e701345f94b6d809a2db2592c04d1649300e0268c02962301345884af1809a2bc2559c04d156511560268454956f013455b4041809a010256cc04d15b1017e026805e954f013455346e5809a1b92548c04d15212dde3c68b76a10b0134047800b001e003401d866ea1071b6435f50818f36) (ReplayFast.packedGroup 6 0x291a8b0ca370df628d28a4c01522922a128afcef10f5931a65038c69142d457650b8a311366456e57489f4a2b3293c51e80291a15455e15b9155905a1d528a9c015229216027d9ca3b148626647d989b2a2a3294450b85b9146145068a08a0ea29f28ac2dc8a1083f707ec0d54de58f2637926d2cda5146e17f451a514d8f821f0c525514b8f3237928a4c49f08bd451e51d89b3133245160148c08a28728542dc8a2e887b28cc21e8a4ea28316e4514513f8c262a4a89ed13d0f3a1e6c508513d937a1e644e2513b9d7a27244bd8bb5142944e601489c90f3a285289bc315063a0c3c7d8513580be129c6ea513382de05a41c251318522101a897c169014603aa896c05b00ba0eea895c78700cd44a60dc832b0419449e01486751af9341601483351a09449630385490a8e448e27a8c2482bb05e42f6815d01e5445e0ea86fd0c9d44460069110a21b0ad4348822ea2132acc1d885a5113a0f7c0938431086a0d0c0c450fd9e7e366c2c44e138f06384c29250eb8b3e1bd43f786df0de604fc0a490e59e7e16246cd8524a1c31d543a7828304ba1a5c15b50b58e36205a76ac60703ca43f26f3c6070cd219c434681f496af3bbc3d64a59a1661eb23c8c5450a8e11dc06b8ce88f17034c2a640dd8c0e1a3433540298f161e4401489cd1bce42d438880dd1372208c5b18811217e0fb47d84935852207d23c6c5d7126903760148a590f2203744e189bb0d021e3252cc7910052296249ac5d5011d1e3e06b85670a8d03763c8802914b20374014879113761e3644589c08a831b1453e40dd80521e444dd8687130626744e0879100521e2c4e690b50e22379c303868917822d2c7d88a9d136e175c65289cb071e19a423a866b03ca23c406e8547102e0efc72c856712cd00a63c787650a8200a43c68b57134a262c3888ed52012279c87090e51022206c50b8a0d126a283c344866b0cd207cc27a90e90ba6282c2c88cf2926b1e3c5ab89a50a821e34388900913ce00a44c58ed521c24394408881b126a285a872c71107ea0fec1fe89d321d213d43348689207e283a870c78f16ae2694014898b0f1a181c50781b90d06183c5098ed50a821c4419987670eb6188c36286c7142e206c5558811070e0efc1fd83fd081a43a414c84eb0ea93b562a0878d0e221e3c5ab8029131626944078ca51046285c4f38ed50c1e181c5098a0f214f1a0c3638fb49dab1e3c0148b5713161e342a08711102e0fec1fe90e921c23b527cec0d106b93d4e3b3875b1b413b5676a89a49e7b05b416483851c6609841264ed58666429a5abc78d005215043c888099012175c2ea8b571016201c5388c790ef62372538c5d70baa3b540f98a710ef60b2c79b867094e307cc1898a710a862c1a76ac2cd001607cc7664b57901217542eb8b5701be0b3400583fb20ad2d5e40485d50bae1c444088f9d07ea0fec1f58dd9219e3d4487588dd1262181c81f888c90133b544048b569dab00448828ed507f60ff48764ed5a20a0b3440b86671d99202640488171d76332c79b854c90130fec1fe880921d643b476a80750c22443418486709dab3b148734dcf859601c2575c76519e52b3606c83430621225638c8acc8f1b1e3451589ad0052264c1998dcf140100a62a0878d0f1e1dac3ad8029135a284444a8aeb0b5a175c2ea85cd145624f41fd81e72212223c165906701820c2c189897713de0c5429f877d03523b544ed8389188e16347a94db98eb61d941cf8b0895d700a444a8db908f600a43c6878f1422441457591230a8136e63c68029145615046dc89db0e2e43226dcc0290f1a150457589ad06be1e343c78a110eb61c5c5698dff222e290a575c0290f1a1e3c5088f5512ee15041f589ef07ea276c1df8aeb135922563c680290f1e28444d68541112a0efc1fa83fb07d6276c77089ef1eaa25dc575cf65145522562a0878f0f1a00a45088c9d1b7227bc1a08aeb1486207469e88950bae3b841d982a9031210da575c78d005215043c78a111b7227bc1a089ad193a25dc19a8aeb1dc2079c154887913b62be40d68f3c95d71e342a080290f1e284457580132245225640e8d3d0fe610cc2eb88949b731e3401485410f1e284464e90e514562b743c68029135a15043c689770f1a1e3c5088ee10b5a05fc2b083350be213f43d68673103636e2872c0290f1a15043c78a11193a25dc57580131486448c2d685cd1456439450f51238a9a205c07090daa23f079c1894aeb8f1a00a42a0878f142211c4867844715d61df288bca1f072a422a867c3fb07fa003a575c78d00521e3c5088541002610fc64e91130a7a204c40b89ad12ee0cd402082c913b6433c57551138a463a0c05d4aeb8e621ce440d8aeb0455433e64e8977066a0b244ed81e705f23b8440b88130e621ce440d823115d72bac5214c9d81b23d541a38ee103ce0c42014c54103d6433c01440fb8a4a03ec28e4883868e4102014c78f0a82444c01481eb15ae03044f3832f0efa18443038017141e27e434087ad0ac625bc1a380d1108900a60f5802911b6220c30990eb07f61c9c66586710a863a92441c1eb0052236c53883fb07d643b464e88830ce219bc30890d70ce6152447c854f114b0cbc3d6488387f643b475d88a4805307ac3bd82cd05963cdc338872705960b343bd81eb0ce21c9475d8029161643342a6854911f2))) (q (q (ReplayFast.packedGroup 6 0x1e928d9d1950f45465e8cb84090d12470434b91b1077e46cc2d691bd0ffe019c4f151b3a366102263bca47140a290450a85fd18ed468e90291a2a40f3d6c8b45205805246d4527405793be293c02b8996a403463c8b451b38c5e29fc8d95197a1fa432c1f584090c5e29fc3be80a705a536ee4de8dbb1315432e8cb84090c5e432c200840500f6366c90087f50b1204fc4a2812a86c7277c4d882bd06c5480620486952401480e01487a4a403432c8cb8405050e0a5403d91d522a9432e204862f14fe0efc22d90fd022246cc40590eb0efa46c415c80a711f223d48658884a32f01e46cd9196a3ff041c17f810ea3fb29443c98a42a3f747043d151d780f60ffa8d9c77d0b0a16040539106881329fc1df91bb081243f4094836d06ee1fd4883858123ae0f841ef83e523d637c68d98df0a3f3466c2d69188a3d7466c2d685cb22223ec43cb87fea3af102453f90fd0252441c2c0836d0fea0ddc8dd844d0ce647ac8eb8407236601ca8fbc9991f8b075c7e251d78ce60fdc542800f23ad47ae1f883f523d61df422188bb1be147ae8cd85ad077e11348c485ad077e172c586802923d5441e6cd844100e910268dd83bf08121fd487e87ef070e04448c3813f083206bc0958d030f5e029c67385810b5a202c3e88405080201ec14885e10ace0c3c18a91070ffe47d63b5802906c6277a883d107149d47be03391eda12247d2689cd13133d47a68de8066a3cb47a42c34e9b9d3626b26b7ca39148e281450a8d6f148147664e589b3142e45fe5da897c9813273418e89b4881347648dd917f081201ec14a8287181246ec8f6518b8d8e02228bfd1e523b246c48dd8a7f077e113433983e723a616b48c591ef23121a6c347917ea3931bec402517fa2fe47248faca3b0f1226ca8f7c54f07ce172c2b28567001632242e28f0f161a0cd459fc029167d462e2d691b123de47c48c591f390562c0a8c5d14b2362462a8f8c5cb001e002c6b451ef8b5a19cc34791890b9643b46748548a3db43f48f4d1870a4147968dd91d9080a4794143829500f647a28f5d171234d47a68ea85e10eaa20b46d9918721f9479e4ec89ed11ae28f28f2c07b1b3616028f1c43f08f1478605180e4a3bf1e8c6bf89f2a2b3277c04489b09813153c1df867323aa1d543d791bd18121a4476b9168981346f48ac91b500ce27644ef89851812267a8eeca490df6290a8edd1d50eaa1ebc41651d994fe113433990fd02d6474c2e8880d1016475488a800f0016475e64488e1111a1b1c3c28e9ea3ab132c28451d399ce16028e8c1c904e1473e6b48df0a39b0ddc3be4ea191c222343638ea094c7298c4e4831713e5298e52b8a62a3971e9461989c8a393452c033917f13c146268db9188a38f231c3fa47d18fa21f343e489dc8fa3278c3e88a4aa36f00a48db8a4ea38300a45208793149d461e04f9186a36f1e5450a51b388861df28d8cebf13c21f4452451ada2d245e60148c30a293132c3aa4a7fa29246ec0068a7f235a46cc8bc51ad8c1a18ec8d6517994fe45248dd800d07ee43f41b687f51b3616042d682cf07e20efc2268ad7232645e28cec9ed073e26aa8c9d199139a1e6c5224a7fa29246ec006828d052a46c4306863b08ba1af48db8d9b21fa16048c9813f0fea1a541d0800d051a18340d58295002a470c58382cb0d7a47048de919d0a9e19cc8c78a4113be293c52389c90df629fa8ded1bd238b1dfc3c389b0a38714f423c51c1850e0a5440591bf8a121d528deca4d0f0626ca8ddc17302d616128dbc011236d46e63c48626a36f14848c390fca36b00a43cb89c8a36346c48d9c617233d46c603b8015002243f409591af80b6117a8d6c2cf052246ae12181aaa3530fdc1fc800ca34f466c3ff8ea6a34b28d45a68a369d4f3a9c528519ba29a466a8d1c0671eb6277a8d0ce970f9a27828cfc295051a1af28cece97233745bc52851998f261e5c4e25169a2d2293a8c9d193232f05cc0b58586a32700440958588a31b0ff41fd800ca30f04f40955149a292461c8c9918ca32b297c5028a150aa228ba8c9c07900f61024671c60d19c546463c18066a31f00a43d1518d80f2452400a801108be016c0958f3e9737452c50c8a45173628228bfd14b2122019c4cf89e31a2645fa8c5c67323131ffc8b35187a29201ec03c85d10b02127c2799186970f0af45c346258d8e18928c3c01508be18343be82cb101e208c1ff510b9456276c4f7910b135946060149181142946163bf8ebca3072c443fa518180521e64520517b8fea10643f75149859e2b5400a844d2292117c2628a8522f545fe6d291770f0a189a8beca4b14a20ee451e517b8b02172c2d68afd1e7e0db43fa917aa2a73ecc8a99157a2ae45da8bdc68f22960efc8bcc67322a645bc3ff51579b4a42448ab5177946e283c51a89ff22eb11b45b951578c4e0ee44d781b91329454e52890911d4d452e8a58de51431452679f836d0fea0efc339914922a616b42e584f115fa459c8b791570d2237943ff51738f4645c63bf9170a2af3cfc1b687f522a613c457e86732292172c8b3916f09d613e42d683bf22ae0f7c6f587fea2e31e0451d516f8f821f24524516d883a106c3aa51578fea01ec00a915700ba117a8b5ca4714722934649c785192545a65238b4d1481459e5278a51087a45960149078a2c7189c51c4f859f0a) (ReplayFast.packedGroup 6 0x1cd427d800ea40f0fdc1fc800f0ba21c5c27d410f87aa134408792018d2e117a8ffc7a311d142a62e58ce89fd305cc8544e558efa0b441678d689ca718bc3be410f87aa167c087907f05ee0efc33992190c761a248e091bd1ca60f7c1d382b304e209049034e5387aa167c17b851b243218ec8de86890c5e043c83f85a10a2a19cc4168c471fd2394c2038079024e05cc9108e549ca7470402183bf07e6062c8ff92010482394c36086bd095a423c4988fad1e1e20c44745201a32a48028f8cb4d229d3fa669a91f11fd2101a623c07b188d48ce4468d0b11d148c616781c8a3131dec30b9188a44309043be86bd0e6a0c128f8d1f1080e05bc0b9854aa3e30fcc2a285cb227700348f8410fa4321a5c17b83f507aa14541fc92190c5e010c1f285a10316146c1ab810f244244e473c859f237a0efc3399231227626c2918c2f707ea489e3398f5aa2ff45fc4e552218b9a1df46088546a437291c4f991a393621f0c6794e738b9a1512456c3790b150da655983ad0de90c161ba836904e10bde1ea83050c5e22b48cf8e730d2a0bda739c01514fe2ea40b9800e85ef0bdc45683050c5e0f54339851b0b3e39cc34b91bd234539ce8cf86971ce53d066bb89d29ce746f473991c100ce27844ef898513c6267c7a089d09ce7390c913800b1ea22c34014806685ef22b4182862f07aa39cc34a82f69ce715e440686ba966f277c597cc2913610bde1ea88ad14fe486c182862f233e16342d0851b0a2a167c83f9195237a0bdc59b8e7307de394c3be82d31ae62cbc0054e73a37a0ffc6878e7302ca041c1128108966f46f445683050c5e467c1ea858d00861c2c35d86bd095a09748ea8755104639cc1ab8d0f02150bde8cf83fd07d6062c729877d24260b3417b887b21d22c3401a810f166e3c3a90ec32716ed486e45683050c5e467c1ea877d14fe145483f854702de0294729803694ff004c2578a7e915b0c1422d88ac988f475488a48ad860a1a544564ae7a37a1e8a456c8ad188e0f542cf8ae706093b5e2ae8a3095cf0efc34b8ae6988f1a2418248ad87aa41fc28a851b0b420c1476b81730c7618bc2c685cd101617448ea8c470d321eec021921b07da105420d800d1159486e3be82f702e6341c9104c47901a202c0b985ad0d2e3d3c88a80431a0e0ffc006800b1f5a2c3449891ff188e224276bc3d524363b5c1ea859f060a0efc34b86890d2a2b9e8e091b1237a019c4ee89db13be278c37d8ae6a41f274c0628968a2030a544074ed787aa0c143178ed70c7644048ea84ed0e92203a880d07f0b3e48741f6920f2201487685483ff051a0a1c1db82709daf0fec88092130ef90c161ea8305243a05cc2bc8ed7243229bc917c4f9001d394e11f800d0c2e394a913c59b02de05ac03882cd015139ce7399227142e27d45268b3712f9489e739922713a6273c4b48b3713bd489e3e387df244b0e541c789a0a31302a40384e8b9de23a2c4f94b8793b22ccc4f64b4f89a22d3a182c3d520fe489490e8173170e0c142f0807b09d613e49138404860b48742e5817307aa13447958515170e1524674829523aa489483f922720d21df41828400970f48742d6922507aa167c8d883bf0ce64624339844d077e48941ea859f243a16b48d384d10a2a05cc2e583a1170e48b6795854921f641a43385115852a4452915d1b71a852d3e6738b4f08bd48a60f586709a87469c03389dd13b227844ef8d130d8e17e46a1522790563d3a912c3d509a248740b9880b101a17448ea9115001e117a911c9cb13ea290c5a28998a4431df491180a52441488e0759221820e0d5290fcc891d43003c006800b1d4148761ea92192437004c2208a7ea4330f5490bc4d108bd4856666812aa4270b2c1668074a42328c42a98a16a41f208c38b8f4ea34f45c451c87851499460e51c89df148e293436391dea20342a46cd800b14fd42a603c816b1cab366c2c54b87a382469a5a7c01314ff162c204c14102d604aa1eac3bf14fe10245c383d50c5e467c72a845b2376440485490cb00ea23d45a788e4a20342a44068abd0d7942a62c28377172139562c783ad075e0dac02f84c50d812d3e3e08695169d318e1918b7687ab2e1c63187f5075a0ebc1b683d500bd318e72a8b8723a642a420491bb0b5a0efc6738c630b121be427c910106f232243e086c10c1e24f43c988049cab2e1c8e98409101a3952854cb8708120a5472acce718c71afc1bc8588970f102453f8c630c5e467c22d91bb08ba2e1c8c18c6308b629fc8dd84090c5e467c5c38ba900163d441df88f50f8e395447285c50f0e2d3c3458699215224f25a7c00b161a00a45a74e55a3761024631862f233e29fc22d8b871752202c40686bd23aa092c12e8754970f467c1df85850b023954088812b095a221409f87f511ea1f1c5c385c4a3071fbc8c1920e9cab3954005520f90161012631d20f081246ec8e992110026002c27c8c62a42329fc20491bb19ce1624095805b00b241a47af51979cee1e8a631cc63232e117a907c409052a318c76b520d93be293c46b89f2a4171e0c3c089aa8653189c3d289c3065225d28cbc05d1e453b5e14a8ee71e4510262048ed70c5e473487e4b4f969e23928bdcac5220e1602865c00b09e241aa0cac19103293b5e865917b08121a548cb4e919dae153c74880b50a4148269028a4f1812)) (q (ReplayFast.packedGroup 6 0x43c5ab851504664a2c8c0907f0c5e19cc94889df140a290450a846d0d2e265c94989c903ae24844f9928f0df2194a949ce750efa36b416582cd00e54a460878b570a2a4a2c8c0919515cf19cc573528f90463d3c40a84eb23a94a363ef9225133e33cc4e7528b9ce637fc27b847aa50b489491e899ea41b03546744b5784661a245ab920d250a4a2c5278af123154a2e5ab91c1241a08cc94287f50ce6117458886971de246443d292898f06267c4d08e9b1a7546464f1919113694836119868904662d5c942869723821fbc3fa863b0c5e19cc57887310d7a0984730813f029216140d785ad241a153c8af5287948e265c5208eeb13914a165ab82330d12470434b91bd00ce277c941c9d1130a275c4cf855d12494a065278a091e8232fe65f8a32a4ff0c2c07c8312a4fb293c4cd89b506662ef293cc9d1078e2792809c7ff24f2404a93dc08f19d20c4293cc6fb24e549de27a847aa4eb028c01b4f639ec6278a939c9db078e27ba938c3cd139d450e8a18a4ea4df438435e4f41949e1dfc5284c5f98be34ec4f08f4113ad40f6256903c854b0a94138526d911e23a4444921d11e149ae01b8039003105562568154a3f746548de91faa4d326d419789f6a4cf099c1dd4b57954a2d5a932c5850b1217446cd526394562e4c4fe526180820d64113523f94222a7c4bb4b5796ae174c91f523d873e273a631c70b10292ffe3d18a4c96af2ffc119862f0e162a1c122869700861a2408786730efa37fc40891951046498463180a1014a14841ab856d020a05dc5ab923c98c723d44748889111e23e4478877f18c549863be82cd10f6224c476801715d223a2424c13f10912d1e0148b4697ff08cc87e91870a4218bc087924d0b9a2ffc2b6525f86ae04125ffc69700861a248c3877d1ae6029c09f813b17fe44bc0828357104610d439a881097ff0b941658bff237a223c00b890d11d149762368eeca4b7274c4de89e7078236ea92cc9bb1956271244dc1491135495e2188435069a37f292acd9b2472174440a52538f120b72928c09d006d493e35d828f0d8148d618e833512cd478691a87a49b9f0b346e74df19be2079c1858313068e4782926c81724721602925c089135149268e990fd2476148291cc4f31b35485e7778ec4846708cc2cf924924724802847ca3d0f02293a748ca390f1226c2182c9cf079a26da119d217211e08cc8d38305021e19cc924920100b6017426291eb0b1216b475480a300223d7c6688e9113be272457f8a4ea3b7152404e8d68848b185c12286bca11f485c11983052492480402d805d098a47ac2c49243036a3aa4008908f0d7e092c290807b0556476a1b2c11b024a0d9402f4f9d86260c2c7ce8036a49349041824c5f93ee279c4f591a118bd491e0338c3113bd49162a4877d01be185c01b52438b0248ec2c4524199ce1a743848cae8467485c119523f821e39d291ec9df139227cc61789b086cb30840384233821e0c14385867319ce117c8f586bb0d7e162402d805d0b9a1dec119895d0222340c79683131046354c91e89df149a1f1c1b2523da32a469c75e4db5942e290c6558a0686cb0d941b3922513ea0f044e54d539b6a354a91dc16d230d0c16182859f08be48e63fa8b251ba548ae51c8a4707722932762d1a70f4939b60f983129be3002c762808f06250c168f58305021e469c226867319ce117c903805b09a23e947548d0302da029c7368691238248bc2e584ed223e37c2736c6731cda48146a14e6d8d3a19cc18981f31cda48aa91bcbb90ea948d652b8a63133948be8ca921fa2e635ba90cc9d10aba275a90aca0714862e4c50b4c1b9472291c60d8a4ca40f469c75351f993b20f1c4f651eb99ce117c2688580a39b27841e389f4a317277c4f983c722d1404e4ee83c713e137c674889df13920f4c8b44dcb837226ca623c2ad0ea92e1e2e885d3234e487a276c00b02550c16087830519ce117c02d84d11f4a404c90a43d5a31626c2182c71119ce117c408881700b601747d2874b0ba617440958d730022002c12782970cb61df217bce651361088e5c387df16de372a087c10f0d2a043c8e680150d3607241ea907f05ee043c8e684431a6a311c7f48441087e13b48f5840705661454854801500260c146f88222a3d71a6c143877d24620c12276c3f7240e0ca455f84ed001d473608783d509a245aa854d0b9215215228b5c69508bd1d36146828704e1088e2c5837906da09c43a69218821f088c22d810e9fbf0fc41648fde988f110c22086c1233e29bc1bc858b02e648ba194c3f70ba2003a111c10f0886110417b83d520fe488408783d520fe167c28a851b0b42110c21f844105ee0efc22686731fd2088c623869d05620ca48b591f9239a162a8b5d07f074e0f7c1f083bf0b3e45a48e08da5234e47ac2c5837904e206b431387a522c7270c18e89aa86530f5483f810f089a0bdc220843f0b42146c28a859f1fd2088c2218d350651311e1ea859f089a0bdc0878441087e168428d851520fe3fa411191a70886005426883bf0ce61a4469a920506520f841d382b303ea48b48ca91f90b160de413881ad0f4645aa194c82d188e101a111d1a7002619cc1fb83f507ca39cc903800f031644e4075874d0e9213ac5b0858b0d3a36941bc836d04e206b411181070652458a910c2410d81486611a8271222a) (ReplayFast.packedGroup 6 0x115c02f51b3935626cc1dc89aea2cf08e410c82709adf46f48e086730b96459c8d98d6ea46f116c34e4a619d8a29841918327130d452600782b7212510ee8a48001088206d42c481210886116c348810f087645de1b8877c887700540e48443087e10ec02f84cb1a6a45dc8ffc71523c31d541428670a2ef0054007915783ea4aba21dc44322ae0a9c21d8270a2af003c849825d06fa0b2444092aea293470400084410b1206d422181dd08b6466c09085ad089a19cc34e92072292003c8ea82ab246d452684984570562017a849c4eb09f21d5266dd2c324552b8691591c1234e4782317c9f1172e271a21dc239051e452402f41fb854e09c41b88e5283bb06d481e924f001d00060ee82330002336c21d85810b0a45ec95c8ae11b360dcc56b826b00f647ac317869903f510ee0ee8c430875230e8bb8a3c887708cc0008f1b036a077408788c308761744006908d903e36fa697c9b5135a31844d7443b800208cc0ee8cdb1e36162409081b520d6113433986950d361a3c8b5917d00ba0ef421d85cb16d7455c7d941fb9a6a07ea21dc82b1e3e02ec21d48c39e3641ac46185cd16d5230e78d88c299b700040ee8233021e1fd466d917b25720b3c8494cdb9e3641ac0da8d2f0ba217345b582cf19b600325b5c0170ce61a54347881f111a237c5b5888e9a5f3c6c0da844d0ce61a5434d868f11860b3c1be8243001a172c8a948c38d1e1a6c34a906b0ce6186447088e5111e222469a8eeb11e100060ee80010b0213148b54001821e08cc8468d2f03ba08cc34a8ce70b120dcc35f87310002230a6c7c37b0d8134be087823319861fd4461c1dd0d2a08cc673906b111a1a6c444868f111e11348f68d8f11250776087823303ba34bc84686731186480426292bca11b2bf42bf8eca9c0313744784d798ef615fc6bc4cc3859e3802461ccc30d3a1a5c31d862f1a5e07746618233021e19cc461858f211a0b3c1248e0d0355423681e91bd23fe4704846857f25560dfa846d1bd20d606d484688e91e42224a8ffc70b0ba617347638245230246548ff48c38c5e34bc0ee8cc30466043c33988c323824a0c262857f1d9642845c892ada37a4aae16882c925554a0e2c483730d81230e317903d04661c2c2e98ec70d7a091403988c317213b2e16792829d8f174c16881292046432a697c581098a480476381dd255a46f411981bd048216140938581095a330c08786731a5e4704765837d170648c495d4ecb958a2b841d3826b1776185c7188ecb00193b1e11981dd037a090431786bd0c763b1c95dc73504e13b1e0ee823315c22e425ddcc3111d1077666192c123822eec0c792bb0466043c33992c51e3616240da92c7257e07fc3fa8b251d8e0dcc398874b259a003426c85cb232a4b44969891712ae291c4f98a4122d20f3c1e883cd03ba3182969d20b0f454b468e08a4f211e4b3e93487a4a59b078414b52cb93261bec4ca52c784664b1478d81b519864b048e08bbb059e4aec087844d0ce64b1c1be8243001a172c917d22f240d4b1e95f920100ba4aec960919b04664b1478d8589024206d42d68cc323822eec087844d0ce60dcc1de82b522fa48ac96585cb001a078496352cba3824b268ca9172a58f2ee414b52c5a57647aa961d1ed18612b7e4d88a47149a27cc56f8a38a5832eec95d8233021e499409392bf19ce2a140068719048607841558296a57f4aec661869c988f1c644118c46a57b41ac474889300521e0c72187a4a57708cc3178a931775455627584f922a94ae62c08585098a048402f5137938e0f344f84bbb846645ec78d906b11d200a408788931c861e0c5dd4e43806e00e418a831d062223c2661c233021e330c7218055226e0b3c124800d256f049c1c252418d22490289bccc30c1e08cc89b92b511521df2956c233255a06f289bccc30d1208cc02a860f1c8619cc8f68ce708be3e9483581b50d8223a44498039006e0dec0149136a56b0b443be52b380523c82661c6890466339c339869120d644fc66152b1948e26bc26e89c6986b0c6461a4cc3889a224c44688e1111217e466152af89ea13e433852ad875a1fd2955cf5b11d1086610c82969a17342c26e89c2a26f44dc3d24dcb9b962662954c9ef079a2712953d1370f514a0e124838496d71e64408846d0df22daa8d2c9c313da0f348d251e793da1b1c4f84bffa3022ffa62bca15148e315c51751ab801a07b48d5800c99ab27244f983cd22d1195e66a89d6846708cc3478656999b28a450785b923cd195e11992830cae45ac673805b00ba134495285650b0216240da8ea90bc20044666807b0e1a4a9a2eec07b0bb94a9e12586bea54b490c29052a383e60c2a950d25120154a7e528929d93c644ac4da529ba48643f46cd929980f2461a75ac9e3148a3ad44cd52978b5a3aba32bc233021e4a643458ce708be016c2688b5724861df42908657252d4a6608782332506339c22f91eb00b613447d285d30ba2490c75484ed0a42333439192978f5e204294aca35132627bc81f89aca52724844e5528b932227b45a289c2a5071a541194cd599aa263a5abc589036a35ca119cb570b3e08cc344928b238208cc34b928323d2277a948c92113914a0e8de92829ac326645188a071ac227d2941d1c100ce4a0a912ce970fbe48944f1899f1b22273a947c9fd141a28ac6708a2ca517)))) (q (q (q (ReplayFast.packedGroup 6 0x13f43a4843502ee3af42f98a2e9d8b469c75e8a4d145e27cc50a808b13913ab634487349d4f27cc1cf89b09d433ab47b14e8f8086497a73bc98b1422284c4de81d71b8d350e0148a410f3627225b5ca4b135e36444f8473582aa043c73a8b6b02aa000426886951e5642e434d859f089a19cc8a98b6b0d2a339c0aa858b0002134434d906922d6167c83f858d021e29bc54a924f24421c3439a8261001e058412791ed244a3aa25b5c10f16d6055473a4b878bfa19425b5c0010a2a05542688b6b170e3cac2a24ce1940615745164cdb8d8e27b25ddc03b006e152a5b5c0010b3e2e1c8d391c120fe1634226867316d62eec8ca8e77088611048e0922120592eee5b580010b3e2e1c8e084d1021e113433982332402336c2cf91a7238241fc1208d430ef6185c7db812917752dae000859f170e469c8e0907f02aa043c226867316d61104221858b0d3a46546708e77a43e3a9a670c2b3152a3a64130925696d72e1c8e080010b3e41fc2d084d1021e11343398233240242946708b6b06fe0df4094823d246639dc4744b6ba34e48c416782d116d601d47d980711d4133868528241198607246704b878002167c28a845b046646f45c34d438b3e41fc360857d22ee4ab47db4ce1856642941384b87a2920b447294ae1a14a0e02530c79919c1093e21a87b1085d055612780010af615e4268858d021e113434a869b0d1e45ac79590690026005428a851b20fe167c1ea81550b9e42a4772877d249e29848f682d31d520bec3dd882b244929868cd82391f660e048f68c2a87ab207c76241558002093c34a859f0d361a3c226867322a60004127869509a2167c83f869b20d245ac3478579021e29bc54a81551d321be439a824104c217840b3843507a918ee4e88989140226ec49089e487ab452c62f929e860f1c9c451424f87aa00042cf8515213e116c8b38443087e005400984d1049e39cc2e791a7089a19cc6ba854901b21df41838e79245a4704530424fa2ce00042cf83d5213e116c221843f002a004c2268673049e2e1c38c877d232a469c16988a3245646043d1424f88b619cc8db824f0c4b1a446a143d5821e00042bd907f1f6e0b24268859f0a2a427c22d9167087e113433983d51ce6404c11c8381214a2b84416863a87ab043c000857b20fe3edc164859f213e116c8b3844d0ce646543128b8704720e041c383d494c31e8c91543d5a272469c95887a307aa2932312d09f0026043c000857b20fe3edc1648e8f227213442cf851b0a2a116c8b38443087e00542c6844d0ce6189403b8167245e1a448be90a5256229846b78a4ca2fb469c33980430d3a07d4083867106b61cc42198c3122ab29345238d6f96de28e2312c0010b3e41fc26885e10c4a099c85291548c4b00042cf810f0af641fc2d0909f08b6459c2688673070209746b786910c49459e84f80010af2110c9278155001e174c2cf8a9520fe097413082412026116c8db81670b1a043c3398e99086a40b68d39167149a26cc81689f4a2cf469c912509f8002043c119909f0b3e46f42bd851520fe45dc7db82d1089a19cc8a49166a2ef0b3c11e8384a2cf01cc5c391cea29319cc72982cf059223a46b49139232d427e000810f046615e484f877b21a707ec360509f8af60e140fdc24120fd0006000844103f61602809c5cb0b9e003a621c56521512dae85282a500bd07ee0fd8c43021e000422081fb08860774347869b0d2a11343398b6b0aca1ebc8a98ec58ba2174c4088719001d2dae0fd80010882110c0ee8b6b0d2a4922754c9e123fa019a5b5c1fb188600040fd8441036a3b1422181dd0d1e1a5422686731d5215945b54ea9800211042c4812108ae017c22181fb036a3b140ee868f0d361a5421f844d0ce63aa45b5cb6b22f93b162e8908d001d3aa6854877d054e08e41b8923104e12dae347869b0d2a19cc5b54d0b8d8e307a0fdc001088207ec2c04c1b8d8e35fa5e1c2b5068210ba1eacc4f1471087e5268a4707aa28e20fdc0010882004c0fd821f0b1206d48e348c7a382491a31dc443087e172c2e791d523fe003a127d1c1089a48ba10fc63b0ba247540008441036a003c2e68015088607740fd80130b123aa402c824f0276490c21f810f188e116c38c88c705560a5c10e821f03ce44bc08290d2918f46548d386730d3a19c40f99139230644e4458d195234e2f0a31dc44d021e00040fd8441036a110c0ee85890026231c754813b08b618ec02c843f11621a44416914900f61c548ea91e0916346c42d6844d0ce6470421d917c8c7722c48d3867318360c540148ec48877404c3fd41fb800211042c4812103f60a8e3fa8457213d07ee00084410b12048422181dd087617340da85d1001e07ec21f810f0e320a8c338828b0d222ca422085890242110c22b805f22ee459c11a42a383f6460438c844d0ce6115c8ca869d00be0a8c11c829703ce48ac68591b283f7116402f82390c7607ea8b3d23106f90a9611c82a488770004220844303ba06d42c4843b22ce1a443448673242d4aee4e483cd13e54aae4f68b971385485e2218d35242e26c45268a471472265c941c1b91925485e90292168c4b00540e491a7089a017c1388239001e172c8db91950f4626c45268a47147218944cb51678242459c4168457214948de0f38296a2cf116c3a58731021e48dc6b7800f22ce) (ReplayFast.packedGroup 6 0x18542578b52a3f7280451591e18aba45ca8eac615095e2ffc65f8232a39f04842c54393866e0e4a884cab3056644228e3ca41148e1bec6ac48ad859222b48d58f610e1a1c3c8bb91b3824e46b67db8bec9ec338c447486151ec122b61f983f122ee12b438688ad0d7d3c8609482d11e422cc41c285cf048e002a718c617059e38c28d5c2d11e41465e1f983f122ed45a657e812911d1457e02b869c956b428455a4f9b80163e6a798c3991e61355e1bf837d0242355a5e3c615178d446e0ea87051af9355e120805e95cb00cc0188650918f129c26b488b853a355a0dec99115ca270a02bc05715e206f45278697133627dc19c86731412222c51946f59ffa46520dec0570dd206f4578869706b6470433986f5118e4a248c546f58dd218243228d2f0fde1bd41358ab2a197034401b50298282162a7fec54f1a9239e27efcbed20fe2bba6c5c5050aba2b9e4d4831d138114164d1831d137512e641c887f09710cf6199833d12c912e62498495097214121adc6370e69015e339835b0d2e470493e91bd2382015c5738a4c80af46f48e08057238246f447e87a31b160ccc76c4d8ba37a362a586d0a5186118e61d3862d84c60df21adc1bd0c7218dc31686d70d2e1bb43758b790e7a1d040908b0d214a39cc1ad8c318592446a1add0a502420d6c0b983e120fe162479f800f09650d6e2188435030e0d6a586c6731ce6048458682c918620dfc7198fdf23563af683f8f3e986301340a48524961b46f48e08b0d18623ab695d8a4e9ce704845f6d07f0b092c368de91ac94e7497450a457f8c1a182c34b86730afe0fd41f28a930ba229ca549c3f907ea0fdc005902894e7350c8de807502522b142c5858d1d5a2564539919524363bc43d44a739a862c2c73980d30a9e3a2c3d4921a8aff46f4306877b0d2e19cc73a85d10ba617348c091950afe208c6df90bd0b8a07dc9538dac8aff182c3bd857f02523edc1bf83bd00b60534259906a8aff1834305877b00e63af42bf4625a1962b122bfcd4319123ec458689310efe29ca0fcc0010c8a15fc34b81f91526071a0fcc697151a46f40de867304ca09ac0e18d1714da07e485490291cea3ff44038823052e18941ab8bed1b5940a61fb83f9205142a68548a84a05346f47d8893d161a48747cd4ffd951a29b46a18d170ce60a9473a816d212617346df8fb1161a3e6c8ca83270f5138062e88ace8aff06f400086450afe38027d0ca0708da285a2bfd07f0d2e2a348de826b038615fc68b8a6d10160fdc1fc926d0efa003c1bb8f778952162a700c0010c8a41fc34b8a8d237a06f4132826b0386345c536857f07ee0fe4936800f0e2e12a43aa84e912c115fe152857b1ce906f600081bd0afe182432283691a5f182434b8731151a1af21b4c3690fdd315e1f983f100192fb603a807100e6224c93d8e008aff06f4339869715e215fc519899b149e27dc19c888b141115fe8cb860d0c161dec0de8af10d2e19cc2bf8a47132e290477589c918c2073c7ce83bf22d115fe8cb860d0c161dec0de8af10d2e470400086731de23e847fe859f0fde1fd43a483af075a017c26b857f205234bc5f683f318ad2fb61c28bed1f3934be6188783135a26047bb8d2e9ffb172c8ca915e9f431834305877b0b3e2b143fa858502aa3ff4470888f00720db477583131f41465e8cb8ad5859e2b528cbc697037a000432281c704d6167c3fa4d1785a2345a312c1c704d60994546837d054a0b240938624a30716142c081210946017a8bec58d0fb53c86094915315892b9e4cc8f21136518960fc8297001d06f63128609197e2ffc34b8001037a2b9c8bb812702e63b2c0b98645054b2a3415281c695cf06f43128697000219cc3048cbf17fe47047358a950d8215fc57381731d964ab41c24ae7a37a003400585c51e4222220dec6250d2e0004573860917fe32fc8bb8645024e18245468a950d8245f425381bd151a45f40e3805f059e05341c1517d84d6070c1c182d111d145de0058b0ca0ab41fc0de4ae78c4a47043398ae723f5401e164905495cf182434b800115ce153c7358bff152a11ec2a24cbf8e1e401a63bc9590a9931a60078ce91fed2ffe256870d0d7518963128a090ce63d0452791c1197d189631291c10ce62ffc63b85ad2382297c6349079148531a63d187610efe31a25ffc6250d2e470433985cb0b9e2ffa8b3c7a30f5a1dfc4cc833d12f92ffe5ff8a41132e291c63081cf03ae27241648d3520c63b3462bc3f100152ffe8de87a31cf230c43d28c7d1ddd18968e08673250218948ca8673237a2ffc8b38c571481459e33991faa05b1c1442346258c4a1a5c3399287237a189434b91c1244d189669a860b0c1a1894882902ca2a73edc83f5149908e21bc15050a9895201d284fc4a9001d40b60aa854c9f672934762c9f319e626c275ec60b0c1a00e47ce4ead9486266452689f516ef0ce45bb4b7f84d60ef2312c95916fe00ea152c26b07010556305860d006d043e5208b73148d000639a868f021e055473a80008467003c093858a800300042cf873502aa000475682a5046649042688f2b0882162c0a08d03002604ac58d91b70ce61892152cead19ce05542c581270e6a00042688ead1e5614542a2810f20fe469c2c6844d0ce64904348920723d641a48ca80151a6a072476290a505660a94007871309f6)) (q (ReplayFast.packedGroup 6 0x86645880570432208c9188e751b5a490638c8810a46322c410c805707de0fb48bb88231c01477e5fb8bfea39705ac8f042199162015c10c8d432302173473a85cd1eaa25ec1df8a2f13e6277c7b289b0843322c44ef8a4d13e60e3c51c8c4f0431231e1fe83fb1c0245da10cc8b113be015c523870b0432457c40888b100ae36b42e88c770e1629348d38673050e0a3457891950e931b148ef421980ae22c4523870b148228e439e87490ba617344058dad24361a7450a874b0e7a19cc502846d0c56073c14b823b20fe43bc10c474991622934523873d00ae00043a4870b20ae231a85ec56d0a45231e0ee88c70b0a0d948e550578b1a2cda10cc7490e7a000446383b70431253e16490568f4b253c3d2893aa0af0fd485e9056a42f0034007888ca2a715ec8a948b1a42e2a2c4584d558df21c6449e800d0016003c87488df1aaa2232641c4ed001e320a916ce01245948be1fd8810a45b203c73a92278e320ff464448b180ae485c4588c778b9a404c7008e750e3231a42e6816f02d631dc2c5521780ae485c2e6881b1161485e02b881b234e48060149200a40f0d3421b51fb87ee38c403951d3a3a647862c291cba30e1492458c02911610866039821900be471e05b852484331d2c8e3823b0431471e11d8234a317457c2e885089e5b016c02e8f2ca2bf1c2c40741dd8c2a12bc0ee508f9af239d2809c5cd101d3cb6796805e9ffb034c01b4f2d894e3cb2798c2411e622a544724fada48614927c4c5210a3a138c87e4f61933e0cd44b44f318482345a790c28b034207f2780c12900e93b9e25390a09ccf1b943fa4d4b93de0cbc4d64cd596a641520d5c24903552bc63aa8f890d7d043e60f89b480af3354578810f00ae47043398d4a9aaf0cd44bf4d4b9412293c8f08a3299ab015c087908f149e470433992ce98cf0b3c1c14c2d85061d5255ac28d06fd2a2e2cf8bf31e261fbc5b68d93027e439239ad26314191cce0078fac8bbb2fdc3878ee6821f47042ee87331482291c39a810e91d332a495a410f821e2c942cf85dd0e66457c02b85811bbe339c39e918b0b3e1614292809f0fea14742c08127075a42841b684e32306127c07d810111d245dc66a81e106211cd62d68c668e67015c2ee810f23821ccc2d68735146a319c51b47358b5a1cd43e88b2508751cd63c086730b3e401439e8c2c8e67015c8e0873313fe19cc514855d25a51cce087867300ae167c3c091c10b02339c54545dd821e470439a87330bba2ad436c80011aae352c46387490fdd352e36c8d5721452ad64ef88d71e011cce39a810f00ae47042ee8d4b0e66276459288d713d91cce36c80011aae2ad402d805d094e231c8358afd0e66223430a91349aaf2acc2bc857b1599352e339859f0f021b64616c00115152b361d6824124421dec1c145dd8bba043a39ac10f0b5a1772300c3410c4a31cc93545dd8db200042cf85850b021fd464f87ef0a4a129c3988c6f06ca0eb48c3450193ae0af44d4439993f216e44fe410fa382043c1cc8501238e2932296cd4b140514061cc810f0ce6470402b91fb0ce6470402b919b0ff61bec67091728733043c02b915f238219cc1cc8a411472281452685dd13be140450a919508da1f043ff88d715fe0efc4f989c90a5a14e2280c3990bba277c8af91c1021e293402b8a39234e18045178a050f8229045ba8957122e23443ff88d715fe0efc4f989c906822e6473c850102bd18961658c2c8c03277c3e0858d20fe168459989f30dba1fec3ff8aff0df20efc4e48c21068231cc4748615095e37522eec399149a1f04087805723821fec3ff86f9077e22b409482d123563c847db85dd20fe189439a81710c0215b428e48ad9c623d8447486dd17ee12bc83f8fbc8733015c8e0867307324b22296c62b017a073c00c4399a38222b48d0810f0ff61ffc1df86f90a5a015c8af867322e6157490c8e7911ae2bfc4f589c1069a0e647fe8b990ef636ba476ce67133d22b62968057238219cc90b852d021e015c8e086730f821fec3ff86f9077e45cc718855d232a3c844768615095e1b0c5a98247202641523d2c087010224fc23684948e6b1cd467386f59f7a2fda296c10f00ae469c8af91c10ce6281c29689d10f821ffc57f83bf24f226ec3d186f50682465473c85cb0b9e49ec0f38acc8a5b015c8d391c10ce6268c3d187a5232a39e418a832f0a0a03645b389e4873346547a18e78872f42946ab415f872e3cc2087c057238219cc9038a39149a0e644d887c1148e1b8c52086fb0bee28144ab891711a2043c63087fd09c209f40af8847189e0e94629883a8733481c5268057147229042fb85ad234e457c8e089b10a5a277c1cc907f17da327c2c084a700be046c08f88e924361b140444399948247041298a2f13be255c48b88d1166e165c1cc452d936229343e085ad0ce6415436e82b1000222b48ea922713920e1c1d3826b057627cc7568a6323961de429682dd05da285405581cf20664982915c5970da23472816c6f91a7535f63828d7d04fa1ff21ccc7c10b7a16fc1cc8f31107640b43fe52278482345c13888e8a2d345a42c543978da60e5c70a521f80ea12ca90ecce70a49486e30b8bff24360032877c0150c2a43ba90dc70f0489485e8f08a30a40f015c2d691a72382480633986f58f461e9437a8d8a84e306fc11f8270a3ff) (ReplayFast.packedGroup 6 0x2eea969c3cd16994b462dc8c74a59f0d443dc52cd951a2a52964d2bb06422592963c1ad009d4b1692788a10d814b0e5ff8816a583051c0ba52bf8efa067432052bd9f9a25ca7e3cfc71399411e7ca862b035a411a6eec46d1bb93f361e08fcca5770c5c18d896a9f9b0b0c7e652b1865a0b72956c67919254a9e4f189e1136e275c04589cea52713542668758a52319fc4c8413d80ae043c6d1859f0f5e14842c2851d027a0004372929aa513004c796858aa50f0c641988966a503267c80b89b4a4fb11f427d51d3a376474a93ccbb512e549be28e926d8b1a4a32935c0891369498e60f898aa4bf0a440fe4fdd93c22944518897d13ea26cc8e68f649cef3f7473b5257a5162762923cb451395489e4fe8d7713f1485e6bf89f69727002c90b485790422f7a087c0570d2a1a6c0878ba110ae276c51a8a430f0a2e4c8a58066999b4a544ed4857821e015c5d0869b10ae29445c9924690af043c02b8ba10d361a5442b922713c1215e3c9810f00ae2e8434a8b9310ae33348d0869b0d2a19cc3c29227115e24cc4e988f313a2275c4e785b924ae267c689925f1f2a25a292fc56b1e4e1cf4000851d24bb163491252578f2637b2916cef312dd215e02b810f0f262e8434d869510ae47bc4ec485780ae043c5c9879317421a6c34a885723de27425c9c5650a59215e2fb80571056102c0878ba123421e4c34d86950ce648b4457893313a626144eb8b9308da1c144cf8d1310ae25a4793925690af17dc01f833118a6215c72f88350421495e77689b6a45b015c087879317421a6c90ac69523dd48066a98778a11f066401c452da402151a087c0570d2a043c4ed8a35147e290c36380891359043e84780570d2a3694339810f14a229248fe91dd242a294485c846116e5043e84780570d2a1a6c916852d021d491e8a5929c821f3aac087899a8a5b015c34a869b211e1e4c923867300ae46c434a869b211e495c92e8793073214b292ec6fb0ce6015c34a869b211e369492b922717271e4c5c989d2a4af1e4c85c846116e6491e8f789dca45b28f44ec92278f2647ba909c01301c548062a289591f39475e74d89b4a317280c37d8a08a2c3458451e508f80ae1a6c34a8673103e204c63b8e01101e1be438c872b000232fc2ce85a119060ff41f7913d1836423c73b4c1b93b628d451f8a4313de1e1460d508f9b4a3f7283ac9e113324a4c4fa4fdd972618ea6efc59f1bbd2b1e563862a9faf0c644d84f9d8b023f5c2c54f7787da0fbc8bb4f2d89e612ca739cd73242639ae02d84b29a5f28b40bf897897ff01e48eb4ab987f6205a539c079002612a4095858a9243097c54a48c7895a2d4a3a5d22710250da64ec838f13d909460b2816f021907e62538ab8837f0fb41f78c8880af06fc02b81f9037e2ffc02bc1bf06d22814520805704a2173450a846d1b5a1c648c085d30ba21a5c4cb835b0e96091452385fd1a5e231c408474b904627cc405874b0e7a28142e68a1508da36b438c89df0d2e265c3398fdd148e17f449089c920ea0a5c735877b0c1618347ce457f9ce62902128c05724620da45208057037e0d6c2bf8a470bfa281434b899704a23cb46a189c91eee31dc5394f7786d2015c1288f2d1392350c52081bf13be1a5c4cb8823124227ca796cf2d1cea0ff48bb4f2d87f639d2739cd432521094602b82511c0134be77689c884a3015c38b807b00f20da45268a41037e0d6c4ef8697132e208c4f98d2f23024a44411807b00f215fc73a8cbf0b4241fc128877d242635cc7bb42518c1a18c412883b7046934be4f98a2f13be37fc1df83ff1eaa25ec559c3370c3915fe304870b0dae41343228d2f10290da60df8ab31ce607e602b85cd06d21a5c1ad8fdd0afe07e43768b7920fe3a0c29280b90ad915fe02b857f06d31ba41b44e73837e2acc5ffc0571ac22ffc1b4c81b06d12ffe02b8d6117fe15fc0fc4d618dda39cc5bc4bff8c121c2c36b86bd048241525edc60917fd2ace02b923100ae2acc0df869706b619cc5ed42458c121c2c36b8f2d23161af4122926f1e9e311c1254bdb8b9a174c2e880291fba35845218a491332281c6448a170bfa11b438c8bdb2012423a7eec6090e161b5c73586bc97b7297c4cc8bdb13e935862e68a5f22c92ace0df835b00ae3584374881b22be2a945558ad31566168c2d2826704d6142432287550c161c6473a8c8309663f726b0c0571ac239d20b0c161027613b283cc4c70b15413638586d71161358602b8d6118ee00a40df869706b632fc52f85a116f2413483c8a43149226645038a1708da17f4916908f9dda272a83cc0290ce641e2826c70b1161358602b8823037e1a5c3398d610efe480265fc5850a4a05ac8c348b18c12467c35e8219914219120dfc057043206fc40d909915661bc482641bf843222c402b81bf1b5a32fc4118dbe997f22c402b8219037e36b465f8ade9d8f29f44d84cbf997e1cf46df4cbf848e1c641fb8cbf211e1afa456cdad0e320fdc4568ec723ab0b448a941bf80ae39d4458805704320fdc1fc9177037e3802814c4ad23be40a454351698f8626c4753901e99ab12b466a41bf80ae22c410c8a4d147229041fb83f922ee1cf48b48a470d8e361456285850b0242a4090836d06f2127c02f8235037e26c460f8996a2d312b48ea91688433015c10c923190362a2a8afc81b22bd))) (q (q (ReplayFast.packedGroup 6 0x149492180bb089239aa9decda5227a39dc66653bb929a00029dcc45b1e9a1ed48895265a4ca14929dac5d116c13fe67e2846d0ee6378a478cff900fe208470092ef1bf600347cd8ce9001e002c9738f0f0076310c00b93ab127a23c434a888d276e17dc9da53b787d60d1477e48f190420b8c478902111254eae34793aaa76b11b496e88f09ff320842e98fce8e3f1c7c7fc53b388f231fa9d8c1eb0692321c6f753afa70e111463f53ad8e3e1b0a539c58b0b02050453953ab8e224212583c015001a11e43938b06a75311e433741ef8c260b3c00691a90e4e07ba9d3c3f71d494e9639284730cd14e8e0268752a743101c98d539f80ee01c4168931aa73b2f44006539b93ea0f344e5539989ea13e4334531ba6360e129cbc289050a19aa9cac28b051e19aa9c9c2410dba1af2699c1291a662b1272bc05b1cad4e4627984ef191941e611e83829a6741e4699538f98fe0e8456c866a807300e401d866c94f311cc53c538d904e2caa9c5c6110c264d5a9c4c07b00f2427c2c052b793560aec4e141ef8cd607bc0d092b7210931fe3368c7f0cd14e1e27984ef0cd14e1633584f70cd94dae9c1936aa317462c500536b99d24daa9c1c34919914e06996837ca6ff098c68b537d8946135a9bdcab51a2e0b3c03953798c16183403953778c16183403a529197ca4a444ff5375a2c229ea948d2911469336e76d9137079a336a9b9c2b704ba099c1be537184da072a9b7c0c512d54da650c89cd26d226d29b6c0151e994dae164834919020e841865369976a25fa9b3c04104614d969b0863f0992017a9b1c04d07054d86321826d0c7d4d7e9ae812723563b2c038535d80ee01e49844189855a0f9c0c4535b9ea2444480b893ca6b32334489895315352316462890b12962a6a9abc03b006e1532994c0d906964ca47a14405880a49ea9aac2ab03ce08ba923d24713c14cfe34d933ea6a71dec1894ab5956a0e0a9a8ca43136627d44cc806f13954d3e0eb8ba2a69b1d643a78289056d34966928a4aa6971b1c4d7534981c233a2969ca4313ea272c9698a4889b70b3c26d5347904a416a9a2d34325521ffa998c5450a8e2564998534398ea18ba9a0cb790c7d49c6177884d24e14cfe1a98ba4a67b0d246fb4d1f8b16347c2c2533b82fe0cdc01f80f2a6034c0451a513b8b96173c89d4cc985920fc46645339862e0c7c4c05337862e30ca99ac1c50c8d4cce4f789871dd627c2998c9490b154cbe2a289590b014cb613783bc979703645e5532b8fd64284253906aa6530e841875327806e00e41875325879a38fa0c4c437086205140c45323895a1622990cc0b0eb14c7e846881f1c024c3c874531d8b5a31d2836c7fb0f8227d483689ca91cb41ac472530b8c8a00043204ceb811e003c6748fb1200e33aa8fdd08d103e380498591fb12614c6e7db824ca6330b24185506d94a245448364775863e075c3ba8ba2a62f423440f8e01261e3c3a98ac69505c14c4e2fa8d34a623423440f8e010b8a4c3e2e983f910254c362cc85eca3f7174c4094c8185923202811d1fb05a204a4811530b87ee0fe44985309895e08ca8fdc723048e47ec30a9307895e1b0a65dc2c9061a32ec1895305861a0c4c1a481f6a6071ffc3fd83bf0df238c28efcc751491473e25691cf23bd4c0663a8a36a5ff1f1c3e68a50a5fb208c97e8e011b5a3ddc92052fd9046204c7008f76a5f715fc4cb42e18c120b8297cc5f725154bde2e885d325da3d4297ac8d713d54bce2d688eca5e333dc4b748ed91da26d2923c9f5248e266275fcebf142d133e2678750992f0fb464b52ef87da4baa976c3fb25d7207c92052e9995627f2973c00b001e003446f52e59e1e32c44bc52e386a637da970c6090dae467a924c2670ea946263a884cf0ead3cf6286877882bf1e140af483d8e0220f2011c785004504be008812e94e30fec5384acd82e63cf2373c6e7159939ce6e78e72a2371e4c88d50eb8c2a4622682c7831a0935b60148d6c83bf01340ef4ecd859a3b32840c2e5210137368758dcca3eb1c6c809860f004a2d8c40785d711ba0a34361919f09920e847748670826b3c5409a40238da6008a84ad2490a3941d63b291f49d7f1e6483a424597b6091262fc7f918bd088e75f8222825f42540975149810a45228b3c02922cd3d6e0148f5a977b00a45de519180524642538c72714e14b7e0148132a1cf33a48734f3d80ee3cf2558c6b1156131e62ea8c78a0071e248014d278f3a349a96cc79325b139ce1648e72a0531744814511b8cf2446a94dc51b253545ce0149172a22f17f488b4d058ac6341287fd0ff02114b763cd8eec9fcb17347f25059858241627d1c5551f4520c601488308bbb01642ee51fb8e4647ea53fca7f193d0ca60b983289abf00a46af41df84de077a646c61319193b263068ec8982f154460b4e818ace3a02840c797210121363cb884c958300a45604e37805238da75bc1f31d6d249601489249c7b185c71e4afb80522bea3d4c0290f511e9e01487a69d430d7c75052c988164b228e1c4f523853b7e03d8ede9763181c5d851a18ff246826f2c7f91bc9232e22088ca809b09bc02652db810602142094f6f8dbe3dba96cc3cf0e0a200a37ec6fd03b6371a641c3fd19052f6e36b8bdaa47f48fc4e252d784ce4b563ac8e450a112eee2a386090dae1df432080a5033a) (ReplayFast.packedGroup 6 0xca60f786890ba2174c5838dd90b1a41fc2cf85790652197c0058b9319122dbc470465f87ee475403943298e2218441948ab3165208e4153873d052e000432f844a9bb3174c2e88b0703de1a44344802b1bb23df46d6800b17263e6c8a288929efb42646df807310460b44094906b156a395c2594dd9a13207bc344802b06522ca44118611234e46543398d351bb2463c73b4c39859e22a2119cc390a3907be0f78d3f19ce08cc2e885d3273a478c3888c7f210a3a34834807302523e9269fc60708b62b547be877c84674e9c8f58ce7046507be0f793a71f9a1c4440b83f9210a3fbc84a8581158a34fa84ad08520fe44fc811507d8f4e4552811c0750252162c27384ef0cde07d4158875304de4dfa7f7c61127493f369d382e521920fd41648725236633aa7bec2d1007134fe9c38613215131de0c28d3e83df00ac2e885d303de368c3888c77210a208c40d880b1b7a149428e8ebf0ada0b240f9927e9e0314243a94ebfa34e46546ec8e6d1cef291c51c86c7149937668d38dd91cdb296c3d34e358d021a0c4c44dd9948e45a45264dbda0fe16742bd8239054e14249d183809b47174c2e8860726c2190c1348c7f038e2acc22a8d0383d2037267fd0fd0a3900ae01585cd15e642e440f8cfe91e33e742598d1f00b6340a276cabb0e36183c26d902305a221ac6a78ab3261109a62e885d3276508ce30893a5046500ae134802b11e2368c40f868f0e22367c9da880f1022174c1ff829109da4e3a6d1c02b103e38043478711261e31da641c17d081d31de6de9084950b205c0b58d1f0b1611147464a738e4a4b0a3d8c61108f11ebe40f8f1689db19bc30891c2860f1c4455f426980563424134860f0e362aec4a28d351a9e12bc9768ec084d300ac684826906960d2418386070d1625149dc8038860f09a401587af19ce2a143d885d10ba6478c183805b0b3a3e9495284ed0f66233a183c45f20d20c1c55947b199ce23a48f5861114e6433c3be881305f21ec43364a8599ce00ac68482e51a6a184483491eb0b3a17442e9906b00e633aa3d7c34b00561ebc54287b3276a233c63b85d3275531de01588cf276a3f7c409805d00b2320a542c02b0a3a148c889859d09c60b3404e8a850ba2174c00583fb1cd92a169448abe8f5f0d2c172802b07ea0b243d787b3276a4c3c4678cea8f5f14748899153235509a60158d091cee01043d786070d16251401c87b908b63d3463b82688f5f00ac73b87af19ce3bec28a90fd0b0206d4542892d0d1e478c3dc8c7f10163cba3d7c02b1cee3afc78087af0ba2174c34787b91016201c93d81f31c6a4a8a467c3fb21551ebe01590af0f5e233a684c2cb15ad22466ec8d088f5f00ac47886930f5e4ed44098da3101e433c8c683fd0e96002c4484f0180561ef42919113059a251404e865b061d3afe1fa8d350592184c18690d11d2724b498d4e77991600aa6ecd09f2722487a6bac2c922a52246444888d1122224c44288f9066e3992654c32b12c509a67ef81c5046209a43234c778ba2174c405927b03ce0c4418582cd1d252ace2e885d3001d00ae40f802a91d310fc8f5486b8ba21c842568cd50b16185478048678316050c83e485f8bee4b72169c013002a0b4c74a480d93824af44eb43d599ce16221b4c785141d09162b5835480a7339c1b486be805700ac70083d50e162e8440885d3077e091434d905b1b3e1ee48c4913d0ad60c541558f0f21d2003c005800d0b8a3ec4062805305dd0916015870b10220efc5d085d307aa38044788245211a253c8fd8ceb127a3e6c89e81d705da1712122c02b0e1620441df8ba10ba63804545869f11e209141fd8f2725ee4b9464489310e66217c6ec424580562e842e982450e1620441ea8e01151623c4654828d050e2bc436286dd20fe0da428e856b23da219c4068ebe90cf27bc4e792f91cd520369e18fcd0bee35fc4e993c1136d0da6673894d0d8500ae700836915160f54015856b1fd6367c34a880d261e4c44474893d001e00346448f9b1726342c470480d87aa00ac2b58d9f0d2a19cc7f58f2706d223c465486f927790f5663b8cfc80572a2c1b488f1101a0b9482d802b261e33aa015cab310260f542d685d325ee24c449e800b001a3c3c3998c8925ce43a47cd838f066e219c015886b0ab211b42e28c850f0e30a4287850d0b32165c7be4ab3877e0ff44988f0f0e6632247a88ab31f3520361b488f1227a20349878ceb263e4c5c8fd893d001e002c00692e70ab20314190846d2622014c17783bf102616b429c480d86d223c46548e770d36354c3dc8315101a204c2e989311e1e43a47d88fef1ea120361ff880d02d6162c68f8013002a11246ba4e7791e239dc34a83550f7139de478836919521be4545913d1b4a4a4473b8c1a99532afc40885d307fd0da64788a8b1b7e1c6497692eb2362404c14391890d2a1a6c75f83690ad642548f6926c86d323c45458dbf25da1c6480992eb050e462434d869500ee32a43be8369277e3f246b99265014202ea7e6c975138627647e68a0ea78725dc50889db1f9a27129e0c9851f8a27429dfd1890eaa000428485250986490a1b4ca8b1d7e46c41b44e6b93de279c4f289871f8a26e2654c69b0d2a4eec65443698b1a167428491150d8a088c3f0878506d132a66548a8b1d7e46c48f6926d1cd53afe75f8a429cd7)) (q (ReplayFast.packedGroup 6 0x1ec4153880790463a223d8cce722f64ae45bc81c38c1a070c32042a781f616040f08585024e427c0908ac5014e00ac02b82a716f2149428e93650c8e138c080877b02aa4ddc847830f127a4b9c44885c4854f00ac07d8585024e465405387b1054d1f8633a867b13fd1ec601487170f610a9e0159231237a03ec8648e6c852f1bcc02f87f504d619020f0c0fb0b0201ec6cd807723c21c641fb881681f7174407d859d0a1241fc2c692310056029c2e98057052e45dc5238a4d0e3213b415381e10f8627cc3a989df071e1b143f04297814e00ac02b85d101f61674284907f0b4248c42e69195100e1c6415391890ea6202c5bc8263234e0a5c8b9908903ce368a403c5d30ba2201a0f0c5d10e320fdc6de40fb81f648c42e985d10b9a029c015805703c245dc52689df09da27cc56f862d21fa116c22e850911261b148de8d7e83c3029c0158057246217348ca85d30ba207842768807927a4b9c644867b22c90786053802b00ae03ec91885cd232a16b4403823521fa116c22e81e10ec21dfc6da41e18ba617442e681e1127a43a448692e683c31744284889316f218f408f80730f4e0c5477881e1055608a2449c7190ea60a9c02f811f26f24afc03942358a4a1474921856d017202d49b2860b0c1a221447c82351125201e918802b0b9a029c8ca880711b9223e33a888e91bb28d44ff89ed135619ec447c32f1779201e63291730d02280207dd2310ba61744053802b00ae03ec8bb84ed15be174c01585d101f645dc05380570b9a2b543168f1b08b641ac039462d8a4a14742b680b9016a2de4831863e89db1c6441182ad231103ee0159231237a00ac2e691950ba6174405380fb104636fc49e8bc925cd03ee2e680a701f63c6c87e906b09da116c56a801711be243444744ed8242029c0158057246217348ca91810ba6174446e82e507ea0b244a78df119d6201c94884ed0a1218b402f44ed88ae395c276923291bb00ac2e687a29123296c33d8bbc8c5b0a9c31647b18e3235545c98675127918b68c4875310164cb431640fb8b9a00ac292851d0ada03ec0808b390f474654736451f856208c4136875289db0b3c006824323520df2204ca4318ca28ea181d1bd1cd90bde33d918484d310cc9338436847f0cbc3d34235857a0e241978e12814f029c2e68235216a08fc53f82f704d21a24826851517750bde053823523ea208c30790290b9a457c85a823f14fe1c6c01591eb0606168483f859d17ee142435e8c21233e09749ab90e70ea60ff40b781650ce61a441ab85471d02153c7459173147229344cb82f713bd0c0e65f90b484d342d43078a870b0a32fc0b58a79271d08fe38d860f0b9a4e9c66a8a9d21cd08d605385cd046a181c38886891bfe2f043d1938e846b029c2e687111bfe08d403b87a30d22250211ac0a70b9a08d43888dff04d22d3c2ce907f2026208c918802b09da439c1d08509060610241fd82870c224e2c3a98d1f11e2027c13685472066498411f44ed8b9a01ec23b8a73220a2242204c59d0606184432c84b31fc90c0e6ff83a10b42173433884751a3e35cc3be4269846a029c3888dff0b9a474a11fc54f11b908d60538711005648c48d385cd274e3f3454e90e708ee15342a285671ad62524071858517da00442c690230ce61a447ad915483df049468f40a7814e1c6c30781ef046a42d44078a7f205211e40db866907420a44348873d02d60ff435e8bed047e07d211ac0a70e36183c0f7802b0ba2174c11a8daf11c22d2c181851f04d10c0e38d860f060612bc23c81b707420a2c012873d0d790c0e30793ad1d320a3401240a783de13b43d880a70c0e1df4388880f102e1e8c335882306061022474d0b30f4d029e3d884ed014e23a48f587111d19029e3888d4f0b3e00ac8ca84ed03de203c41180a711b9102640b8a73081218449c748dda34e2374542cef10f4d102640b83ff14e60a449d440a789da1ec43d181ef0812029a3d1c0791509102640b87a307f607ac84284ef0cdd029e27688170f6207bc0158f9d0b1610240b59187014e1e8c422834721791e8e1ff8a730f45368e58387a69a9f13b40f7858119ce32fc87a4a6b956629ac0384b078a0a1a048b14ab38c22184c03847b18d121ec253cc63700011ec633984ed03de1c44348880f10461ec24a0c07902d60ff468f858b002a1844222900e8f6300ac91891a722f22372276c7b10d1213b23d8d2310e2200ac8ca85d30ba207bc8d387b1210a1e8c53c858d20fe16741538509128246243a9880b04c60a5c0f98ab3140a28e43428996956738d43d38991064e270a53cc5d30ba21c443d8908511c200ac91887a303de147c23c866f03e63afa28fc043002618449d78e8d0cd6490c2c4843f03e6147c095912f06ae15b409d81049283469c8ca88e1231e088c52648e190463f023d8c02b0d2207bc3d888dda5fa28e44cb89df136240fc4f947b18ce600ac8ca923122e51e8e39381e90cd6197e3d8866e89db17442e98b070c0e368c22d82688653492c4eb41ef89da07ba11ac5d10ba623720f7c7110652203c0f78e7507f20f9401593a7194a08d42c691950d12469c7e691390ce61e8c8aa449f8c2229e400742358d121a442c08585158a427c090836d06f208d430990651282400444688f51126429c47c4235a13e23746a784ef093e3e9c02f908f0469) (ReplayFast.packedGroup 6 0xa6c1e186a49a6729f44fb4ceb8ee63f12670ccd500f60a24605874e99ab39149904cbf94322f9c82787bd122a0d6a64ac77b245131a601589d498c726dc044899c9837131c02f4921924243ba5f1c43d231d2f1e36e8e7b0ea12eee3918ab8969f071455b4b3987ea204a597c727101d2c2e0c2920695bf0fb49204a938e3248ba543c44508f129fe50689c1257a27aa539c39519e1236e87b88da94b7049c68f49418dda1d4a47cc6070d1219a232bc657145523c6256860f053e231c74c895d0cd523861f788de90a321444e548df9046318a46ec1a103e922b64118bde914b06640fe48938e224042448c681140d220e12f824c88ab299c0f5886b11061152435c1eb01b9202e33a8df8900f181c74e47b1956e071402f45bb8b7640320cfc19f03950e2e1c58a988f5b1a2c3038c7e8e93183c349871e877710c421b90a504de05141dd462d850e46222ffca2b0cf627f22f4c7e11402174e3408a348ba326f46728a168b9b0cbc59f45798e8a0a0c35e40a7814e162a296c24d14d907b61fd81ed05960c4a276c2ab246d123e9458a3486c70a6420942f794c6296c4d842a787f6447a129d2351c822592053c4ef088a347a004c17f0011028e303877c80130c84004409183521df2015c0910e16029c0518253027a123c015413b854e1902015c02b02760244051915f149a1c2c12982f720ae0d9217bc02b02760244051915f149a094c4ef82f70b1a2cba17bc0910146094c1b14161940e285c5b48a3a8277094c053802b00ae024438580a3091e04ec6ff8a7f02c211ec17b816f161505863858a87095a168483f8fe517ee13a40b042f78122028c3858dff014e0bdc6344365993e16042c284a702362fdc1b2413b81221c2c053802b00ae094c09d848f8c121b5c5ed8c0b0c821af4153c75311420aac546413b8056465404880a322be46f409d82a686c7327c8f591e085ef29fc14391eb197e16842ce8bf71e010a9e01591950122028c8af91bd014e280451a8681231d094e053802b00ae0244051915f0e164154129805d0dba14243a982b11526205a134c60926c1094e39084ad15da21aa11acaef0b09087e2ae8b3e8147028c2e880a70056087c6d6805709d908ce2ff8f3c843f0244051821f005617348ca80a70ba617443858057201213b4973893d05ee322210fc81d1d7104ae36286be814700ac2e691950b5a029c0518a051482285409581e18ec232aa095c02b0122174438580a700ae028c6d688ad246229340f085cd0ba6015c5208233140a285423689df145e465423f9181043e04aa119ca050cfe19dc4cb8a390556182436b8c0b0ea5087e22689df136227cc1c78a0500ae1d2459b821f091d04ae5029195178e18b451c86770e9204aa10fc9f309fa17a43a990c70532265c73884128147029c01592310b9a46548de80a3179227944fc89fd15d2268a0f0c5a120fe16742bc8bf70a12058635f825d0ea504ee3f0918e8257486c03982330a4903ee33d87ac814727bc5088a2b15d226b2048c02b02c24bf4048802b02c2291c0f08a4d0f8603ec4f9812b13be0e3c82b802b014e16042c28959022215340b480a321b637fc1df836282570244015816103c229340538a4701f6015c095858d20fe16741538d6e8257029c2c08585158a4cbc4ac81270ace153486e8948812300ac0b092fd0056058411a81e1149a415c0158161046a277c4d882bd03c246f44f98a4d071e029c02b8a2f12ae234407d85810b0a2cdc2cb8599043e18b494d84c51b3648e4290807909ce15b4076813b0256017c5bc809104a61d4c41f82b110aa265c00e8e7105b904ee01580a702c2078411a89df01f6161452691bd043e015c316929b0a4215b42c089f3023e04ec831910719c644bc6bf8e8f0d8a370211ac1610056078411a858d13e6291c8d18a4c846b058401589f3014e078402b8a47149a1f0c07d85810b0a04843d8862d1cee3b1a0f0c0fb1036377a0b0c26901f6029c0b08be11046204c70083ef18d1058601581610b3e46f4134858d01f6029c0f0852d2362159c9468a43140e26cc682897c83c300ac0b0859f237a09a42ce907f0b1a03ec0538057046a201c1538e6d03c23382153cd6115aa0a9c9ab860b08b64d820f0c7c316de07844f6480782c2029c2cf8a431462281c4fa89b30aba19ec452423587ea08d2181c4fd192909a60b0859f04d246c405380fb027a00ac8ca859d20fe16348de830310460acc4038cf925a9201e4118bdf1486281c4e589b30cf64052181d1b1251a4572134c0fb100e09a2153c1291a664a242c584e70ea609741338d1684d300ac8ca81610b3e41fc13483f500560c0a134c02b01f60c0c11ac2e5059243247db87190e2e049c67541e18fbe1f6c679934b2339058607d80a70b0216144ac81e102c24cbc2a68567014605a4674894921b642a486491e119c6339a0b0c0a70056015c0f080fb0b0a1604153823510462f7c89781612536366c92a8be30a42106c15a841f0ada010c082416181f616148e588232462161440a871702c24784292851d0236138c0808268846b00ac153823501f616046738d9b09ce131422092392462465405380570b0a46f49268bff1ce6338c3be90a9129a047c3a9805f05622a1211ac02b2462029c02b82a7046a465446e8c6518350a9e053802b00ae03ec2c285810242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2216265805d269900d6415888d006a33f48744035a5ce221444684051f624eac49e808f001e00340058035162a3e6c4158ff9259e3c3a446c08f001e00340058035162a3e6c2028fb1110a4eac49e81d70f3619cc34a92e7111a31c45b490e898e3003c006800b11752216047800f001a002c01a8b15110a171258ac69b16292216442911091531a3c69648858e6620ac78f8f0f0016003400788bb21d23e6c2028fb10076023c810893d0d1e19bc37c8b251aee3222202c00f001a002c2e2840510563e4c446878905c637ec3478ce9011e0d1418883eb16ce4d6a202c00b001a003c45d90e920f23c3c399840500564eac784893d25ce142c63844058e66002c006800f117643a4674808f0b8a44442028349211e221447a88a915160c4c78483bf0f962d0a442c7870f820b94442508f880a0d24399911119d2023c2e282e5001e003400588250f6632246b487c10f0e43a4442c795026622148038b85062541e61a58405103e3c9a202c00f001a002c99382c9080941de3c3831720ed3f76973854f001e00340058d691fb9415e2e18bcc9fbb43a42a887329efb1dfc59f8b131efa24c2589d18f0ce60c54007800d001600d40478fdd127a19f458988889fbb0c54007800d001600d40478925221a2222492c9250b893df659f8f5b865e171268bc6e91549304602c82411ff52f764148e4a976b15748c74b1d93ea272c3cb89e1234237b458e8bdc81c7038c83c868f20ad038e0718a4310c60d4c5da40e381c62d561a98df481c719244e589f5146229444be8f7d02fe3f747ad92d30c92272c4d989f5062e0f346088b5501c5304620185cf26bd038e608908f1912091c68b911301c639ca847c4f5266130462a285490b9e172c4a48ce918222ad283cc9cb20cb29443cb9350a0c7148c2688db2a0af28c47be85650f7a0d545dac68f1bf640542b28bb51b3e148c7ee8d3f013940564e58dfb12fa285c5188f7d0056377c5124bb58d1e40546fd8bb50aca367c7ee85650efa3954050911308b602725dad015136637ec3038bb50aca367c04e4bb5976a367c814cf7d14612ed650b897d13961ecc5188f7d176a408e3888cd6a02b02ac4e58999062a25f41aa882b19fa1edc50b854f018a446450348a5914a08c27becf7d142d3f968c48fe521f12ff606b80d3273a00da3c5c6690f164e2a267cbfd272e1c542674ff38a8605c463f4ecda73231fc0b885489d93181c7f98bce8073299c23a81eb0d1a181c9c2886b1d9a00e41658ccb1d924d22809c3491c2d40462759388a01f20ac2b583510e0e322c3df8005143228245228695133611b442f8a3c91cb07744724943928600ac4af50018f8a4002806c5b90b5e40064e6802b137d3fbe6d9852308ba16aa7f2c50900ba0ada7e6c0590b550e3637c8d5887170e341c54d2f9a5e27c27becf7d12f93ee63ca8538901b20344f54f7d93ea3df44e54fa79da629427ceca0d142e16445054017802e28327bfc4f11ad5005e2c68a170b22282c8c18ac5002d3df652891511f462e5a5f4c55f17d13d8e308843f1fe93d6e5289035144929fe53f89d69e7b0efc1be83049b1311e486a807b1b113a860fa866e860b3d8c75083049db73b6c4e54eab9d56294275fca1d144a1b1c5104e7f9cfe282a74ec9bf079a27a26c4c71321f132864b78a0d1942279a5a8cea116a12ff69cb8bfc997b181c7f988f8872725f44cc89f5072627823d6c07b056d0a6647c87130f590966044923d203d081e7db8cbd06fd05e674e85ad15e602f475f40bb938216cc4df409d8aca0274290852309a2117c009843f1dca038c0b88544813b15940bc85ad21722bcc04e9113017610fc8d741799c0215943de8315069e47b405584e31e02362410389f512d626e44f582bb05be0b7412c8f3d0aca1ef41a789e50abe38044fa88b311ee17b40bc829907b204d279ec58d0b22413c1ea89e885331e5c2b287bd069e380483889f4840f38042b287bd062a0d3c05591ed1e02362402081ff040e0e7c518897d139605fc15d83cd05be10440d682990456073c5d14207a5b60b7416c82bb256e06ec47789bb12ce27040bf855f1cb232b41e883cf10de081c4234d89936626846c4899c9e0327dc4da89cd20ee294274ed1a11d3a1e5c6f64ebf9d7e1e5c74e4e6d9cda3f0a61cd0a118720dfa74ece9d13813afe6a98ebe9d8f2ad42034ebf9d1649c474ec99d12ce3a664dc8f71136d39062b28dff1c8239ca745c9a913d627041e693369d0316348274e7b859e41e2739c5651efe2bca720c5651c8239b603c817116fa42e2720cfc301c6148400985a708bd380634d882519f937fe2919113013a004c6f8caf324ee15226efc0c50f3a155469b4be585ca28f4528878517ca293c3408c0924052f9615d8a3d14a21e146ef8be5062e0e7c16d81b91bea266a5f2c2e51bbe15ac51e89f7191600144158a4517ca3134383846d1431377e51e878906a60d441a5899b13ee27340dc804f070e0e7c5288bf3147a0d4c4cd835113ee06e43c4834b139a013c1cf882514a137665bc81c300bd36f60cc8f4898730b4461c4dad97d60a740578a989b4715ac7dc8be688cf119c2358a769ae71a4c3dc4d6f93a626dc4cf8e0b12d135ae0b885da9ac3181c5b28a6707d22b626aac77b0895176e2ed802b0bc10aa60f482a9045d353e230862a8d4b) (q (ReplayFast.packedGroup 6 0x15c31f45e18d8a00ac2c08589036a178427584f906e6135c35f845d2213265436389909e3b00ac4cd8eef1de200a44c0878300ce26142c6910913321f04615859d1de23bbc01489810f0600ac033898507be0b2461881210b1a263c4cd8315066a258c7a1898b0b72154c02f82b31e3a10ba884c829221146c666181dd1c8546be37c8e3ea353402438887171ad63bf26d8c0bd1a6d15ce08885729963326c6588db10015468e4d28ef50b7200ac4da415581a205543be518d82e6176a670cce104ca0ada625c6071895461e38b800aa30b073c886517789f2176a8b4c5b318e93be630486d71df11d6e3ad8d7aa1f74dec55a81a705a30b440384def83d61a446f7884502de321c87d90d70c2619bc06f80d121aa010428f915f839608b2818c3472061349600a86131e910d8e34d80ed12be247c46c934720b60d24528882b141201043de89f70aca2f9c1cf8363147a3494522914b08da411e33b90469a4b423c6278a4a86c7416c519882b13ee05fc9a38a51073e1a6c1a480ed008245741b18a51073e457c0d6878715f2278c1648b911a49457e528839f0b1a06b457c82d913c602ac69a86350a490d8e1b18230a2bb0cd418d832d149e27344fb882b20b5455e0e78c3aa2ab182426d8b911e9a0b4422d8070a23f34fc7a6510da70a19b47a491e326d94416386870f001522ee03c88ba88a320cc2288a989ca31b5c36c83bf0df21c3c38687090d521c2c005816b02e644348c98e510b164412728c70b0d8a394488f9145a4d6278a88fc6d90e1e1c2c386800b02d61aa40b986c507c6162c7ba8d331369394638587090db21b5c387870d00164434728511986a601041154e518df21f048c98e50a21b1cb4395910d238233f48a5510d877e1be41f9910d22320fcc74b86f9077e1ff44f1511987e60efc36286f907d244348f6921707e63a5c37c8e50a21b29448fe91a10ffa2942882cf7514a2289451888058b662012727c71d1c9d43de35e86c3099212c287ac7b30a8d43be40788111b7e05cc00550e986822d9a873c4d10a4540be1f8902ea1bb02e40a68520a1b7428441285a72009434623b939921713b4e2b5825a997f163465f8ed2a19f377c51350bd9502211285dc38306fa05ac20350b587f20fdc0054c9f8bae002a05bc0b700e12b1664f8ac500e1319e1248c668e670fbc1f687329fe715247f98544a167455c0054c7fa73231fa719c60f09923ba471950af93fa16cc50450ab87c6002a6d5cf370ce20e8403ac1731b5501ce34882b5045101c6038807500e6002a719c6a90cd100ee01d86d9215500ee384869100761d3c3078c119b2e1aea01dc6910e12183c85786d90d7a1aec7c1866903ca111401d8c1100ba4ad44ae4c118d2242bc36c860f0e121af435d8f830cd207945a59387001638cc0e7908f139a293c41489f7064600a402f8c111b8a278a719c4450076016c02c81171dd225742d2932b0b0a0b4471950af905a42a4855c6d7147a3d045198a4f1ad22822854c691056a429e84f87090c1e1d4c52a8668a13f1c2402d86db0ea6130c7f550958236162221ad0a507c610d2847c1eb0d223e0a3dfc3510ad21efa452c69b0ad6416c02088a5045d41e638a8713001540862e18a24a00f183c38988231aba328c27892af21760a7a7c1c60f1f053fae3078dd49fbb29346ac8a4e9fa7208417145b78b2216da7d8c77f24053eb634092029f371a1c90145618ac21e9a7bec55d0f4d3d6e00991129e1f06640fa4f09966a0ba413d4de389a205342d54dcf93ee00ac4f4403990d600e40f58a6715b205bc18784751b9d35a63408bb499d3175c2ea873290f74cf434c886b0c0e4ec4396887a991341fc7d6487b8ef621ec34c8c7188b618fa637c02f006230ec47742818ff60a043ff4b3b869a2cea5c9c6991f312c4e4ca8349138d25561fe800a927b27a44c6903f143924c65ff8925902213e440944d389a6147247ac45f0a4522ee03d84069007147429084d318dd20064018765100122364108c97193622267e980348eeb16cc46b46538d064a0a2e2c6cf07463852005c00b1f3600d48bb8fdd124913865ba870309c2194a006c3df1111002e047800d001e002c01d85c51726101449e87338e6600d48bb8fdd01f64b9a202c68d08091cce3998931006a3d6c8bb45c58b8a1ccc498803522ee0cbc3c087749113401c1894733806a45dc3998fdd162600d48bb87330eeb3f743d34733806a25548bb44058c0e19b214cc03522ee3f747be4035a5ce003c006800b11ea2e4c3998f0f006a254444440358016003400788bb21d200ec47a8b93053224f423684051f6200d4498888d22221dd496e4733801a003c00588bb0e6643a247ac00b001a003c45d90e918e23c3c399c88d222210147d88fdd001e003400580c50e6623d44128a8b04f63c22399c88d222200d449884050e663ec2638c88d222200d449884051f62003c006800b0ad635a48748c71104a3224399c08b0e6531c6005800d001e15ac6b490e9080a3ec45ac893d08da3fac42f8f9a96d30ac496a488d80563c24005800d001e22ec874850b080a3ec47ee888d17261a546cf856b0e663c3c2d78a9e911b00ac78493ab127a002c006800f117643a4236850b080a207c7d885f7111a22240288de31e1d22369d5893d0016003400788bb21d211b420292dd1f61) (ReplayFast.packedGroup 6 0x1eec8fc8dfe8a5725a42af89d6891f26044c2899b0f12405a20bd0db15161fcc3478417091e27544ed89d3182e275a247ca8b0fe61a6c434848f127a269a247c7f30d1e1a6c434929510d21fcc34d852b082e474c412806f1e4e123c5a0901115a616b4655854f0ab22a3a5a0c46d07fa2b742d68c8520a215444b9448f90d21fcc34d841723a620940378f27091e3bd2547c97512c63ca481f8964891f39342a8855912e5105e3f9869b10d22d02037c7f30d3621a424790db1682123c3f9869b10d2436c20b9257091e1fcc34d886919c201bc2d6868f21b6105c5458bcd1fce1be45478ef50b86481a247c48f104a3c7a20bc48f104a3c7c3f9868f21b628046708c35082e2912670ce15091d30d63f9868f15163384037448fa1b62a2c3f9868f10d230d45008e41091e33845228b25082d30d690b85f71aa614ac54587f30d1e21a4720913d186a26fc4db899d0fa6472261ac7f30d1e21a4720913d0a561a6c61a8989131631266ee8962986b1fcc34788691c8244f46a981d7189227e44d18c3512d931263f9868f10d2390490b85f71892486e7e289a498931fcc34788691c82485c2fb869b0ce606e418c8c4912d240fc5928e6a9893075c62452178fe61a3c34d8869132227fc51a89c312ea39047fc8a0e999b002c06a83e91df9215e42b9009276e1c5c6b54417882e1fcc347869b0ce621a403785ad157e2e8437c8da523a629ec6665207931a26fc50f8a2713d247ee31d89a69d6b16342f6452b964a14ac75a8565104a21a43f9868f1e4e37fc86d87bb23f339cc17d8bf30efa374c83451e1942231845094eb5a1b62a2c3f9869b10d2474c2858a1d131a269c4ea8cb9a07e27a242fc0c3187d14ae86d8a8b0fe61a6c3478869164a32e470a8bcd0a1601bc50e89fb131a26fc50f852b10bd38562b58869104a1eec03785ad15e6151407c85210a46169c7954cb98fe61a3c434869b21b62c945458b511c822f364f389bd131628445a289d296a31dcc28589fb131a26fc7e28a1e955b26f428589be891f2c94037c7f30d1e1a6c434848f082e464c55689ab1322270c4f68a3500de28f2556c7f30d1e123c20b8aad138a27bc52287f30d1e2a2c70a4aad8fe61a6c347848f082e464c65c8aad130e26e40eb831916a2436c4e74aad891e105c65c87f30d362ab486d91f8955b1fcc34d8d110d1e123c20b9193155a436c75a4aad85760f345568a8b0fe61a6c5e6898c99732a2c4da89a7133a268481a89a88c770aec18c934e891f1fcc347869b227a436c31d90db0fe61a3c34d8869091e436c3f9869b23c2436c3f9868f0d3621a466690db0fe61a6c65c91f9937226744c1903f136d32e63f9869b1516436c23685f725ba26344c289810a1632e2247c48f13b1474e8f08a0e96832d044ff4a8b904a2a2a8e5c9bd14f626ea8d8c9d30a16472a86dc82521b62fca802cdeb00cd3c6637d8a7a9deb26d451e89e313ee40fc4cd4b41934627444c4903f13c9225630893ae8fe720943db87b9062a474c44a8b6d23621fcc1d98387200a1b6436288691516159477a8b411e3247e28f0c9a52436262a78cd1e11342261c4e787891e3147861e3899f23f6261278ec9e9078e275277ad1d3104a46c43dc889516da1fcc1d987b70ad60d54172856515160c5437886d90d8a21a477a8a1d1e16283c51e8e6313fe142c54982b71e3a3f94388905114693bd654591e11dea258c4c6898f133626244c585af0a162a4c15b8f1d1fca1c4482889929deb2a2c90389b5134e26944d48ef512ca268c549850b056e3c747f2871120a226b2903c7f3070e40143c481b919da475431151e18bea36942fc8a4b15261c4465293991fc92d0672187f91d46478490392171682486e4e9903f13cd2d067218b40a42f28a45a18a0ea40f269c59a89a4a3f71e240dc8ced23aa309a8f0c98f1686262a8eac9850d0a2742559c7690ffd02a605480709083210455951d3904a46c4802905b112a1fcc6c986ef10d2331a8e5c99f13a6276465989daa3931e243bc4cc78a4a331c8348da8a3672a7c4b251b1912a46a63788d18a16320440b9880ea023002c2ed8719157d3c767238ad281b705cc408403781b600da721d0b113ba1f4c5104e15945640d450f4db187a64722670ca110b86287a44ac8250fde1fc40a685a725ae017a434c8250d2a1ba443487b90fde1fc40a68267084a017c26884cd0fda08849a648698dd21a5441287ef25264b52404ccd519c2190231cc8211931062603b81888bc3260419a8963063a1e0c7788eef062a00a42f0898d0c722614033882307d622544c58a93101221a244ac3eb131e14a404a89991a7a22548d44639931e3bbc77883df062a260419a896305923d0c4c585530bc226340148db1218517864c0833512c61e0c7788eef062a00a40158067130a0b241ef85e101a20c322f0c98f0056266c7778ef1005226043c18067130a0f7c18a833512c60b247a1898b0b72154c78e85e118620df409081270c7246c44ca91b325463854159823d001641e4721849f000240443a951b38056266c63a89928c730f7c164863917ee2de44c88e1518ca264a70ad2a3061607c412645e19e3a00ac4cd8eef1de200a44c0878300ce26141ef8315066a258c1648f430f3e0e1c85283ab1332385436285e1094e1314251899500e21b1c4c88bb10c1a))) (q (q (ReplayFast.packedGroup 6 0x413a6ccc6c70f0a36627d1c5651f46185425792a50b4241fc6ea85dd220a44ec0708af29f47166c2b290cf01be2bcc2e5847a973b3e8c5ce4df586a615ac6fa4e438c0e276430789dd0d8e1f4453e899e8fa31f44721523993c246740158e7c98d331a44f1523787d60d0421847d180561f4291ac6110c264942919c05f038602d208bc037022e02a2918c81910213eee3c38fba882f105c4d64fd58f0e3f52917ce971bd920f63c3883c9b431e246d0506d8ff241b28e3c529238d30763c48c1ca4531e1c16d52258aaa17c27dcc5b91f71239601588e491e31c24478521fa3324d12798c02b1e61433e08e92449b631f246d84f638116433a2e2c0151ec508ce3cc82328b771e1c2e2400d85ca0032004c555001115e63ce85ba85130a242bc4bcb85962f2a90bc123273d3fae3848fea9ad31e046b44bd98f2a2f6237ec79b0df940be3c192de9a5734ac16842cd859240ba096c71b195d0476165812c80e304740384117822e01c2091c12300e1037e06f8070816702cc03840b5816a01c2094c12900e102860508070814b0294038409f813e01c2096c2cd00e1004e009812c8023004409640e580220392075c01101d52eee03d80770bb62eea903ca25146216bc50b51f993f21e6450051e5a73629428eeccf313513b867708544992f208464b880f10261c841f78034a3a728c44fa817f12f92a864108b0281cf2a840734255817209528e4c9cb1332285c4be8ff9140d30a67ce8c28a38f44f491f92590a6a32ac062896ca35727044b98a9f1419170e2e189bd079a279a4a2c9450b3601c2295c52b13a131ce639862500e1047e08f8070a33b4bfc74b89e0a21f3b2c8878aec9dab2e44168c2cf05a132463fa8647070e32426f3ced51bcd3ac63bd830f034a402a068c0d501a23ac2898ccab0ec2463a88dc0b90b421482889c0d91ce5441e2b587bca1af142c65944e18b223472104c67903ae08247f0911b09c24522677c1d7063219e46774d01863e0aec6804e4b81b20d2c16480430215062e72583ad152234643f7410b861a043408582510172062a825c56b1601405e2b587ba81a7034c86b4f8fa1a2395423a8ff29e6f33cc83b858d1f1d3b2600a84751d912b661a585691a9229a423b8dab02e62b643bd93289b5731cc79b4ad98ad229a423b8d4902e64ca456c82cb059a36aa7b9d38f270a4e6418490e29e8f0cdc7a34f3d83720cc41064f379e6e150c6654ef582e64e3a72fca2b1ee628ca62cc02b00fa458403791dd0d8e1bec37c8e4118b227ba720c69b069e001441582b5114a01ec8c44c599cba3a6a629c02b00fa462c8a5806f22c247746d286fb0e061c1474d846d1952397c7d585510b7232a45a18c530a72056c9ac48638aca4cfc6ff44c9947e280c53d8a1286d347743c2916084430da450b412598ea2dcc2d68461217101f66fd8da9024a01042b2869300de00ac65488631a4a01f48148c590f66088480b804104560aac69282b1049a132239dd0790cdd1326020822b056241fc264805f0e7619ac7a4866d20f211140da473b9c8241a48e344c9808208ac158907f0e76132482584e31f491cee72b802b0e761dec3088f3d1dea1be433790d50e9d1cee3358f490e76115c9be42218442436e9b881cb00ba4b5262cc69321b501f6349834900f9218e0928da9039e07ac2b2806f005632a4835902918b2268443189b498b300ac0378565195221a48358deb220e25ac62c89e6a20f00ac15d8c3b1746368a434c86912ce267419689b8a1b708bc1168d250562072a835c9cb1db640364ce8cff94fa26e2535c9a1079a26d2431c9a5011626a232fc9c1201a26f2092c06f23da197c43187150e260492431c65f0d26218c1a4834f1b5201bc0158ca901c61c4c83c906b14d619b486d8f4894d700ac535816d220e163467f5107a3da1f7c5b58b6f233929ae0f28a6b03df07bc2c59107222529ae0938a6aa02f27dc4da8edd9d5629f2200c40102e90496092800a8cbf1a4c835901700f607a432f8edca0d7218c1a48da90d2600ac04e50178d26218c1a4834f00de47b46d4802b01c6405c3bd86111c820494203913119ce117c2ce906b254944c68f6851d0a46163427182072449049672086130ef601bc0158863069e0d246d480e3195204940f7817310824c6c94d926ea02f19ac33481e5202e01e423c90dba3c63d6a80bc02b23da002c8989399270e11cc03891ab24ba47926d4c56b06a6218a535c07903de39046d48a6a90ef15a406b88769a131a4c1a48d09008201f603e8c0d04ca072a794c66b04361d5a0f7c01300f207ba77acdeb0ff93a8603d8ea09d63127c0384e4d85863da2720c6110c2601c270ac4751d1937760a4826b076932a6654802b00de466a6b9c9f10f9227da670c9af0f9226d2654c06f15152d861a98d72965f204c5b08b2f190b0fe40054a8b9d622a2c5244c3587062ad41264bcda06a269a5d4c0bd18752d0634a8d9e959f2b3c4b58ca912c92b3e5678331065a261a567c9a1066e260204cc7b701321eea547c5d5159d2a2e3e78a24927b1c84391800a87db0fb42eb85d525de002a1f6c82110260fbc1f68acf001521a696492bb134120964fb879513cd1fce30780250e3635740b985db12622ea427a8c8c80df2c94037441792ca41444d2406fa1b6209403784171e4a1fcc34788690aca) (ReplayFast.packedGroup 6 0x109482f866e99af1f5476d8ca70f3a0314644868f19320f8c66b91571a49335e3ea8edb0d1e485c3088ff508c22e3a0dec79f19ae06f41a991169cc740d475f4cd78696445a0ded1090faa28d476d81d7146a03b43ea8e7719ae398c3cd81bc99af1f5488b8e76837b28d46d280ed06a20d4c1a58e6313da4a440de8c990df24584176881f19ad44ee6bb8d6ea22f322c51a8da50ad61f5480b9107103e20ac339869b1bd23aac8b091a50f2629ec50791ef219f392c08750bda3de043a823c5b91e1600ac755502b87de43c2801cf331d553f6683c8299055a1d427d1c4751daf11dc070939d01bd31fe1a38ed681a715242a280d701a631fa7a8c4cd0a112ff623a847717f93b5e06c90bd108a11d408e4e0f856a1d4a6b7cd6f145137de29485b9228235be3638a2c994f284c3638a0e991335bc6448ca7221232641998e7710560c5480b4de994061b1c4ff4da190563c5a6b7cca719120c544cc89b3066639dc41590169a9f0f9c1f4800a9a2702f450b8a31242234da685c82b1e4d329e653899913ea0cac4d94ca7a212342c65389ec9a17442436389f1194f0cac64c4c899912321c884833119334d2c4d54c89933225f419889b2990f25e43638974864f1b141f581bf1db60c9c45ac8230e221d3c2758892864f281c51d86910d1e266473b8ed7064e22d2634c8230e2232625abc7a7149927764ee81690021277693a8169002505ee2f585ed097a05ea381cb750e0640aa4ecc10f13be27563c1918e93a7321c18549cf8d1a015a4dbc691056a26166cb875291e70d2401c45dd835a48a2231c4f12319043e231806f021e1774303868b11e6267c4158f931bf63c5c67e89b71bd2443418a920f22ad17764cf89e111e6043c4ec868f105637ec3dc8fdb19fa47544c28315136e354c6f4920f05e2073c7c185dc92d30d2c64548f388c614ae4158f1e88c7267c23189cf00de278491c8cf288df05bc072446393ae01bc4f0859113aa00ac23188f30a561594237452b88c626dc03789e1021e267c347858d0f6e148441580ab20ee273a237c9d3136e278c4cf806f13c2043c347856b12d2349c4e78dfb0a5627742378f828a57043c295846f221914ae4c2899f13b21b1c2fc852a91e7267c03789e1021e17d4303860f13b201f44ee86c7130a14ae8ea8da088c7275c03789e10b222754087868f0b1a14ac2b28db3209e2b64231913b03e63e0c94d452b821e1a3c7ed89cf13ae01bc4f0859113aa00ac4f1858d13a61e54295806f13c2390c087452b80de1a3c3be811d11e601642958441088a14747ec86691e2e1be44158c5e91e72d5c22088af8a4a147442fc56b10c114ae0da8c890b0210fc63f446f839e35ba207c199038d045688b82d8821f043c6538f93133e27444eb885f130a276c03789e1250a04542a7856b0aca25a44e98c17081e31a208ac06f13c24a144cf810f0d2a217c4c289cf065627444eb8ca71b3e1ef44f1834b12d214ac01f817f081e274c6ff81151ce5103e4e7817f065622bc49988f30b7217b42cc859708ca103c1e8846e999f037c7394ba99bfe2ea47394ca7936e217c4c2810f13b61a54653881f1b3e33f44e8856b199e274a653cca7133d333e7fc8968994f043c34a89db10be26144db81d70f36329c4158cfd13a63b4c4b48ff913a1329e4db89cf060a0bb242fc10f0d32217c65389d30aca367c7d14ca790be329c1a98969069e273c4db89d7173a278c0158ddf13a9329e42f810f0d32329c59189d300de207c41592a6994f37dc087485f821e1a644ed90130aca275c4e98ac713c616e442f877b023a116c31f86d718ea277242fc9d70aca274c4f185b913b6043c63a8b9113b911be1968e5d16e2095c1e78a9a821f043c237885f158f207c82d485f88de043c01589d5136e01bc40f869b247233f48d8446f88de275a2eed28313b911be087802b13aa276423789cf00de278491c8591183a267a25cce730a4511be4ed810f13b2261403789e113a211bc4e9888d13ba342c4cf446f8056305c4ea42d98ab211b428587990a6e11bc06184b8821f275c4e8810f13a6278c2dc82d9136e01bc91c89db0f26276445789330cee11b42a88b750a720e4456342d9821e274c4ec806f2472276c4f18793115e24cc16c882b1bf63c7c4eb8985252225a429589d10b7200fc2368b7518a2026e29885390c56026c42f42d9821e274c037923913c2276c4f1879313b222bc49988f3139e0b642a7856b13ae25a44e880410b7219dc2368b750a6214e41c8862b0136030c61f8985133e1a6c1a4904685b3353c4ed806f13c2273c4ec867903fe267c68992850656400c66782d8821f01bc2b2810f13aa17748f98ca69a9f36644c24ca793c2275c2c889d90f0a48e494645dd93b2278c4ed8179130a19e42ee417980de05e22eec9b713b6278c3c989d903ae17742d68d4f217117764ed89b703ae15944f1879313b2177405e8d4f0a9117764ed89e300de48e44db81d70aca1e4c2ee882b0f76354c18a82f08bbb3abc4f1410f8aca2764037923913c6276c65389b71f46261433c81d7219e043c2e585cf1ea231844ee8e0f254a177483f50cf8aca1e4c3db882b0c56118494b90b89f4701bc4f181799bea37ec4348178994f15946538d998d3642da653c9d900de27843c289db13c617dc4c286791f4627743638d99194e)) (q (ReplayFast.packedGroup 6 0x87c6f4855f19fa3c5c6538df719ad17366b787d507fa1e3473b45578faa0ff473b868f0d8a207c3a78d6f1146154e40f8b2f09d643ba1fecd6f07fa37a46b7821f1ad2458c59f43fd8aba37a214cc5570f51087e36287d51bd2173410f83fd1d560a642a991091912276414c88cf8d1e3f6a2a9c69120360ad458e86111bb50a663ea83fd1d5637a42a9910919120a644ec484189ea13bc2c045638f2a386a14cc7d50aa60ff4755821f194e1e5485e85630b9a087c65385530532184469a474d8aa2386214cc68f08f23234334866f108207cc087874d0531158e64c868f0aa6479c1fe87d51d56087c65385cd0ac632343348e8d1082043c4678ebf1ade2c7e2c88d90919f32643ea83fd1d5604a479f88b58b1a36422b1c553043e329c3ea83fd1d561e546f4846108e613d42778d6f1bee47bc2a88e19021e3afc2c5913f0251154e10f8ca70b9a406c3bd86110aa60d246f743fd8faa00ac75f8a8b0b9a40248f382239ade16446798c98843f173436287d50ac611d408e821f07fa3aac0158ebf1ade164445a91a7119e43c48648222919f0b945388c7887fb158c23a811d043e233c070831303d644243328de907fa32646b781c91a6a043a1fec11d01c20c3418a83fc919f087c2b18475023a37a43ea8eb706260c2c7d183150d1e1a4473b8f3322110ff63ea89d8843f158c23b87d5163e0a641fe8eab119e158c88187d508ee2c7c14c83fd07e6173410f81eb1ade3f94451882c843f158c23b8b1f05320fcc0708475023a087a58fc563220611d408e85cd0d8a1f540f983fb050e3aac58f88cf1f461d4418790f51059233e3ea8691119e1a3c73b4b1f8ac60fc40f98475023a150c10fc30f062a35bc6f487d5043e39dc451c10f0f1b072464c45638b9a1f5458e8c890ac619bc339868f234e480c73b456391461b142e68b1f192a15242a680750ac61f540f9865b07421e34275874f0aca20b2451c5cd163e32542a680750faa2c7464491091bd23dcc33888a30d1e1e348018e76992b323406f83090c2219c258fcd6f0b9a2c742b191e7191a1b143ea8b1f1cee1a3c64c8e150cd219bc0e4811d01be3cbc72181f30a924dcc3d98750963f1f542e68b1d191244246f4877f1f352c7634881eb0cdd233e6f487d5163d158e2e68c8d1bd21f5446780d901be321c3088e15203619cc3478c89234e39dc2b187a8919f17346f486c50faa15344678d4f07d613ac7558a81223a44246448f331cee1a3c415874e95031dec7f648cf8b9a15346f487d50cce233c00585d71d562a043bd8c950cd24424644868f13b12a066f487d51501233e2e6854d0a921f5464c854f1bd2175475588cf15034474186910919120d144eccf331ced233e3bd8c95059219a4339868f1cee40bc4ec466783e64d4c45145cd9ade1f543338e77234e233c6538de915022c748f385cd19312c7e8848c891e652a0608e8475176a19cc34386811502264258ecde90faa199c73b855d234e41e44678ca701c21c44755911d1e6a44222e6cde90faa199c73b855d0b99199e83c88cf194e038464c8d6f0392043c16483f30626199c58f48cf8faa1c4475586f92275154e8f387d51cee154c1978c988e9b0fcc90b45d3a0f20e8433745539ade154c59f43938fc2174a193c55d22e50a162e785cb001507260e4868f0e9a479c41583930faa0a14643870700fe452c8f7428583921a3c1c987d50d8a03b41428ebf0056000475591ef1bca15946ff428581da1f541c98c89057a07246f491090d1e1d348f38285194e15946ff91f31ce63b6c05e8e65146a075c3cd82f083931d348f3882b0faa0e4c6449109119e321c692802b03923afc1938b1c9a4b0e4c3a691e710561f5475591ef0f2a2c7667e8ca6919f20ac3ea87bf194e233c1a88f988e9b1f541ca878706be1d348458ebe8e9b0e4c3ea802b1d5647bc3c9874d0d1e1f4651a86c7147d1d363ea8eab072647bc3cb8edb0f2a329c2b287bd06963dc464343938faa0d7c34d874d1d560e4c6538565216e05e23a6c39506be1f540158ebf0cc31e1c84543939bee1e541c987d50b223afc03e835f0fa237ec21d43938d361e1c3628d5916661be48f3882b20b90c9e6b78c991bd20a167328c171469072640f87d519321b1434781c90e221d3c3a886690cd60a1427481cf05320c9c6538e0b1db63f6c7f243278e221e348158fe4839301bc34781c913660e4c19391070ad60d2c6cf8deb23dd0c9e0e4806f13660e4c3628661103e1ebc59488b5064e0d52330c06f119e285a1c9c06f146201bc644835f0d1e33f42b2881f10563aac4fa8b1d07122b641c941c98c26072403791ed06be21046538d71103e019c75587971db6184c30880df00de35c441583b7103e1dec362868f0aca2bcc2a4866108ee199418984031ba2177c143874d0ea641fc6cb92a490831b14303806f10823b6c45a88cf9d561e548f748b58d1e207c4678711060e2ca43a783fd09d64eaa420c5290c0e01bc172879d1082207c8f74841916a181c6928c870c220d7c347806f1e2e2d648f781011b121c441838b29126219bc42083a0916b20ac45a4d2580de181c76d8ca70f3a32246928fcb116b1b14303868f00de47bc38888b5217e40427e5c06f1db635bc67b91e69a4b01bc40f8fcb1d55335e415868f0d8a335c83c8fd90e9e1d4403d84e90836) (ReplayFast.packedGroup 6 0x3ce26c4c6930c1e1d243848bc1050a0d940054d6f8e121af2682c61b0f3e3b4433a803b14892b265648ab50b0a1624278800a9593049c564487b879e1c043fe463189c6081a12cc9a10c1221ec4f98ca90c1a182c30385f50a3a148c7419251013e18c412c86470d32449473542598ef61b1402684d50de6017c4fa826307060962318c87b13e6182c3068523016a21a404f851d1d062684304877b035a18c43de8355038a34644fa83bd15f230d4087487b8c0e27bc43d867b13c921ee43d89a10c0e27bc306860b13ca44947fe8d0512d521ee4f3887b1372295c14c89e490f71e0c4d048358b5e16e46e7415d8ff220943cb89b910f6261c0dc8ad9159e25ac3b588f7116624dc037868f13ea27ac4f28685007e3cf40e782111f0609d44f8815d0dc616642cb883482bb157c91483a302ba45242de813490f72b6443d8d089ab711b42ac8b8e9a4b4e546c387529a433d34321863f03321cb46ad4cdb85a2028a655c1cf1b86190264fc45b0c8909563458bb104aa376405a4c87901e20441fb85cc979b2f344d089651362267499c898121e6268a5e6c355179a321c64489a499331e5c0334c8986aa3212643c7af12ca26744d089b5173a26a25e6c99d130226841aa89ad12ca268c7fc89a50aca37fc3de87bb0e7a207c00089a9179a26d2642c5651df5314e67989b491eb3f0c90988f497d305241c04bad84c60e025d4c99d1346486c4c04b0f8a163aca4ecc6070d161c447e88bcf042a478c5fa4995a50e2594192899c8a5f1e640eb852f0ca9230e3498b6490af183c69a46518bf20ff47ed91f31bf619cc34785651b4a06244618651132626544c4898b1e32266a328c3fd0bf23f6c6fd91f30aca0624347821f0ca228fc60f89ae83131a3c41583450312215a328c5f91fb61a3c8f985650ce6194494189b48ca319cc32892831359194632889d9250626924ecc6fb1fcd194637d92268bf3087c4e189c70ca220ac2fc8b2b130626ec4ce89538d0a4a0a2fcc9c50bf219dc4dd45f9938a20ac2fc895313061a6c7208cfd0df2472a4a9c9c5183e2672431c7170fa332144094115807e0452363c44d1d01194665487d520d5155e2c88b6e87fb0c9c4e180ed043e26ec1fe835106a626e44c18e690d0a3ed21fec3271376270c4e385f91952087c64589c50cee4034415807f0e0e273478c89bc864f15ac654821f06963c9c8f98c8b0f7a207c6d286730d364244193855707fa27bc4f889f70df61e4c0998a7b021e392c4f345578ad60d2c3de867323ae26b49408a7b1c9626921fecca90727087c53e432793ca29f44d1421f843e37a2111c3d11c41087e6b787d5043e022c73b8393234e2ed20e4c4d120d1022e19391e70faa32a404582231d7d06f65a2810e8117022c653802b03920ff40de44c982fe2fa21fec21f10c6155c3ea8eab0f26159419391ef219e37fa0eac56503a90bee2b287bd03ab0d2c6ff41c98116329c0de821f0aca1b1400087bd1ce6155c3ea802b1d561e4c1938d9905f60bfc8f7810f1a6a110c83480df1cae06a41be41bd8056022c653809d064e1f540158eab19b63b6c2ab87930116329c10f85651b4a442464481d725ba2c3c179409d8d364cfc04e408b8faa06f476d81c91d7e0c9c8f387d500563aac0458d6e839335bc60b8556837b32646b78557037a19dc51b85290faa07248238c751d5506f60de855708da1e64294821f1b4a1f540ea86c71ade072475584c91bee314c3a68ebe83930724087855708da1e643ea802b103e0fd475f80270e9907560de87d120b506f62ab821f0faa44249488651006207540de8c87007e0ff451b894b12a645d4755802b05b23afa4a9c557043e36943ea8c171d7e00ac9ba47d18aae087c6d2881f26e90ff619391e7175a1b1c0dc89531f2906f68848557043e1f54644832723ce0e7c3c383fd037a06e479387d111130b6c3bb8caa8ca3087c948855708da1e646d286508fa31f5440f8df71d550ff62a88d6e864f155c10f87d5064e39dc41583fd193237a43e8854f0aca15ac6538d6f0f3211b40e4810f11123b6c1a2905b07be06246908efc9113155c6f487d5064e39dc3e88565194e15ac0208c8719323fe47059109039e2c523e8cc990faa0c9c73b882b0aae087c0028b032212322476d81d70f361f44653870717511f463ea83271cee20ac5818edb000a44246f48557043e36947e243fd87fa35ba104c793057606e410443fd8faa0c9c73b83fd1d5620ac10f86c50b6616e475f8ca70e0e33f42b280011bfd0ff66b787d500563afc1938e77105616bc1fe8ca6864f155c3ea8d6f1bd21f8419345cd8baa327a2cac5951c4d155e10f87d087fb4bbc5478888843f1f5410f8edb0aae1c4475587970df20ff473b868f19521fec3fe8cdb105633f46fb8ca68aaf1f541fe8e77043e3b6c2ab8eab0b9a20ac8f38d6f1cc61f541fe8e770d1e17346b7882b23ce155c755821f1db627640458ca70aca1ef403e835499af04a405449d98faa0ff473b85cd1ade155c755821f1056336c8f38edb0f2e1a3c6548da923de043c04590350ffe329c75f85ad1c2a42e489f878d8252029a2e6c7d50aae0ff473b868f0d8a1d3c27e85cd021e1e34451c56b16b11e363ea8eab190e35bc3ea83fd1cee087c6f4855f0e523afc03e878d0f530d5478b478d9ade1f541fe8e770d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x26d40158155148a27343768a090042266c527867f09b9055601589cd01a2181c0aa89f70d12167c52889b505760e7c2d085dd156d1bb683f85a1169d0aa601582a8855f37ec01041558d12181c83f85a1156e071401580211736293c303815523210aa636286d723361f6a0aad07f0b424d8437683a7156e116c0e1825f02520b441c140d1805626d45f280d1139a302418b8a4f1bf627da068c155029600ac4da8be5062a2fc41578a6709ee03444fb9269065a293c4a8897e81a307ac53380390d1a353c31280191ed603dc8f182a901a12fc601589b517ca21ac157c02b136a2f9410b8155029641fc28d81c516f2191a10bc69900ad05560aa85a116f1055601589b517ca055498581c520fd055601589b517ca0c540aa8a4f1c2e15ac8ae897e82ab183430586070ef600ac4da83150f3e49a4604833500ae25fc0aa80a9061a0c3c08f8217055e191a10bc02b136a2f9418a81c50426085c02f810508464a4a5f2c02113360ccc52742af89a229e418a802b066a0ccc9348c0912fe266c83f845b0a3614542d081c5055e047411486ed156e069496a90cb061a108c87f4bd7a2f63c6c2c44b9b8d12015a561c127158529ce3488056949728cc513cd69141122a61f0924f094e0e5a3b3c32f24051b1e0a68149212a12bc05445e7a546483418645c3816a148a2a0c0150c2e39aa26fc26b0292017a24ac11d0ef9124e0e081c500be047c5f643dd825216247738ac884771c3c35e823b22690a863fd87fd0b863a7213bc8a100f6232a07fc2d10ef900864da899b0542292c0378a51004228f45f8928280430a840378ca90d2a008436280ff1f26125207fcd3314a1008634a806f14a21e1c4cd80ff12fe0cc4504803f1466008450c855112be247c24a8f9313ee05fc1cf8b7115ea09dc2498a45229619fc03384df07b9124e198817f16e20e7c57a8277007e15443038dc309261134101827915f20f7224ac99b01fe25fc1988021143228244e68deb1ff2031415d8a4505e2181c8c244938d1632ac88642a1892a18244cd8a0901fe25fc01f8a33004228642a886c70dae3be498a8a8d089a124c33f8d6f148909d63478f82832309d43c486d10da620fc421887305420e7c82c81910005125650480211432266c07f897f147a2fc40dc806f0d8e29442a08331007e28cc2a8849509fa124c22687670d8a22a42d68ea30bce2be407a80f31fbe043c05580bd1b46090469589cd152a166c66b48a99412008450c86c701fe25fc5198551171e2734454860f0d1e1c247ed8d250d7922a65198a09004228642a880ff12fe2e3c4e68a51148a452c60b929d0a72289c26d8d35059235e405e86150a2e335a3b3c99b17e228f43b38c1f14891d9e4cd81b901fe25fc1988a09007e1a3c5eb8f828d8f118423688a9148915064cd8a3d03722fc407f897f1412257c46c891f0a823e544fb45419336282401080ff12fe36548f98ceb14890f761cf8f471cb2030c06283dc81ff282407f89cd0ad626d403785410c362f922a0c0ff139a26d44cd8319004201bc52882bb147a1a5476989f7073e1b1c65485410ece28242fa8607148a19fc0eb8b9a8ecf29442ee86408d8f28f434a8ed313ee03fc4e689b500de294477c81ad00d5121e22d8ed48547148428e80b90dca0a8a085d0d311c903fe1a58021008615ac6fb8d0b00de1a546458a51064e452c94f82c91d2a042c86586171a69008602180210ad203fc7938ad9222622e46a48e831056341a07fc0ff04ab01bc52840ff8042273407f900f13ed03fe2438043004226d44cd8c6d253a1d9c07f8a3d17e206e457586c7237103fe2b48a530d16181c6e790d11fe62ff4539858d1b6603fc12a4a738faa29ca636c487004226d42b48c6d0d1632fe3038f8e98db102c3ea8e811399121e4da899b139a282452291930cfe31b451e81b90bee121a636c7d500424a7c4da852918da403c4fb8cf30b1a32fc8278db31d6703e47394c6d99523dd436b86091daa4b349854c4d936a06b41cf82bb245129ce087919d14e500864cd8a0912fe00fc519855f0aca00846268549017a31b47a389f698db15948f94c4d933628244bf803f1466157c2308c4d089a31b4522867f092531b60108c4d087e04742268461133628244bf803f1466157c0518bf1092531362b285230156266c504897f007e28cc2af8cef13ee05fc63640218aca00846268dfe804300842b28eab922a36541aa4c4d8042117422d856522d61edc3de8b7b90560d52010c565189a008485c854902e23f0c831402193362fc44bf89cd064a1594504803f1466157c0108523015633bc5bd89f699df15946ca8dfe804311845198a0912fe157c0104c4d989a23d62b290b90a9205c447a4c4d88c2266c5f8856519de0d546ca8c4c99df159477d8f2b1bfd121e8dc8cef090e3132746c0b50a4133ae4e68a1919d63f1c50c4c6784c21afa553caa718cd3a064fb8a51133628f40dc806a9cd71af436084f3096139a61be83f307e2002a732cb431415398e4f290351375390e6f587fa9c4f01ec03b85db274d388650787891349386e50689c124f226a26fbc34b220d190e32181991e9907262b28db30392148a6f4c8d7021d37662b58867016a041a6bcc2c91d2a35e26e8d171240535e669a859b158a04a416685891e7e002c8dd8d789b9f1a2c7644dc38d16) (ReplayFast.packedGroup 6 0x367c4a189470a9e16442f9403b92761a1c01d81ad04aa3cea01dc04700ca0124031804500c200ec9ac892b05ae255c1db895b0ca6252c16b8957039a0b5c4ab892b06660edc4ad86890c0e021404088fd12be1c4477f866a876f24ac16b89570666011c032804900c6011403084c1118a06e43418f3a85af0b5c1cbc06f12b50b5e49582b7126e0b5c1b1c68f064320ac67e42d78d1e00ec49582b7126e251c49f82d71da6248c2aa83210102020c6208650864324fc49582b7126e3b4c49182d703fe181c88681cf1fb624bc062879d18750b5e18a83311916248a15bc39f06564b6a141c21f0fb509b64a38f81231d082e2a789471f0e257a0e6c6871275013e42489dc8077013c495806500c601840248045008e3784462803b039a073c7c141cd83720214040820b0d0a24ea027c60f03fe2a3402781cd04da35ba027c04f12b624ac0428083050624dc1cf832b08250abe36b8be4850707fc546892b00760b8431e804f12b6183c0ff82830056008454a894501fe24bc499879720710a0e30786bd0d821c74465404f83fe00ec027894b0c1e1b7c7b78a8d1add09c62d985ee809f00ec0ff806f12ae1e04341804f105224dc19c9202809f183c38486d90d7a1aec3a8874f178e0a0c26182b716222f7201dc04f00760956199892a807700ec027c68f12ad00ee023804900c2018c032804500762b04462403b8d16255c339892b06662bec49d89570aba251a010c009149e0084304860f147a291401d897f18ba28ca01dc0090042182430780570c2e09c4027825503ba02d4292852119ce47ac22f8567036a132c8bb8e0e804309c4027825503ba0024527877f136a008401d8a3d1a0a463c9019209062a0cd408e897f207a353c7a1843c807707049854021936a013c0048a4f0efe008401d897f066a0abc901403b84aa013c81e827103ba0024527877f0076286416b8a3d1a0a482408e8d4f20cd0b5e0278021261500ee010804f0012293c3bf803b055f34146558a3c807714a40048be3149d00860278021258a129c12a903d136a09c40048a4f0efe0ad401d8059038a09ac11d8a3d001634148dd8c771aae480a01dc271001200ec522804f04aa0774527877f00be02dc0048a4f0a4228242a78bc884e3266c0278009149e0abc30787090d7a26d454682710ce6190476842af933600245278a450cfa26d4138c77f25650956068810b947a28cc0048a27149d013e36291450043013c01086c502160b4425782550b1a1bd212ac0091132293a085c0210216185430b86ad0d5e04a49b1858882170084362804f0012293c3bf810b048e0f84702837c8217008408586db072d042e1f19111095a042c5a986c306d60de40c0d07f1591042e7288020809f1f547ba914d1d2e00845fb85a102420ea46994021809e185430b8129021600847d2907f214a3cc2085c6150c2e04a43bd86b9094e42941c1404f809e22a408584a7095a4294561800a82172bf4085404f85a20b3c257810a80432bf44724009804200245aa8009009e06040aa8f88809f013c0c0c06f1f4e3dd40108009000a27dc6298a50809f0084004800513ee28cc0aa8521009e278c95284a7095e06044bf817f136a00841b18c2f13990606002806f223602d41db8bf700be0ac4138404f801200840278b5512fd013e0aa8d79001214844e68021001200144fb8321015601bc52889b50f0e3c02004ca33004215ac5f3897f00121a4c15789f7136a01bc1b18a51139a013c7b1807d1c763e0a004c56b12fe00844da8363001101a61a7882b056a1a6c58a82310332436a004c9cd0aca2f9c5048009114a27dc0358254801327344bf831b146600840ff891f12be06b45cd89f702fe002461b846505ae4da420983c9079601a4439818097372e6c0104d338b12349656484af05a122964e688a50f0e0952452c97f063600841a782bb05b60e1c41582b51c822294218404f8ad62f9c519869912fe27344fb8f6301a233dc4f1839f06361e1c3ea8f01009e02ac0d6852519ae116c87e81210252183455b4d0b8faa34fc6e193150d8a466c53e465d888a1cb421f865c914b0a544524ceba40a47041a081eb00e5335e36b8cab8c124c2a53bc91711a229da554c609155131b69cc8ef4989b116c24a4c338f3227ba4cac99513060c6c4b14c2193d23e4c4df49458c1225125f8c7f90f26464c51a8f9313dd2f963078d6e9737001434d834f056a15ac9b34b4f8d224172200c2bb1b6d085e02985c282ab00ac010869b02aa034483f85a1042e01f438482af1b521b74610860f16a6231c6d791ff031a1c7c3be93930afa00d4052840095a341fc8a98fb712922bca10bc02b02aa464c01581550042034404e8a19146641fc0378a51139a37ec4fb8217062a0d4c4bf89b519ee031461989e3077e2b4436e84db04822a541688b4e95a329448cd8edc842f00ac0108dfb13ee0ac40378a510d36441c4bf80410642313411841558056008434d8ad081a3055410b80d100560084568cdf712fe0d8c4da40d18b3e00ac5278a5101a228cc5688b3e842f1a2410b45dd82520e0a0aac02b02aa085c2ee859f14a12d3e0948fb6842f00ac02b8217004117760aa802b0bba18345a7802120fe16744a881c50562010411581fd00f60a4c2848940969f00ac3ea8155148a03445278f41240619ec50445dd8056)) (q (ReplayFast.packedGroup 6 0x215400181931e060b7c1d2801c91e70a0442448ef80062122475c39d1905239e4d2850b134d2396417883a91c72d442368c491ff23bb42fe8978918b285c83b89a4800b001453b417b800a3bda016c02d000a05ea08ac02d000a04520c8c02d000a0642104c02d0411026e002809a85b3001401682d8871700141c54451800a00b42284467805a001423348b9800a36b20afc005005a057a454c02d000a4062288c02d0a2104d60168134803f00b4002801e840b00b410248a5805a00147ca45e3805a00142f140b1805a02c213fc02d000a09fa419c02d1065000e0168002905f00b4417484b805a001453a4849805a00144254847800a00b44234839805a001441c4843800a210a025c005009520fe002883e907b001454c483b800a20ea41ac005187d1efe002802d10791e968828dd48f032e744b2475f93d620d44f3473395fe043a37ad175138d17ce4cc89cb0ac336dc521453b9c6a3d644c8446f861e11bc185453393de27b44c392ad13e1130e36184f121ed0ade15b92388827061406b81088067208c5478032876f27742a442d79ffa0422018c7c1200100b601888fb005a241a019cbe1001500b6485802d1ad2245a018c03111f60b5c4834031806623dc016891711d60ccc19a88e70062238a16bc02d122e157416b8b3f12350ce64148bb10d122c4496a87f70566346216bc033164a23da019c8eb005a245c2618907005a245c29d802d122e00cc4738339176623ea019c2d7121e00cc34683b711c631fc47f88eb120e00b45748916876f00b448b833b11d61e0c2b04033805a245c48588fb0d021e043b388ea80630b5c487802d122e1ccc017c6070d2207ac80d8d61206241e2016c8fb005a23fc0178033120e1544018891f0056240c28584130a6500c601688ff120e154401780331f7100b616b890f1ae201bc1db891b05ae243c40f882b123e23dc47587c10be6240c01688e700fa41146c4402d876e242c016868511f500b641588f7076e242c4758031005a44a22f9cb1f120d0ede48383b70be60d1447b82d7121e2b6447188f311ce23ec016802f0d5b157c7a345f391de0edc18a88eb0be6247c3cb8c6e8be70b5c487868b087b207c67e43b785ae294c48742d785ae17cc37a8b9f0be60b5c1db88ff0dea23ec356879b11de4cf447389071e4a238c2af802d005e0d1421e46f592161bd447386790ebe0c5459688ea8ebf17cc1db88ff05ae2c8237ac5f30d5a0b5c3cd905b11dd1ab61db88ff0be60b5c356867319f91ab61db88ff0be60b5c57285f715b6242a329c811101e467c2e645f3922e00a42f9875f11f619ec57245f3922e00a416b83b711fe194c48f86f511c617cc356879118de23aa3c8cbdf0eff2a4c2e646ad8d5a239c19988ea8d5b0edc47f82d70d5a1cce477831d11d51ab606c86ad17bd17ce48b88f70be60cbc475471d8cf615748b245f3922e17cc48346f5922e1bd42b0c561120d1a1e38586868deb0cd447546ad952e1732343cc9b0e662042329c8fb0cf6194c5c54683868e2f2a329c8fb0aba241a16bc8eb05ae245c3c189070ca619ec47d465385ae245c29d918e8be71e9c29dc55d11f5130e197802918dd0b5e40f891f0f260b5c4858031006618ac33b88fa85af23ac16b891f0056206441089031236241c2db88f685af0b5c037891b11d61e1c3c987f9006200cc34a8067021e240448986d705c23be454686090d82125e2208ed4887b3d1c47b42d791d60edc47f843d123e1e4c34c85651646404c16b443d80de246c01588211206241c47b87c50b2233cc47543b7876e240c2858799005e00cc29d84138b5e241a1dbc02b123e241c2dc8799005e00cc29c855111f50e5e306860b0b850b5e18a8c6e856f39f43e98a2484db468c4d44255849209040918119094a017a105c07700f239a485d41cd90523ae2043c06f1445020e8c484e90ead01a68108a1680c3022408740478b9a1e4201dcdfb13d5006e002801b005a2a6a002c0611246011c4ab856b0076249c002804712ae00ec493892b0ad624dc0348d99125d01a60e6895b073e082a030c069127e020c0438061128d01a602389570076249c0348e0112b501a6136892b062a01a412a426d808e255c01d8927041f1a6c59140698076249c02389570d3620ac3df8e39008201a2105c31725b50736023806f12ad018603092248103184c2e14047928e011c3c1892a808f24ec2ae804680cb01c402f406389ea353a023c0470f4d01862d785b91285011e0238937065e24aa024c7c90ffd011e4a3892b066a248c18e892f008e256c03085ad1a7a01244af404792560c74497833512461e0c4a3804712be01244a380619f023c52024c5ad0b722e32023c03b124e0ad43fc8823246e250c1c385911a3501161649096807702044ab892b0f060184031804700ca0114024803b180219f4136408181020e5a042c56b1eaa22e40b388668103073449b882b00c2018c0238065008a012401d8c01010224ec33f84970f4a11343838cee81030184031804700ca0114024803b1802153c8f9892f03ae24ac18c8085010224ec33f820e839b0adc495403b80760b5c4ab8047009201840318065008a2314341878104d900ee01d8957039a24ac18a832b20de20ac49b41cd839a082c495806f12b6365412ac937073e4b6a0e6c06f12b61a2c04180870ff2) (ReplayFast.packedGroup 6 0x1c2415786bb151a097c6cb8d19218e2d544504b578c0e36f43204b5596aa1fd25a9cb5314992d565d890a096a73b8c2b843398dd20ce2067c17f066e3d1c06780f492471a544914b51869e2e4a596c785182e287258dc9bb12da27f467b89e4939f273c8e38b158aa225b2582ce6d1ce52bfe503878513fd2bf657f8f0d10992bee518878514512b9603c807708f600540fe4ac392fa1e1c4b246ad807e1ab2560c9c30f0a272a237c46f13952a7e60b89bc88df1e1c4ce42cb859611ba20bc95b0ec2105c3c3897d1486281c50b915120a1105e3b089a32346105a54dc6951e992a661c2828b26352a4e63a89f094f3116c7ad4a778aca1bcc8098a7508b637fa53ac11d01be402a52dc4d11e5623d248cc7610f0e259448c89a494a726643c2899093c7207c55f8fe509d643e24ecca350f0a290a4e7c555238d271e6338f229233468c48c481d93f616bc4fe46f38de6116c0ea46f383aa338c66746f1903a1bc437985a917dd266e5b687f4930315cc054495f80ba3f3242cc04310b1256e51887871351255e5128787134d251e03d80772765209e4cc878713010e967108947128a206441380090f021e241d2897492ab33f47008b23104e0d524a5c07b0efa22049c2494794521e244d4494593861e244ce494393521e063c089a0927f11dc39d493b8efa116c1684781933a1e044d2493792e628344e080c51d1524ce2ed800b2202204a497cd190a2a4cd2495ca2f0b5a16cc6228a22924f11d44b047ada69a4b543d68508886b117421a49238ec23f6c4d489a512ca26748d18a9e923f25dc50f8ddf1389246e3038d34899313244fe490793f219fc50844c98cfe28aa180c5210b4205044d39035133a07c4180419d8f6e20ac4d089a31352260422d87bd062a241c782819d015602d42648964922f0b245c891de9227367c071490f8c0e1ebc40f871113b223e42748f288603047418080a8921701644a08265156d06760ce8ad6920f2c043038b790e5a02e405b866b03e23aaa46cc6071a410fee1fd8954919b377432247a3978241e46c1800a8de3207458287f10b4e2c42363c6090d75128e0948bd683df0b240f7800a886b1bac323425191b2232437d88cc836b391c0054165939628ec080c80b148503e6305877c80af094402b8015024e03e42cf81b50b0a2f5c251890721421bc43fa40f984a203e402b801502ca049c03b8101014e10d42d68173159a4c6c3bd86c684d3466c8f6858d04d11b1e0158deb0012466c317921f20da31640fa868f163110d603b812704a20404053802b233603e40b291ed00ae16142c5858d089234d4134c28304c737ac0048a4922a2479402440a7850a029c85c410184a203e40b28057024e01dc08082850b0a162c053858d089234d403b82850056466c8f68b1b0a8a035c2a788e91f65094602b935d095e18540da907f048248841378ffe8203015c00a812700ee040416481ef87e64c6a080c02b02ca03e408041638b1a0a0a080c10123da1e8a080d1b7149e227c5268ead20e103e602b801502ca049c01583e304a204042c28bed014e16342cf859d074e47b4570826304ba03e40c2816303de15341348431105615b2216ca47135e0c744e342698a9e0c5421682690f6a4b52134d19b0d8d03e61f18165024e04042c2859d15c22fb412e82510056167c8cd91ed00f2162c6cd83a70b1a015c00a8175086a10bc18a80f903de153c3d986c681f303f407c8522820309441f18057002a049c0b38269036a2f5c25185250a3a241c8528ae100b209744308101085d09a6128816707c6049c0b2858d0b3e41fc2ce83a715c2097413484348d8f0a0c5ab426982ce10bc2e7882b062a47b48ca907c84a30f8c02b8127095e06d47d2907f0417090457041fb824e01dc7db837f26361b1c1de4057824e09442c2859f05a22fb47db83e3005609a441681fb0482082c133804d0b161df430786b300ae1d42134c12704a216142cf816517da00ac1688fb707c607ec120820b23da0e1c1f9816f0b1a002426d80a90a2e02d460980e284a307ec168817302e2454c13481b483f70b4403c8a5b02e6049c1c28091242d0596128816503f6240a134c12706fe3edc2538ecb0d8e017a0fdc2690dae2a540fd81dc84d3116c305801504a205940938269120e2fb2134d361139e09a2483c01500ee41fc12681b50a4a3ffc25190a1029242941de4251824e01dc56a825120fe2fb40da81731202149448184a3095e017c12681491ffd240e56a8ed5242d240622d8ed521f90946093825108b60b4476a8fe91f6d094656a812704a23edc3bd93610d3209a6152864504de2eb2128c1730d2a09a20b2c12702e62fb4128890304d2015c0b9812717da09444818269139e148c1f983e302de05944808e8f0ad9240e093817317da05bc53c8fe908b61b5c16881c30151240658d80a308ea0b42128c12707e60f8c0b9858517da145c28d82691202273c021835704a1240609385850a2e16843d588611daa07ba134c07926c209a43058a5a91ff182c30685dc91fb04a42c448fb9b3a02a247bc6cf0d9a20ea44fca2f142a450c2d7802b1445215677789971fae27222bcd05713d50e964f68b9d14510b7e50d8f6313d1064e5cb89e6803b15ac4b68973113e0aec3c385511b4e142c1c885c71a6e15e4063878705762d0c14082e91092))) (q (q (ReplayFast.packedGroup 6 0xd4e2d68ea306a620740874353a0b6197c09e875f06be0f043dc831506a629fc444c6a50c3b18744b748818faa24644ad486394561a94508482f931e1a944c54735945a284c352c5b90b5e00240158022845b34ac5c8413d845a00243e086a50b723a8c3af85ad0d1e1a5409e85dd194e29f48d1422d8d4a1f542d6802b00461f142d785910d2a2e841108282819f08b406746a58ce616b4352868f0d2a1cd440ec813101e0fe438b89328e6b28ac51485f7141a1e642d68ea30bba397c39a45dd80ae415426d91050dba09048ff8d2b0d7e17746cb924890132cbc75146a58b5a1a94751868f02791a963478a2b0d4a28ac2d685fd174228b2352c673141a00ac2d6880f0df229ec40e46998cae0d4c4064083856a1a4404186688c570bac31543ef87de2c2a319c59f1cce04846928fbc8c5b11c46f945fba4163a42097c5a71a32167c850812f1cf517060fe8f210e1e1af20c8c191145508b642d8848832319d45de406d9546262a035c22d04ca08ba011c06d00de28944d3819113d2008c6548ebf14f9008e011898d134e06444f4806d143a06e40378a250a82207c38588111272043c1fa806b137d15060438a1a88cb04fc16643c983721e1415d831905b509d602e82b3048215048e8404f868a2d9c1ef804f1861021e011898d00da287413a810f134e021c65c42df96ea026e628809a84eb0f240c8c9a7010f27ec011898d10563c7c4b8803f00da2874342879f010e28943c288bd03720cc416f85fb041a08442e081cf0322307c13a8a1e87971e1491542df804626340368a1d13f61a143cf808705be28921e4c79f010e28940368a1d13d2269c1cf83cb0792313c51043cb93d201b450e87850046263468089be87931e7c043800905923a54011898d13d2269c195806d143a06e4512878513f6215c69a8a1f0c2e0f1450585651c96333c6ff43c5873e16e42a8888885bf4a0c5104023804637d44b8402385be416c4d3862d143e26fc3cd831b00da287416f89fb0cee286c2af80ed078a01bc34d8dfb144a33f44f485970b32282c73f817f266e0f241e5802308ca006c079462d85be286c076806d0d262cac68489a719fa27a44df8a0b1cfe2e743ce800920464cda16fc2df134d14de8278b051b650b7e076806d0a6e282c3168a1f1a1226fc037882b103e0b7c512462d8a6e282c3cc806d143a286c037882b103e27a40048f751a4e26fc5a18349077e3c744fd93190cee11b40e7862a8a6f0f142c68e010aca36cc51280ab105627a46cc9077137d0f161e2805112e201bc34d8dfb20b6289467e87b713d226fc505854f05be286c0bf8cf7187a14da1e2c9a700de20ac40f8a2513d20a766c88008815f15948278e830b5501b6057806d105627a2036c0af00da207c00442338ad2404c021808480db102c3fc8bc71eea08cc34a83c500da269c14e8df7137d0a763cb82ed0ffa073c37c880680db1a54119829d131a287c3168ba5134e0d2c036462d88161fe45e38f7504661a5450d8e65078b37dc74e42ed8f2e0bb2119c29d178e28943fc8f75015e1a541e289a711b208cc22d84ff8c0e12521e2cbc70ff225c414e898d143e1e4c4d3895700ce043c0368ba714421bec2fe83c50c1a27ec53b867f14f6282a231c60b0c1a2de431980b700e21494026837e878b2f1c51289a71fc6287c50d8bc7134e0a744c687f90f26255c033810f00da2e9c51085fd0df61a5431f89fb007e157c33f8a7b141639cc1c7c0bd1e8d01b63c9840b137e3a74036429d8d322f1c3fc8f7508160a741a48b231416286c7518b43077e3c741648b911442396c63a8a1e853b25445e38a250ff23dd44d3823392e226fc6938f37141502be3cf8087053a25c411980af175a289456d82df14150a7614e904b143d0a76971898d175a27a4057800923f608ce119806f144908ce4df933d134e1a544c680af00122eb44f489fb19fa282c72e86c5101217d43038609143e288433f8f18815f1a545d98bad13d201bc51282330a6e0e3c50d84ff12e205fc34a87b9062a367c2a78463144222f467b89bf267a26344d389fb17d62bd41e286a508ca02bc14e8847107623dc2cb8d308a6f043c8468863101d13fe34a856b1b3d08ce11986070d1631b45944233943e16b427f8695046617342ea87190c5a4baa119ca1b175a27a40378a250d2a367c2a789bf0f36118c5108ca9117a282c4fd846d1102263497189a712ae25c473f82bb1c160e7c0bf8537046607643ee930d0a1e20bc47b488194163fe42b5897089ff16b427f810f0e430fd440884f925da253c0b8816d197513fe99e898d14362eb44f488bd00de1a546cf8a251e0e153c4d38acf071e25c40bf83c50d4a2bd425d85f113f622e427f884a88c7182436b87211962118c5d0472191021b5c30489bf0e421c2c32948818c121a2c012c0251ab91c8650d8bad13d237345128a1f1102203c409872112660fe40878cf7168a25c4971898c91031b5c30484638e16204423186ba8cdb1a2c7e98e391f8219b40fa888115ad00966368024978f1e7c0434bad8d2a1ee41a88971081630845d68a1f1c7226344fd8ff9176733f45054bad9c721a2c171906f06a225c44df89a70c0e33f45058b9b9c764432336c6070d16443433685cd18052e4e6aa82d0971b01ec03b85da9717131c791881096ab1b7c30386890982) (ReplayFast.packedGroup 6 0xe6630393b116ca299c32e811c86431a54190892913310c8617d89f503fe0b9434a8a31047606fc52883211486181c825910d11b2171481a8947144a3c3c2b5911b156d0c864d982bb05f627d418f81ff037e29441e682e50c9217ca17dc2fb1486181c34a8ed312fa08ec50b8f931bf6272c5cd89b285f71a54769823b1f2637ec8e4423b84760d8c11d82fb0d2a181c5e0856512263fcc23a849485f708ec1e08a31037e29442b48ad91b2a272c4fa82fb206a021a17dcad91b9e15a46ca86950c0e2f0402188771fe64e745fe8dd884770f044cc86951462281c0df8a51148619fc17d8569174a096c1a589f513963bac81a8a49144a182436b8bdb223621dc11d800a85f71a54190897d0d2a27d41cc86951462281c2af83c113320bec73980bd26750f0634a933f1bf60e641a48b22873315944894365851623721a9c3f51c6106fe5188a0706a6285c2a8802b0046142c9038db5037e26cc1a98a17103e2ca41df8ac716c245fa0dfc365103e0e641e0830716521ebc0df841b1c8d0f061a9881f14861ee47ed835123910e661b28a31140e0d4c50b85510056008c28592071b6a0e4e3888307171a278a1b2ca31140e0d4c50b85510056008c28592070d1e36d21a9c81f07da0c5c1a987170e32002c2e688130e960fe4087843d0d36488a1a9c3ed062e290c40f8abf151e204464385cd07f60a1c8c4869b248d0c5e40f868f0e222d6417e8abf151e175c29e85d285fb207c59442f980ee0fe498d42d38c16110431f42a984da080c2d682a91d462084744810f045a0b4c10f808885a709b410185ad05523a8c4108e89021e0af403f822d0e6a2d4441783071f26218c89e865f132a17f40eb8db7077e205437c852f120e193a154c2031bf600ac004826d045a1cd441782a9021e0b4c16c914112a60e6216cd13f0c0e1a2c88f42d3805600241168735105e0aa4087820305a6453c37d82d90cbe075c2fe83990cfe193a067c77b019d0b6610185ad068a0f7c69a82c9008a069416c81f705160e141be8129074e41fc8c142d99b42080a169d14b1bd644fc1a283df1a6a2d9c16492a30c22432c74942a984da1e1c10180672296233c6f5422d840616b464b8ea300120b4c36b8cd70c1208b449092c5021e12542538deb09260aa2169d14105b2080c17c860f1bf61a3c6968fdb05a6252c23c42f9821e1e143fc8203229637ec03342d98ff23a8c10185ad10561772101c0cd004e207c751413d827e2772066c02b04061a6c09e8deb0cbe033408780090ebe24a449b86a525e1080e066810f027a00ac6f582a8827b033408780270b5a04f4101873505b21a3c47887090c1e09b46c1800b1f220d9216cc02b22960aa6895826c84071d7c0158009019a043c1e391f1027a20bc3af802b0012033408783c70d1e09b43c3832b1bee04cc3ca861d141904f61a4802700561a6c3af8009019a043c1e385ad125201049aa813d211e452c10186090c2a47ac34d8929008200ac00487c11fbe1b7415887fd04621be4450851f0537365c35f42038b36043c01580090efa1254257902d1d8104f634d8929008200ac0048735027a47c41a4869b181a1ce4461413d8e6a00ac004813d229e181c03e413d80562d3400440cd805600243e080270ebe16b402b80cd0e6a04f469a829b0e6237dc154820319024dac0d284f30b161604094858d0c162dbc8a042038ebe00ac00487c1019a080c09e42a980ae24b4761858b09e6347a14dc02b0ebe00243e080cd027a0a6c101cd3504da1e1c39a802b00121f041c9860704050a6e69a82c90e6a015c01580090b5a1a6c1a4892926d6010414d892d19020c340d2836d06f204a447f93891b0a450214dc58b17da139c28f413d8ebe00ac00487c1019a197c09e914f0d1e09b414d8d0b00f90a6e13680270d1e00243af882f053634fc46c429b8f0e34048a0413d805600243af865f079a1f040668b4d0e6903362d684db158a1634679826c804f16b4013873517423a8c06685dd021d033601387350ebe03342d68ba100120f1c136878720b620bc033832b0f2a2dc450685e515d503363af85ad004e1cd45d08009078e1f0409e865f1bd60b0c154882f04da0c5c14d914f109a37147f08b4900a2076c424893720ee216c3528cf701990aa62d680270e6a2e846f5865f0ebe002409e831f05362d148a7429b9f06073c04640278b5a0a6c751881d021e009c32f875f055220bc1838b4510c50a6e013865f0ebe00ac00483cd055204f45a6914f0f72228c1aa402785521f0c34f813d0ebe1ee41368787004e00ac00483930406181c88682f90ef9080e01585ad2296453c0338b4d021e0efc164877d15aa033e30581292359009e09e85ad1d462ce4942810f00461edc1548f27159e0b94417875f0f0e033c67689fd105e3c9c4b9803f141a008c7518acf0f721d7c0dc8f0b004e0efc1fd82fd081a1c5c14d8203100e0b6443140cf8a9e1a942da85b111123e344fc83c3007e033a154d05b06a600ac6f5875f00120aa408783c70d3e04f43dc8d7b169a1be462c914f176223e43038a551e510aa61a9802b00121a7c09e875f0b5a015c028905b1bd6197c1e68881078201ec1548d7b169a31648a78d3f1bce2b5424f878c85531f0c34f87d509e616042c6907f0b3a0a0c1548b6887831d7c32f83cd0f86002c1558d632311)) (q (ReplayFast.packedGroup 6 0xfec1acd09315a5089e52391a913be27cc5ff85610016343c0b98ca5044e0d642fd92d50d2e4bea1acca410bfa350c4d889df057a00ac65a8a22844f00ac511850b142a15342a385670a2a0d6496a8041184a2b9432282270d39158628491148a83426c84c453387f20fdc00587170db22b4c27886bf06d61fc2297cacd20c20c4a279c7110d123d2a25dcca50e222ca458e84f507f5124e39185cc887b28d460e89ac88770aec7cf44338c1a1dec54681c711fe257a200c525015632421ead17d0a4d0e8e1a68e4886bf10bc3a28432853b0ff42b5834b1b190a4614e809a847718c4290823b0a45021e00487c10136366404382a9208a14da043d193026a043c04d80090f822e5c4e089bb12ce05fc2af85ed0b1a1644290851d010e138c48083d484b3002c2ef85471f86252429085231bc62ad211dc4d10b56050456542098b2e1b3468e413580121f043c3835f00ce36646f6409b93de27ac3c387d513ca026c2a7856b0aca010415489e7047611b409a80090f8208240438259021e019c34d85391d5e1ffc62f843b017a0d241df86f926aa1894186811d095e3b0212cc13513d60824043800913ca27bc04d856513ce0aa42b5896b1ab626e40618a928413026c2b281db93ce27944f78c1713d504d604d856513ce27944f789eb0056305c011409b8f0e04d44c3809b00562d0401189ed0f8a06e4299881f0f760c545a089ed13de1c2c40883bf03b632c420089b883b727bc2fb802b0046279c11d850b19661de44dc82bd0422043a04dc9e513de27ac1048023087a04d43c389ef00121e4c099810f13ca010c104802304b2261c33f81db09b626e41648085013509664f589ef22d227c2104c1350f0e27bc00487930266043c4f289870cfe076c4dc8d350bea030c4f886fb14f604944f340bf817e1afa0edc78713de00243c98133021e1f044c3820904b227b41e483a303b5096634a915484134ccc00441db8632082209ac9e513de1a6c4948d9912d626e409a858d0a6e0aa46ad89e6826b1a6c6cf89eb0926021c6cc89ef026a076c12c86ed0a3904d64dc82bb13d6279434d892912d6157c00487c110d222cc3c389ed013a17dc33b82a913ce29ec382907b07b63eac09a87de83b726e415d89eb13ca1a6c494896b0abe27bc00487930f8221a4459878708b60a4415489e7245e382c76a907b03b627c41ed87df0b7604d2148c45b0d3624a4020800902f214dc73982d11daa1bb483f894915a218d415880a7052208aa249c69b1b3e36644dc89ef00121e4c3e0892912d627ac2d98ddf245e279c90f809d090e37fa21ecc1713cd103660b89e487db0f445a643c3879a0bb2177d387150d024e04982ee86171af46c38754809f0d141ef804f061a0c2c1d489dd1d960b340fb40db903e24c406d90108783207c1c7cdbf151e17343e84321982e268a17dccf313450b2e53885cc84c711dc64a854c847730cc4f34211903e1c8459c420d85921fec5c88e9a837f267467989b8827316cc6ac40f390562e7a071c143031901a6091837e803f08ec503813900d215940df801f01e614dc071816194b633ba09cc01f139608ec51d80f3148617dc50b91f7003e01a480a401f946206fc528813900d225f400f855f140d04e665491a11eda030e1648d7900ae3a542d0907f220a166c5fb824102521afc16680bf895a002a00fc01f142e15948f98d99133227d4034897d140e00fc05f85ad071e2bca05fc01f142e06fc0798a4323fa294463a87ff149215948f980f300d206fc52891cd0592136c04dcdff1d2a333a00fc23b147603cc52181bf23fa01a44be8a5111aa14a42dc8a071f4219dc5ba801f13ea37ec4cc803f0135007e0798a43047628ec5038677037e29442dc8b750a5201a402091fd12fa235400f89990d3602fc0e78160817f0d2429482cb00d6457a00fc17f0cee16e419b803f09764cec07a8c51017e030c09c8835003e0832079c23b147608444cc80f30d0a281a108c069047637ec684821081e728c4347806912fa08ec51d81ff01e6272c7ed89f523a626cc8f68dcb207e278413185652626281c2af8627089a148c0558bea84c703cc4e589b3047628ec3478fdb13ea40fc4f0931300d225f450b8a3101e6272c3478fdb037e474c11d91ed03fe28ec6e589b322a2281c2aa8627089a2fac0558eb50a4903ce172821101e626ca108c68f00d206fc4898565205103ce11d8a3b03721e24034897d0d1e20ac6ca8cfd0a9e281c01f897d142e031415d832505ca03cc10882db18464762034cdf504c60d2c17d8321059201a469a8eb101b2290c6fb856b037e29449dd915118ea292474a859b0b850c8611d91ed037e3aa2034c2fb04c60d2c2b580691a9229a406c8f4309ea0c3c0b983a080d306fc2a08a4314a2285c034850b140e3ebc51842fb92d2098e2958263139606fc83242638d1e272c4cc856b037e3b4c88391e5062a26cc1318a170802290c15d81bf14a23da465491a10c1e3e3a131c9cb220e26cc15d8315037e3b4c8f289990ac215ac0df8a5113961e5c11d91ed1da6019c4f091e5166a289488d8529227e098c7c18bf700aa07d211dc2fb047606fc5289151064240a41e08a43122e08ec0df82fb142e45444fa8a510f2a37a21e0c2fb064206fc11d9029142e45444fa8a510f2a181c69a8de886431a541908df71395) (ReplayFast.packedGroup 6 0x99c4af82410706027c292446785923a540e9845e815f0b2474a865d0faa333c05743ed83a642441cfc00900461f2c3628686841b141c27d41d3974e002432e80230d2a37dc1068e5f145a28ac0e98565040631d20e9ca2b0bfa00243c9897313fa27ac46087d50f9636644d4895b131e0e7c43d84c907da3e5c0e98466852333cc04d420d8012008c2d985910d2a37dc30d865d041a1e4c5f88977198a2802106c009004616cc2c8865d0f960a4410644178faa105a32ec91b119e008c00487cb0cba4244343ce090fba26a41cf89ea8cbb215c10f404f9056013a327c5d909f508461fa82fd0421193630a86af00e20e0a319c77d088622ba313c10f13bd12760048a4e8937127424d88e48c3b20f443e45f98dae182435e86bb1b2e4382011c023134d17ce30b8bf8812f0b2469a8abb0c26184490b80df21c60c4a049c0970125179e3058c9e86a32e3455c402380460d444f445e5903642722eec18b0fce2e0c1208d188a671c2c40d85331021175e0d9800282b31e0c7be4033930a1aea017c823005e2b7c2e6402f90463f3c019402382b2008c5118b25005d174e2c6851c8b7329b486482470b9904be2d4812e802304fc00842f982da0be2233c4670c9916d681b91268b6302d41ae402f805e2892176c2c91cd204f609e8384832b0e7c17682bb0329166e1a182c90bcd028602d845d0a4a218427180a106fd165e14a825582e613e40054065848e090412a800b09423b7c032456987c242aa2b0c071037d1506368883c805f00bc59f452f94be463a23ccdfd178500be0118a23134e0cbc199831d066a26344b88023143626fc4f48a2313f611e450f8d69005d11e650d802314461c744fd446f8aba2f22017c02f14390f7652f8b3e871b04f41be41599436008c0ac8a2286a3286c0118a23065e1e0c0ac87a6860b2b7456983fa85bf0fd4164871722ee35ac0b6852e83570b3c0d541bf837e0e0216ed3870969085e27184df070506fe9ca824c834f297c3d3416180ae07741688129070a3cfc123800a8257062c2cf82dd05a20f72052c6c516f234747048c630172061c2c69053137d020e3888607010501463be88170d7a0dd435e86bb1162069c4ac845b014a1532012c60f0049000603789cb006206fc5608051139a00ac09589c5138617dc00088210bf21a1c651913d155a4802000c051139a00ac4df89c100de272c2c881bf0002259c4dc817f1376157c2fc8c3d1741014602883508177058429b4051937627040df812b138a270c018919900a2260c00089671156157c10b89bd0aca14dc0b082df0b5a4cc405d42df8002259c4dc817f02563ad429b42178abe00fc33c846d0d4a0b7a0dfc12b138a01444c1800112ce06fc4e689bb0cfe085c4de846d0ab22d7422693150de9085e34a800100a215943db8b7b164506fe4dd89c1005626fc09589c50d2a207c67e8a9e825706fc0958051000232220dfc82b1ae204ae4e0865f0256014403789cb08de085c4e68deb00ce043c02b89bf037e0e3418241bf80de272c2c88051006217e41e281be842f04ac0288001103e1ebc38890bf06a904ae028800100de1a3c83c89cb060a17e43078f831a5a0d941e2835516460bbc0958216878b1a3c7c183651a5a183c6ca856505de0a7a182c68f00a200047558607179e201c2b286431296478a10bc06f133a272c0188cfe80a300044b380510d26270410b865f137a15540378dfb139626744dc817f0bda16342c8802300560c1402b9079078a01f45e78d3f1a06210424f8478878b1a4c3a4860f1a5a03fc21f849e860b3a644e642dd8b3e18cc3f481dc842f014410b83171399085e3fc80510d2615940bc809d997e0272028c9c11bf601bc10b89bd0cbe01442c689cb0b22165c2cc8023137627144e5802b139a00c400089670aaa26e4455899d10d211bc1cf8b43060a0f144e18ad5238e1ddc16d82dd035a02ac77c852508b6128a1e2cb4307a20f3c33b8b75109620f40dd88a4842f01442c680010a6d01466fd806f139600c40df400180a22674000882b1371000610b869b042e1a546888983042e01442b589c3128a01bc0dc89cb006229f43628edb103e1a3c4e689c1138a464c00089ba842f15ac10b87bc80a326ec1a8856b0f6e1a5445189c51382267402889831e3e26e44e183fd078a27340158939174226fc08785ad1b720e3c4de844988da1d321e2c9c30ad61edc4ce8f1f137201444c1803114fa1b1445183fd037227143c387d513821eec18a87f9233200061e291ef137a043c26d8b1f004600042a08a950b850d4603789ca842f01bc4e5846f0892085c2c68351137226741cf80310fbd11264ce8351137201bc4e58031137e0e7c2378b091381096e7bd85210a3a02d405c845d0c1a0a5a10bc56b2236148428e82171ef62de422e9232842f270c03789cb0ad6096c4e08031042e26fc2c881be842f01bc4e5856b1b3e2734883831504b626e44ce839f137637d44c186850372309c362861b0bf227042378449138a464c1e28067137a043c43b84db220a150454a82168a83091c120828520a911267c1836517c9089e2a08dd3235234641338227165229045578a470bfa0d645948a41237e1be438c8a0525aa19cc53d8a1519d22b72113cd1904d6098413391a90b5215046e9802b0ac22ffc113870b138e3fec2248c048ac3))))) (q (q (q (ReplayFast.packedGroup 6 0x724108ce95013e0e120e4c1c902c601ac3bd82d10d86110428e856b10c2138c5f441c982c601ac45b821103921b942d541c99c622e0c35e90a1214a1dec30a809f040d058e0e481630423135426386be82c701ac0e488b702c50726292848700a5058e02f939300d6017c3bd86091c5e16ac029852480d7058c027806b06f20ddc74a84db0252027c038816b019a2fdc35f81c90962232c2638524839322ec2788abe82c701ac1bb84db1d2a04a45c88071013e0de41b685690e1a37ec5fb805304ea1afc60d852480d7136c035804f02c6072474a861506ea096420180cd0d86111425590b90422177a12cc06b00460efc027825906123a8c0048deb17a909660e48e9506ea18540b1806b0046013c00f87c504b21b0c37c80cd07f200246f582a084b307240358023077e12ac108804f1bd6002400f87c5045a1ffa108c3f907ee00d20e4c16300d60b4407f81c90d720e0c03782111cae12c42788ba08393096440f806b04b20c241fc83f70016072407f860f1daa0b440b183bf009e321c40784eb064e0e0c12086af082a0c8405482ff01d215ac83485c28643163400f80230f8a02d470d8291135a0c844d2441586d203a405480b700be135c28c8098864f096418483f903920b440b1804f06d61afc996804d016e0da407480a8861320640c54259839203fc1688163009e22ec10886e71a320964005816f21d602dc3728e6706d61afa12cc28d156a2a4435f421182c6013c45d80ff0c1e0b4403583bf003e0844184856508060962184c02300121f2c70d859105221e02108c2d1009e02d41b480a912be05bc1088ec68393058c1df804f0df2033420183f9001201bc00f8deb1c7d058e03583bf009e0004856856907c60f9400f80090f2e072407f81630c1e10648528415202e128459080e90bb246bc06741c98ad23a5430a84ab06ea1c343614163809e0f9403590ad07c615a41688ed501fe0e0c30782410d5e1ae435a816301520bfc18481c901d10c262b5845f1d090bfe14e80e90ad6439c1b4429d8aca418a0b1c0b724a2017c06784eb09ea058c28b812a82c7135c28c812ba3b61762067caf30a0e49f2066c93d204901ae03580c38ad24c8c256859d20fe162c85282410b2e0e0c3bd88c680d7136c02b802b009e22ec203902500d616142c484af01fe0da43078057009e14dc2ed406b8056002426d812b003e1f042c6907f23fe3b5487d90911855013e02780c3009e0b2403780cd068a0d2c0358631019e3edc83f90e4819f013c037801f05921df406780cd068a0d2c0358631039242446548121125a0c4c0d2812902c618ca035c0cd009e01bc00f80cf21220d2c1a2806b19520b243be805707e2002c14e812109c6058c29086330a4a1ecc3da845f129a221214ec06f003e42446548308819f033402782c90efa181c379829d0c161834094931b171a033a14ec04f005601bc00f82c90efa181c03580cd06961bcc20b860b0c1a04a4654805707e20bfc00580a91e7e146c05b858d16f21f7c3f683870865033603582c9009e1df4066856516464eec82785231d060a742238659184a13d453a8b950f550a760278057188642e41f88d74819b013c164877d00d6033430686070c163ac46c69251053a1454251429d809e0b243be860d0c1604a4035806f0a4a16742d08b0d16f21fb45bf8432819b013c037801f19520b243be8057019a184c308812921220a741f880350613058c79f429d85924a8c98d40cd80d6013c037801f05921df402b8eb1019a0efc98c81a50c320c9c76140cd809e01bc00f802b22960aa4838800880d7013c037801f0056002402b82c906924dac14e83df0d3637dc5918041019a01ac42283090b1a41fc1588b6b04622dbc0e2930086130a741a4804f0d362c8c164805726d637dc020806b0efa32040d28f3f024218cc094406b861224b40358ebc853b4e0c1a4804f00de007c164877d00ae0b94312830d263604a42238c43053a24b21fed31b13ba016409f852c84431f7c57d822113b22cb457f4211829a0ef2027c211009d0fb60d0813d1c190da62b58e8c841b36a4684404f809e02ba0d5c617035502be037801e809f02bc1a280f3015e197416482e51bf6013c32841d385923a5426d80de815f074c004865d00460b9405783fd041a15946cc83690b6600242338793146a0fb451f4467804600243e585910ff645841f68d2f12f217b42af918a87db155c0114369945228b4515898f024b19e4092420d8406452c10f87d50012008c3e587fb1cbe0da427040af83a619743ea82c91d2a34d430b80af1cae083467384cb199e176423e83ed06fa0dfc123927526090fb61f983f108cd083605787d51a6a185c1648e950cba08342e1851d047637fc26684c707e60fc42ec847d08cd08363ea80af1cae0fb469a861705923a540e9865d0aca15ac2ec847d00821a7429284e30c620b341c183f300161ae435a820c8d3b15ac2b2805d05923a5426684c70a2e1a7405486ed06921ed43d9934c8ddb0b24805830d20b61a6c84383790e721afa34ec92d006e0b34233d105042f13ec00540af8faa0fb469a86170592002432e80230f9602bc8a5820308ce3a1434e856b0082085c29285ab028205345c0837e842f0b2474a80b724a2017c805824105621a6c10b82308d3b3a141648e9506921ed43d992d50f5a) (q (ReplayFast.packedGroup 6 0x39c036804f10c215ac0a7801f045a03a438586f903063b4c3988f1e83070024000879d20d9058612c8a9481d301b44d2806b0ad6053c00f801700463e7407487c50e3601fc148414f83160a8c0a5c7eb1a3209041c040e9801201b4751804f1bd6005c37c8d59003d039e035801709b601b402780e70292052c0b087f501d1050e5d182f126de279a074c70b003e08b401187c50df2033a073c06b002e058c07384410d6e22dc29240e7802e1c2c036804f00d6005c0b1861501d215ac07384db0d82096474a836f249e1be40048deb0bb23a8c0a187f5029e44140c1906c803b007413d41438a2a051c5c9817509ee00d2074c4db00d6005c0b186150d820964011805900da1be402785211a32007c11687c50e16033e721800880db005c035804f09b601b406780e900e2058a074c5651d06016c30a845b088210fc47a924f0a92151488d8ee101ae13e42ef40cf80da136c00b806b019e017c14e80e90286058e1688cc101fd050e26d806d019e017c14e80e9002e1be402780011d2a185422b84a5209e2e4c316924f1f4a218468c800b0046007c06b87c515e616b4249800921021fea074c09f1d2a18542528d8e819f01b426d856500d60904067851d1b660844071c77b05a2110491040cf80d6159403680cf075a090402e80e31f6e0b4454a85aa81c701ac2b2806d019e0eb4120805d09b60dc40e485aa819f09041be83810ef60b449108a95088a0eda036c565002e01ac35581df07022fdc02c88b71005005e035804f1c62058c12082590046033c3bd82d106de005c2b2806d0d8a026402f8e8308b610fc47a80b9109e03a468c801f0f8a47b4343409989aa134a036c6bb14de1294741805e802f058c067837b05a21dec0358e3104b2091c120804f002e1aec53784a50956017c01a8e830ad6039c15085d902ea051c0a18524802f058c067837b06de0b443bd806b1c620964123804f00da00d40c6843f002e48c42ee86e50bb2149404c814301ce05d200bc0cf05a2063421f8163048e01b401a801706f61dec0358e3104b2013c12785250a3a15ac23f80e701c60882127c0cf05a2063421f8163048e01b401a837b0ef601ac71882590482013c26a812b00be15ac0a3847f01ce08860ba82fd0bb106360b186b10d8a005c06782d100d638c412c8961031a01bc00f80230f8a1a1a0c6c163019e0dbc168806b009e47b40c585dd074a02662b582a280db058c35880cf05a209040368099031a258484880ae831b10fc29286d71a3247b204cc163002e01ac7188259015e0a841cf406d80de058c3588017019e0b440358e3104b2013c055877b004600046ea814b0172026403688c513cd02666aa85190132207c3a1864e80db118421f84f50a3a205c2a785630011005e0b180cf06f60dbc168877b00d638c412c8023048e09040278001215a18e400f822d0bb203a42a7856b01ce005c055851910c2050c0ba800b09561aec5c984730dae47b46fd8275134a01b45074017809e033c3bd806b1c62058c120825905a20dbc074856b01ce18e42ec837b048e005c292818d0d761294255805f258200d20c6c06b1c62005c292804f019e1dec0b1824104b20b441b780e90ad6039c2a786390bb242b400f822d06f6008c12386c50d6213545c9805f028e05d400584730dae37ec13a89a51422498c507401780d638c40b1824104b2033c3bd82d106de03a42b5854f0c721764856801f045a013c1bd8023048e115c28a8441087e29bc02f8dfb1056053c0fa81830ce2002c27d87470e7e09d400b8a5d141903a6856812b08ae29bc074805f105614840a387b70e82093a095c51d1d0a135426386ba81d3115c537805f1056226c3a087b6819f01ac718816304b2091c0278e950efa2e4430786b906420dfc067836901d2147429090690996494429b847d031a395c31c812b0bb208820c6c06b1c621df4307804f019e3a541b4816301d214dc23e852124a202dc5c8851d20d2132c19086b904b2091c91890ad0bb20634110c4fb02ea00d2074c06f0aca007c116806b1c62058c12c80230efa183c027913d1d2a033c1b4832106fe0e1c5c8800101d202a410386390012088400e89a5141e37ec17f401d8f8a031400e8964844315942a7832681d3159400f822d00d638c40b1825900461df4307804f0a9e3a54067836906420dfc1c38b91017a03a40b88817064e002400f87c5009e44f40008d510325033e035832106fe0e1c718877d0c1e2e440b18259004609042c6814d1a32017c00f87c5019e0a741104327803e08b4027913d004600046fd8327134a239c29a43279aa2283c17fc3c91315033e0b18247019e00d40358e3104b2090468c832106fe053402f84d10efa183c74a9251016a145c1038639025605d46ff85d88257109c21587ba819f01ac718816304b2090468c832106fe053402f877d0d72183c74a804f00f20bfc9288517040e18e406784f502550bfe17f80a88643058c0358e310efa183c35c8e9504b2091c1208071013e048c02f800b053a0c9c2668320864f01ac718877d0c1e3a5404f8163048201c402f829d048e048c00586b904b21494265832188fa13ec2ec82a1903e204213ac50b238d0966123824100ae415483f800b09e23cfc47e837b1d29058e0358e3102c607243bd930705a1072674a81290709058e0358e3102c6) (ReplayFast.packedGroup 6 0xa34143805315e23a0c5fb404f803a07fc00b82e5104201fc446896f064a1c2c40883bf1b750076057801d0aca0b940278b41103e02ec03ec09b1341013e00b81bc803b284c4fc8907134a17f40eb81ff0f36005c08782c305ca0c6461d8db71b8a496c96e86fd02b601fc235884712de21bc01f8e6e802f1e7c0278001002e007403e913d019e04940568a111426262c0eb890723c2127431c86f91b8d02b6092882b00fa01bc00f82a9019e013c000801d015a264c78f89891ab6258a056c155024a20ac03e806f003e0aa40a5801d009e44f4000831902c2232478f8a0112ee154401f80c502c600ac00480f1171e0e44056846906320aec61d8bd30876074447741639bbe008a0b0c1251056033c0278001003a01f489e80171e3e05844bc896d0bfa19fc471802b1e3200220b0c04f0002075c705814a82ab033c027800100fa007400b8a0d145628b44c785fd1f8a27f2067c0af0296033c00e8dfb0135052e00e804f00fa005c0928dfb135e26b42fe8ba8824b01f4037801f0552033c00e80171952013c4f7812500564d0c0044125819e27ac00e89ef00fa279c206802281cf066c44140cf80de007c00b80e70c36087c3c2840b19521e7c067849d00561a1c01140e780fa0074027879f019e127401580e7146a28445158b410ad6247a073c79f019e1274015802300fa039c5078a29182e27fa073c06f003e01f4205879f019e127440f80270056008c00e804f1682153c2b5827500de007c03e840b103e009c0158f9d1941033e057840b003a013c03e801719520aa490f407d803a005c027807d078200240a591a500fa039c00e929101ce005c1e08009003a0494965804f0002052c0aa89ef063e28fc37f8701255201bc03e8251003e1e142b2821f232636946548f69058a222c90f82c70b5a2bcc05e82f30c46188410084111b92054c067415581ce005c1e08009003a0494965814b009e464c65480010df6075c4f89137063e0bcc786862e824b052c00b83c10012039c0aa816113e204944c3416180de007c00e804f0782464c004932500010556037801f0296007402783c1232600249548e3e829720ac03e801d009e02ee38380ba828700ac704802281cf039c00e80171c02007c02780011bf60f048eb8009232629ac71f40e79c02007c2b2801d1bf637d41e08086814f3ff4892407d80fa0054305845b014e254454d40a78aca29e403ecad500fa0b442b2801701ce494429080a700b2053461a40a781ce494405385650a463ff4168804f1ca615944aa8fee814f039c7fe925100821594290852300fa0b4400e8017009e0d6c6c68ad1014e1df467e925f083a0a1c31a822b06a9039e2b2801d1be101f62b2801d15aa027c93a84b8803b0074362807d0c0e24ec6e1409d8c0e2d5c886894703e901f600e8017043e02ba00ec01d00fa0b6201ac7871c1225cc04e89fc803b013c073868f00fa005c00e802300ae44fc01a814302962c8c2ed81550252347a0aac04f01ce00740118057002e01f4347913f006a050c0a58b230bb601bc00f910723da32a42e2917d0469052e027807d006a03a4073806f0d1e005c3d9814b120a1714134851c8297013c03e803506aa03a43d98057002e1a3c073913f0286002c03782d1025243ec2e1877d1cae41a20a1c07b12961dec3088129274103a645187a8806b015c83c913f0d1e01f4027882b006a1d5c8c484e91d4100d66d080570d1e01f402782ad0566106c212905f006a41fc420873a81cf31a4073401d802e32a403791ed003e1f6c2b7806f003e1a3c03e804f00023a1c2c889a9131e0aec0dc8319003a3b4c7dd89ea803b15bc037801f0b2226a40278001002e1a3c6548a7d13d631a44158d95001233f4074854f0f2e00747ce409d85522c3c506407d9bf601f407386930aca013c04e407d802e050c03e8154828736a4027800100de007c349814b0f6e080c2a78869002e32a407380090326250c02780e71bd600246d480010576050c0e780dd080a41e423080570ac6008a0a5c693002e052c02b807d1a7e181c5a5877d093e0b420a5cda9009e0004037801f1102005c65480230296053a0aac04f000236a4037801f002e32a44408023029f087c343414b804636a402780010d26005c3038bb1103e0b74004814b039e37ac0a785791419053e43487810576050a0a5c607100e3d243968d2881d316b440440e78d1e1c44183881f211a43bc2a990f90f5e1d5c27a821b0cdd038e307824700aa38cc9d640cf88a2212a036c365126a0e02035c77b0c99005e00b84db019e01ac091910480d7033c0358e950c2a0dec07186c1088201b445b891c80db033c74a837b0c2a038c3608441094a126426d8161022222bc011806d0b1a16ac18480091d461f2c2ba40e3819e3a541bd806b0d8a038c45b84d50dca1b848f6801f0b1a16ac68e815481c72fdc00b86a9019e01b437c804f1f7a0464011893d001237ac7518d4c819f136c00b806b009e058c06786ab0d520e04137804d01c6115c22d805f15c2072c0a4829f0e1e1cb4397872b0a4207f43dc91190489038e292851d0292217a067c06b002e058c74a84db01ce03a407185230a4a033c0a5818a81c7115c071805e819f0584011801f0f8a01b4116804f1d2a005c37c85150b5612945c984f708fe1c6c06740e989b601ac00b816302c2))) (q (q (ReplayFast.packedGroup 6 0x26a44b98dff0636229c739403b8046021c0428025145628345168f1f12e6022c3cc807d004a102c01d8115131d022e012840b099200ec4c7408790560092042c02300fa00945158a0d215a3c7c285801f12e60aa4828407d80fa00944fc8565010a2a84410800116b200745004085801200944158017021e268c03e89f90aca00945818b2100020d3c3cb9039015d01f64fe806f00fa02144678024810b009429580850a5247e4012807d002e043c0438fdb031247ba043c0251f2601f2042cdfb004901f63528025004e005c08780010f3a021403f807c810b00043ce8017021e1a9401380db12da031469c8023005601f66a3800880a70074508404f802e1cca013c017021e1e7c3e987cd004600ac24e4025804e013c40f868f19fa00945638154804b01bc00f80270d1e013c40f8cfd11460094042802b0046164400b9285021e1f1c00080e916362204487808b0fc5013e013868f00de007c00b810f0f8e0214004804f00a6019c8f787630f0e209c4d083c700fa00045e680e9063e15ac88388d908b606747b48607221a02741808b7880fb01bc00f8017021e013c02980670f0e26848f78009004e021c0b0405380121e5c000804f004e1a3c037801f010a005c0878df7159e014c4d0883712c9014e013804f00121e5c0008017021e0214037801f0d1e37dc029808700fa05744f6407d9ee201f44b140878d1e33f43038c4d11b101f681f897480a71e54412922d1315013e00480270d1e013c3cb80530001013e013868f009e014e106839920b5013e004801700de007c0bc809a804f005c037801f010a009c004804f1bea014c03e809b0aca021c67d409b802e043c1548bfa80fb014c0048017003e36642b282a911da005c08788d70135014e00491931bca0d24107404f804e002400b8053009e1e4c8c992731bee442a027c02700de007c00b810f00ce1e1c03e804f055101f600b88ec80a7009c004806f002e043c34a91ef009e3792013c06f003e021400b810f103e014c2a785650ad601f482d8001227a2c6c078801d08da009a03ec08500fa02ec04d8bcc80a701bc00f80850056008c2c8881f002e4a1408787c71682367c848869b009e01f4029821f0fc501f6042807d1e4e02ea09ac02b004503c64f78cf712ed036e2aa8b14810b04d400b810f00de03c40ad8009010a28ac3c980da810b005c08789eb026a03c40ad8009078e052c042898f01da1a3c4d4835502c620042d6890921723b5c57941638d1e005c08786f91c2a047481f80a31451056e18b804e82ab1a3c1c940f1941a01bc00f8017021e27ac0428135131e0cdc076880d135240fc57c8a29035a1a540788607189a2fd2078c01f010a27ac09a8017021e03b450682a9145603c43cc8154829727ac00b810f029600240ad8a0d0f2a01bc00f81618552235a0adc135190a013a0a5c14b103e2c820a5c7af141a28ac0a5806f003e0aa40ad881f0f75056e2a792e88297052c0158023103e142c5908a0c82971da43b08135002e019c0874135826a083c1a48135002e159434d8d9f02f2002209ac1350295055697a8008826b04d4506801706921a620a5c06f003e0aa400b810f13d61a6c506813514561e643dc881f00120f1c838413580de283409a802b0046142c349808501da007c1548ac71b3e153c8d54135941a005c08780090f2a01bc00f82a925e902160378084824b47d43f9408592e627ac00b810f003e15ac092898f010a28ac4d4895b065604d4000834b122a2b8a09ac56b002e043c3478d9f19320022092cdf512e502164b9801f0ad6192400b810f024a195c4d48043010a28341548799103e04d2092c0171e4e195a078c0bb141a28ac4c789fd12e61e6426480f10b5a0aa400f88191742323c94740f18ab211b43cc802b1c32008a013c02b0046142c037881f003e009c29840bb8056008c00b810f017626b40378095003d02ee05d89a50056005c087806f1852007a05dc02b004616bc3cc84490b5e25b4037855502fe2d6c00f407d8056076c011404f802e01bc00f80bb0d2a013c4f7856516462d04004927300fa033c2c68d91135901f600b82332215013e05d806f002e043c2b28b4100121e4c03e804f01b7256c033407d80de01f400f404f817615945a0869501b637dc02740db802e043c05d806f003e15945a080090d2a2c8c18a80db106e258a06dc06f003e02ec00b810f0aca2d04004879301b603c2027c04f000103c6561806681b7005c779810e817701bc00f8017250a47b405d89a9135a4a04015908b004502ee037801f0086005c087809b01762c8440f800923de0f1c3c99199010a442a05dc017021e01bc00f809b0f8e14a43cf8315017600040678afd0b1a127400e843c8177005c087806f003e026c948834b03aa113473980bd017603c406d899312ee1ab450040f1932225d435689fe81b70b94037801f002e043c1dc903f091e2c4c40f8cb08177263c81f8a28809f01bc3cd8017021e013c18a92151645013e2b28017021e00241e987cd1c99007600e80bb009d033e2b28521209e3acc29b40bb8aca005c087802b00460b94037881f1682367c00f80bb0d36261c4c78a53015b1644599404f803a005c0878a0d131601bc6fd8df5003e279c4d292bb19ea25ba00ec2e5003a013c029c0171742207c38580db193617e440885650b9a) (ReplayFast.packedGroup 6 0x1c2c010406985a201a2018c0010df216d452640218002003c01187c5149a0adc5448021006228ea030c6bd00ca1aea01bc30d062607dc57b821b0ea5008600780370c121aec15b84970041015e05980a88043000400780230f8a00844fa8a4d1eea0adc02b90c9139600dc304875d0c7e19cc6fc4057801e3dd415b80370c121af412385cd00461f1401089b30002008c3e28a17149a0adc8ad8a888043003c15b80370c121af41238f7500ae17340104057801e3dd415b83e511bd0086000800f00461f1452682b71eea00dc30486bd00421aec03289b3048e015c4e5831d0eba069a02bc3e505ca0b248649043167a31e47bf40378dae000400780230f8a28ec52682b7151200c66b48a068043003c01187c5056e3dd41a989cb1c622bb400a82490c2e43dc26185f30dae00040078f75056e0f9401187c5149a27d43ae8a3b00421cf471981008043000400780230f8a29347ba8a8f1aba297c037400f80564674007812700420b4409482490c2e00c43618c190be62ac4256856918ae101a018c02b233a01f40074021805646740078127004244148ff4021895e1854015919d001e049c090805f0042160488281f8804300ac8ce800f024215ec042400f801e00ac8ce82d100420e0c1208180804300ac8ce808b006e1f0424e89b5004217cc05d86d7006228f468284dc804300ac8ce808b006e1f040108e5700ae0b440308ac52646026c166800b02e605c40fd409ba6462b1401587c1136a27dc16887650062026c02f8149015202f40b8800b048e0e141df9336813700ac3e089b5093a090413786bd0c120272030c0370f82015c05740218056008202bc02b006e1f0424e802124d100de0008a4d00ae27d401b832f136500de01b8057811600ac8ce83a7214a129c576809a806f022c015919d05a2015c16680bb006e02a40a48207265a0dac1f980be806f0004015919d011602ec1668a4d219600dc06f897d0016285c991855b00c102ee5768ecb095a315a02bc9f513660e1c045802b233a0b443ae91e5139602ec0618aed095a4b1c015919d1d9606ac02b83a0818700ac8ce82d10eca409c05440bb800226cc5268149040e2ef4996836b0d7a183c30487e11485022e015919d05a2022c25686b30d6e1aa41c2919f00ae002a057c02b093a03444da809d947a34145de408b8b1600ac8ce82d10116443c04dd07f11f9022e7db829504aa162a007c02b233a12bc58b858920fe47fc27c86150482488413783811ffe0a54007407d824e4412030c0610056467403e81290afa2bb203ec5a100f9021e418897c80fb00ac8ce807d0492185c553407d800200ac8ce806105a21dbc3ae8a4d005201f44fa8087095a2cc42c58a170b5a28c4418897d016a3d9c0544087800201f44fa802b233a1d74526800b059a2142030c02b233a18542578087011600ac8ce8057162e005403085da811712bc30a802b233a022c03e8b170b9e0a1412382cd249e1b0c02680cd0701022e257861500564674043c121024e1e92042cbf703b901f6015919d00fa41fc061859d04150186015806080fb0004015919d0eba29342c484a7095e0b4456490a513ea08fc4d9406180023dd48ce8a5122de293403d8bdb00c201f4289807f94be45ca03ec00114a245bc7ba8a73149a467403d8061095a162c52f84f517b628ec0008a4d1a5a01be6328a4280c30a1459891cf0c2a04a2029c24707e213b2027c7cb0aed00ee0008a4d004e25f44fa833b1a1a285a01ac7190015009e00091bc804b0704865401f8cf6268a00bca5112fe159c00b89cd05923d5466c80d91a6a13d4223801d016a02a40d781230bbd007616481a518ae0c4a00bca51093a28cc504855d164a27dc1918b47136900260008b250ace213c81985a70b52116c168812f1ffa4494054812310ce04240838e8f044a1ec2000c04f004e007401280171f7e08349c68009000200d400f4017809e009c00e8025002e043c037868f1fb647b401d80230056401201dc04f003a01bc00f82a9004a1a3c7ed80011b2a153c41588a30ade014c01d89a480a701bc00f8027003a00943478fdb078a087c00b8060809f00941b1801c804f00944158026806b0aa40274027804a00743458cfd05c6009c3368dea804f0074012868b1da633f4580854f20de0c541718001002e38e4303910d039e009c02980230c86116c04e86c5021e1e7c046849d0de200d400f4053934a09b401dc8e72365009e012801d0d160b8c71c8cfd0c0e44340e7800120de0c5400b810f005600246f5808c803b009400b810f003a00ac0378009003e20ac6fd8f1f004e452c01d86950f6e153c81c892300cd00ee012801d1bf601bc01580272296005c85e4027804a20ac78f856519de2c8467e91f306b6296c067401d80de00ec012879f004e127403f801d004a3f4c5638188803b1e7c013849d00760004029803b0046007400f82a9004a1e7c013849d00fe142c4e74027807600740118027002e043c03e800107a601bc00f80951ef101f60378025068a00ec6f287f9002e043c415905b01e647ba01dc0250aca47cc00b80010046007401d80090b661cca01dc565004a01fc5508dff0a6e2d0452d401d804a1e7c01d85291456159403e849d003a2a84000407d8aca009404291f300f90216295802480fb005c087800107a628ac3c985650a02)) (q (ReplayFast.packedGroup 6 0x11942e64051800201bc02889f300ca29040158023005e2854285889f145e3ebc502406f8e1614cc40d86d91e262aac03783b117162c42037c81b1e261b64299870b005605341da826704c20d647fd8615180a420a028c0010042469c028802f14be01940378a2b18b628a2037c051000201940178a5f0042469c0158023081201bc78585af18b62842037c065005e297c3858823004200ac011859122e619cc84482b514b9019601788230e16224c80390bf0bb50146010804393da27ac6b489e48063000450a89b121ae28e2010c0210062091c38586d70c121aec02183f9001612ac07f4043804200c438586d70be6182435d806500860b8432286970549010e38586d70c121aec01588cb09e24362010c6090e161b5c35d802b006202144508645119601f434b8673008601bc010805114be2b4c8b340858c121c2c36b86bb005600c403e8d9700860144339802114be2eec6238a5880fb1b5c304864104ee0b82021c6090e161b5c35d80311b2e04ec304870b0dae1aec6cb806f00a200c434b804300fa237c4119009188e23847a7916d0eaa2284125841f0c8a03ac0868519020901f600086730e16182436b86bb00a2365c010803121c2206c8de852e80df0144304870b0dae1aec018802b09e22e34465821880a3182438586d70d7600ac329881b00a201bc03d88cb0ace04aa037c70b0dae00c430486bb00de00ac2e6881700fa232c826407d8e16205c36b80310c121aec037802f09de33645ff406f953a17cc123800b0b9a01ba028c70b0c1200c403e8817157a1c2c03e881725c21b5c304803111423784028407d8dae1c2c30486531036008435d85cd0512000473c8d970ea619cc34b916680430004385807d0dae1824329881b149a00ac77180010dae1c2c30480210ca501f6304870b0dae1aec6cb86090e161b5c35d849900f200c436b870b103607348704079800200ac0118a150a16227c0078b5280df12ac2778ffd0a9900de00787de80631b5c554402190362934007802f1d89004e75387de802300841fa82c90056004403b8031062607b414581f306fa0e1463d813f002500c6000801100f600848d383f50056003c176828b051e090c864803101be036469a853f088600dc2e98283000200848d382c912fa28c441889f50182451a01bc001004200ac8d38023149a39dc7048a2e80630044015807b07ea0bb4147809a80230b2401583f5002200c4048803680634c6c037838c8023004416483f500420c34874831303c601e410d8af700622b342e682df00fa176a03ccfc91c5a4e02018c00121d20b241fa831303d600848d3802b0046003c864814f147600c4521401185920fd4189802b00f202140d08011070a05b4864872d1671021601080791f920b241fa831303ee38b4634938080f30b241fa83130efa06940fb865b0c22198c90b90c9210a13ac63493730ea5008601082c907ea0c4c03c8e0d14da0a2c716824d00ba016412e82c907ea0c4c0428af70f62182c481800b0e2e432403ec4eb0ea501e616483f500420c4c03c81a105160dcc98d407985920fd41c2813f00420c4c0158b7900fa022c04e80850b9a0054665801100f23fda04ec02f004201f409f82c907ea0c34189802b00f601dc0f9801308f6000466c835c81170b241fa831301160214149809b971a4322045c2c907ea0e14189802b0c1a0664008816d1cea1902042c1f70e2223e434490c909ea2b34842407d800204fc5bc82c907ea0c34189802b054e07ac57b834721d20854323807d0ada08ea03ec5cd2192153438b8b7c80430fd4164802b004204f41be402180420fd4164802b00de0a3c8648b8d01be182c69a406fa636093402c89dc80430fd4164802b006e090c0104037a2660042010c021006e432403780e1230d01be0008021006e4324388803b23020b2401583f507da21e418a80bd167e00040158023142a227c6a8403b8002465201bc001059200ac1fa83ed10f20c5400781710b9a03941a183dd1dc63b12010c00107ea0b240158023149a00a4010803b219200dc0088243034217346898312806f0fd4164806f06262a64037803b2192292401b8001149a0b24153899907ea0c4c0f98a430cfa073c0148b8d00fa11845c3407d80020b241fa830d062a2edc526403785920fd4037803b2192008400584f509d601f41be813f11f22de401b407d80764324010800b09d60b241fa806f1c5a028c01b406f87ea0b2401583fd0076432401083f5059200ac03d82ed051608e443c806f186a49d44ee805b028212d4042807d1d8502162a1896080df00ac1fa807b05da0a2c11c803b20860b2421483bd00020b2401d904300560fd403d82ed051610a44fa8879029a46f403790cb00fb03f47bd406f800229344be8831146100ee01083f5059200ec037807d203a4c6a03ec02b13ba016409f8dd714d901be1fa82c921be0c4a01dc02107ea0b24015803b00230df4008838480770084147918680430fd4015807900ee00840b8816905da43243a581ef01ce06a439687310c8100861fa82c9062600848648acd02da4182010c00105920fd418981cf149a00a452486f90042485c0f18ccb1332290c33e8dc680431c4403c82c9002a0be43a583f5061a0c4c03b81f70e5a208c73a8347042a00ec323843f2199003e0078a8b0056466a007c00f1eea) (ReplayFast.packedGroup 6 0x12bc0114219894e008a108c7870faa003c71440378faa00da107c7d5001e33ca074c0e925190836082922e841700545ab42038f261c0a100c07b099d057e1e5815e83fb1dec23141fb86863332083c1071bd907e634b87b0822f047408b41f590d6379a0f6c79b1b61079e1f38c0683c7206c27941e19a9e166a0efc6150c590776308912083b7208c3c8408d8f2e02320ebc60f1c9d07563468d6083a3183c38f40d5868e03520e5c711100d04be167812e839317fc05f41bd9ec2189a0dbc505010906be8b180648357302424e41a9a432189a0d2ced9018106862f080c0831b41e406e40d581b20692012c1691de2009419780d513de07ac19a896b00520c54847869101ba31fc38890790ebe49a46b98b8120610356012832f13ca19ec4f5855d13a9023e2c38022804b268c04789a5034209b452f89a1067625944d48ef102d203543ae920b004e00944da845503c2352a012c9a1067625947788169062a2efc37c886b1d362d0c34b83bf05c23dbc188845b0049023e0b48ef113420cec4b2818d011e419c08e82c9005232749798f54811f3bc40b481e713420cec4b281a91eaa05cc27a808e835333640b4418d862a05a477889a10676259406c818d062206a466c8169023a0b243bd89a3062a3bc44d0833b12ca036434181a51a9619ec230847112b20fec9348b73135e337c76041a982d2268419d89650b2e3d520d2c1eb108a0c443bd811d08ea44842cb854c81ab26a44d08ef102d214a413680d508de26b46b489ab20f221aa0d0c52904da297c778816903d6352c4d1867b226103560b4832f0676259406a831520820c44197802902d20fcc476419d8b16008a0ccc46f1345037634881eb163a03745b284470ef637ba0c9c9b3010e0cbc4fa418d81b20d1c18741838ef6184c0f986110305062e305860d01bd06263a9874f055a02420c1c0df0625015e7fe8056800300047c24181800216c20bcc001044d05c6000842c82d3000417b4165800221520b1c0010bf50586000889e82bb0004495415b800233aa002c001000905560008490829700047ee41478002456209ec0011ced04ee0009196825b00042bf412b80023dda092c0011a8504560008e8e821f0004756410d80023a9a083c0012369041600092048203000453140ff8002470207ec001236d03ce000907481e300048f440eb80022cda074c00123890396000913881c700048c040db80021bda068c0011ce1033e000885c819b000473c40c580023052061c00106b903060008996817f000451740bb80022342059c00113e502be0008a46813b00041ab409b80022722048c0011059021e0008a4c810b0004502407f800215b203ec001142901e600089b080df00044bd406b80022902032c00114710146115834d008100ae54b8066804326cc2c889a880270084037805100ca004c00091a7001e00ac51d8a43111e26ca015c02b004601ac2c88e87145626a433a876680d747740358a3513560cbc3f08fb080d735a417d4013800201bc0288a4d0042469c0158ee3001e0004205801280cb0194385802b00d617cc02a8079153a1734876807d21923d740db407980ca04b424c806f00f21c2c032812d0c1e0214339806f004201fa042c2ef0cd101ae0008065025a1264385860f0d7a01bc010802b00d6257414581a100ba3ba469686730d2207d4042919522e601e2042c5cd2076205a035c0010c1e01bc0288021234e00ac7e88f830ce601ac52689df1dc62cca035c40b0002469c8bc406580a2102c01586dd00ca01ac092873d1c663e0c4ae829e80d700ac011802100de0144362806500d600048d3808514be0242042c001234e0212035c00100ca2fdc362806f00a200848d3802b0046021c04d806b1499026e04d854f013a03642a48f550172175487f8b7d028e149a04ec001234e00ac011806b0002469c0b2409b8002469c0158023012301ac204408b8ace02e4772408780020194362806f00a200848d3802b0046024404580871499024600091a700d628c2045c00100ca1b1403780510042469c015802300d735fc70489d680cb2fdc02880210e1600ac0458091153a0e3c032873d00d601f404d80af216a002c04e8e31048e1dec30a8071070902be000854f0baa15142a38e7912b211c45768ffc813b153c3858a9d00de00ac85a800b102e091c26186c3088204aa03ec60f00f901ae0008091071e1cf43858bf700ca2a74045806f00a200848d3802b1476272c035880b00fa290a035c00101220e3c3a2870b17ee0194045806f00a2102c010877b0c2e185430786af00d601c41c2814920e6497c8a380a91ffa4982048c00101162fdc0378051081600848d38a5f01221dec30b86150d5e01c41c283f505ee1e9a04dcce5138631944e2409180020244362806f00a2102c01091a70056008c04d806f0116297c01084088137003c34340918002022c52f806f00a2102c01091a70e1600ac0118e27012219a4230809b216a205c2d6809d211e2a1204eca5f005238642e8409b80021c2c0158e27012219a4230808b14be1b140378051081600848d3800f004613d4864809b0fb63e742c889c114ae31aa04dca311abe285a048c70b0d221cf4821880f21de20440b984f115da42ca045c0010d8a01bc01091a7005602160118a2f1c12293203ec0e31782002a032d0c90b72)))) (q (q (q (ReplayFast.packedGroup 6 0x1834865830d06260d1c0fb829306a10a2e15c856719b23d5406c84f500f217341fd82bd0626189c145801114da34d4850845d072d0a7614a801b00ca0ae414e856701b244943be429d80fa02fc14a849d0036019405792d100d6246c14c40f38576189c008809a8097012c44386d4809f013c3bb8771017e02bc05d86c5053a0a8c14c807905760afc160809b18fa058415287f5010e1b3c2c880f2854b006c032804f053201e415d809b18fa05843b583ab214a004424e8bb10002052a151c299026a127414e804f00f20aec04d8c7d07be055a14ec2b900360194362829d053201e411e82bb01350a7614c858d009e1ddc3b880af017601e415d82bf0582026c63e8161053a227404386cf01e50a7602780790576026c63e81610b1a1ddc3b885728523050400d8065017e004412a849d17620a42027c04f052b026c15d80788523000414a425f82c231d2027c291010e006c03280bf015e01e415e86270022127412f829d0b220a7c5868243176216b4027429d84be0a4403c82bd0c4e004424e80870ed6006c03280bf015e0a7414f8b0d04862ec42d682a18002356214fc4e30a4a116c094860d1a69097e1488079057a189c008801b00ca02bc2c68079057a189c15c80bf0d8a0a7411ec3df047608e48528b0d00be0df412f823d0bce04a214ec49d05820afc04386cf0eee1dc405d85b301e703cc04387630ee21652148c6c505220a6631382bd00f10a563b587711a8103e607c8128852320a4708428f90520eac0cb90c10fee1c4c7a8428d845608940054285905207663f887ef045a2c420adc1ad0372056c060419790522d3a09ec1b303b2065a00dc61b027a2c9400d40f3893615c200dc61b027a02bc142849d0d8a02cc00d81010c4e0f1c0798111969a01aa079c49d0166189c1e38233015e1f2430d80bf01e60574088851d051a090c0be856709c50a3624e85ad09e20a3483c85db0016159c29f853d020e199c0f98b1d1502030c187428d893a02cc31383c7017e08ac0becb4300f90576122923b0045044678d8d9b2532090a079c49d0166189c1e382330fea0e1c057852519ce008c08880f302ba189c1e38048820308cc3fa8387093a186c05f80af21420ebc080806f02fa01f40c7828d0a4a14846738457048a008c68391c3024e04a483c8c8d225e045434881e50e750a3605582891a6a07ba144c6130c2202d20f7c079013605a415d9252831f02bc968806a82fb08cc24e861b0ace213c28e8ce708ae057405a804f0227184c72a4101816612740768101077e043c016c233015e055c089806b005a31d20abc2c9017e02bc03e92d100d634d4309861102524c6c5c68242822734d404b861303061844112812903dd040603c8e59017d00b62d6815d04861314577401b81660a1424e80bf0b66006c01683cf100100b600d81130c4e02fc142849d0b6602bc3e4802d09b21fec07ac0fd01fe041469a813b0c22184c0c19217001500b600d80bf050a12742d980af005a013e63a806a805b044c31380bf050a12742d980b3015e1b2c36480bb01ea013c0be8101077e0f44087883910fe00b405f854f02ae03bc066415780fa154428185ee81df0b240774101817e234c24e404f8b6602cc05d804e81eb16cc05980bb0b26013e41e884b07a2200200dc0bf050a12742d980af0f921b2c36486a1003603d4559804e81eb1a8424e80bf0b6602cc3e480bb07a222a441d85930ae903be53480d914ca34d200dc0af0d420a1424e870100021bfc0898627017e16cc05987c90d961b2405d811100360efc1e8810f1152212441d85930ae20b2405d850b0a2234d403e818f03064c6a00dc0bf093a16cc00d87fe81bb01e418a810101a20374060401b822202fc05980fd020a0b2469a86110c26037c05480ab016a01e403780cd02fe0cb407780f511d6055c00d4113817e0a1424e85b3016602bc3e486c901760f1c3ba88010ed61bfc38086a306c20d9c1c5811310950a1e15e83c70f9220043518360850b186c09e86c510362c945f981791549098e1fd87250596098a13dc47311f1078e1658fa9102e3a9446d800a810726a4010c9a30042020c01386e902c5020e03c855d0106077e01287a6804301e42ae8083004a077c01085ad194a09ea010c02100f2157404180250bd613f40f1827b804e1e9a0f1c1df0e22020c03c8025194a206c0f18b290e9e058c88a8673053217344d24021826a1634552802084ef206c3bf830483bf26b40418079004a09d407dc0fb134506d653781de8107208c0da89a904de01e44d1855d1ad211bc3d389ab135a020c0b242759352315403c41b584de01e40178a5f231e1e9c33981b5115905b60b6800a84df009c3788162836b01e40128b8d062a208c137825302ca0ad41f781b484df208c5c683eb04de176c6b5816706220c3421b81a3056a2ca40fb426f87d6208c49242698c2607c44e942618d2207ac49f425d8b5e1d32030c5f300c1096640d84ba8103184404041f59a0607d212ac56f0b5509462b785de849f15bc25a424d8ade12c2124c56f0bb1008e2c48022848b160401142438b0a008a094c1290045047e08f8022847f12a4011423b8b3a008a11cc5a1004508d62d280228237046c01141218242008a093c127004508ce2cf8022845b168c011422b8b9e008a113c4ad004508962e580228443) (ReplayFast.packedGroup 6 0xa2c4e281f5031214240a8909f0f7e05c20fac0a502ca0a1434b8169056a0a1c37c875309d207d2143c1b70136270411a8165050a0a1c129418980161a5c83c818917621422145c1b7013627044ce878308dd0a1e04d800f0d2e26743c182910cbe0a1c14582938c0e2f02148cbbf01350a1e04d899d0f0616b432f8287051711bc4e242878c0e2d2c3c7800a814b270404d8235050a094c0b4809b139626743c180a4846b0594142869702d20ad40db809b133a1e0c129840b117e1ba411a8e451382026c5da8c0b0cf6181c4e24285835e27040db8d690135095e0c29078846b20a415a8f8b0dde2db458883a2845b0ccc0d04215800234ea109c1290485082e30386890f45078e1ec884683ab0c6c037412d825a02ca0c0c11d03024a82071c0e30383369c03e402d8d2e0ad466a401b805a12740e081d5003600b4017849c83ab04d405f806b00fa305c042401b805a127400d813500ca02bc3e780bf0386021c09a80b30b2233cc03c41cb99b249dc7aa41c39036345c0bc8d448383006c0328607005a127436286891e0a072c38888f9037e13a460541bf92161d4c109840e8337098c0f1417d920a242411587a280a30ad4028807280331a3430380fd020a07540f587a301c20062098c1610ffd04660be80be81cf1a5c138404ba63a1a5c138804b024204a430582d30c7e07e4268824480971a5c121819d046a08b416984b31e5a017c27382b1128100b63fc801b00ca02bc362802d0382021c36786cd0096189c02780ff00020464073869701e104663fc80ff00d6046463a8b4d171205841df809b0316334208cc7f901e1039e3fc80ff017e18fc22e80f100d61f2405d81f9026220f45a687e50bc5013e31380bf0c0e2ec43448265009e0ad40fc8271016e039c03e8ddb175e299c04d40e78d1209c43038bc11696302c0058753022e1be45c4809a809f189c3fc868904ca13fc08280f080970704016801b00ca1fe402786c50096181c5d886891e0a429413280bd178215a460581bf0232082c07387a282333c1434481c303364e7402f81190701082e7fa820b01cf01dc09180e70701082e83c818921d906fe3448607014207e41388560817b1a2413282d11762429430387f901fa082c04d807b01420ad40fc82711bb601c405b81bf01520efc1f180bd0e76073c17a407b97621a24132820b214a3c1403d83e307c241e4787873b21aa376c210874e80f71a2413282d10c0e18fc782807b23c6387465e407b80f61c4c787866a8417429478286890c0e0f7c4a3820b01ce0e04091807120f24ecc02f88f909d2242a025c02d0036019405f80af00d60004025821500d60a14060825701090a1603587f901fe1b1434b826505a209c409487c90ff62d342d683bf04860dfc11d90a484e318346e042578cfe17f46308ff104ad012e025806a84cb182c6384257839e026c1ef8d350592062c18941c18036019401681c1005a1b1414280bf22d202ba10ad2d100f9070619c806a81f3041407e834319b23d548818daa8143181c3468e24809745a405f402d815e02fc059802d014200b403781c1010e006c03280af0d8a181c02586891a7e18fa025c079016602fc3138389009608cc2d98286809702cc31383c70f9202fc36287f51ba6130426f884f02f900b603c80b3017e03b40e080870036019436282150c4e012c0168e588097070410a8627015e006c05980bf02fe02ec07c804a805b1fe405f80af077e043c48d806b22d208cc01690a2842b02cc102cf71017d070600d8065009e02fc36282710b1a1f5c3ec8591038201e407680b30ff21f5404880af065a0814055852508b6117416d81ad1e0a01ac5a683bf078e043c313811d053e0a8c7298fb70f59081695880b2838302cc0578065017e0704050c0a100d5070603787f90faa02443038bb10d123c1431f92d508b609943d6805f042602e44278f4881432d3463a83cd019d013e00d80650142085424e80bf05161dac3b180af00f2019c15d86270136013c2c681c100d631d42d685b3053e090a0e0c0790576026c3b580a10ec6085403386270036246c032404f815e02fc02780b3051601bc0bf8215093a1dac050876300ce189c07c80790576026c060801b00ca0704138891b00d60334102404b87360e740254205866e05fc5a683cf0bda095c10288530da909c603c820f841e02ca0e0c0670c4e030c03780b3017e05fc05f891b0bde05841498d3481f31b1425b84bd097e1b3404390a10fea09c411940a18036019414e8299009e08543ea809103fe1274059828b00de0ae405786c500f2043415d832d01360a8c0e081c5054a0ef402f8bb100d62d341df837f01420a4407c42a58d9a1b3c05f806f02fe02ec098884310e632b2151c697015e179c7828641086a01ac30692d5169a0ac415583bf00be01c498d429d8516013c00d80650d8a021c14c80b3017e01e434b82bb01360a742608641086a021403590a10fea08cc4978c1700fa062c892429d80de01e41968697038a34643fa90a108ba100214ac1290151085610a82948527062c758421585260a2c02782b9003601943628079057a189c0088d3507ea062c18683130186085410e8647224a117428a90a285270a2c00d806500de01f40b087770572028c035905101090a2e00d8065052a0a7414582b905320fd43be86070c16)) (q (ReplayFast.packedGroup 6 0x20623b808082070a3c34882b5030a41e45a787531c2a10ac21182d1020613ac9ce825102520dfa081c69120f21d4c3c5817708ee2954081818900ba421a047c16902ca031c0268151003e006c313816b169e095c047416b80f220a40448086811f02940d5801f0c4e0f4c0b48165018e01340a880bf0d2205c43e48105056a2d3c3ac92d516761be483c8d97099a05cc0b58805011d05460d5801f014a00040a881b683b3007c313801f017e05a4043882902e201ac0d580a5009a07642d981ec82a3007c0b48165056a0c540a88911010d05460d5801f000201ac00d8171020a021403c804d014a05940fa80650d2e02fc0fa80650f0e04e463a85ad1a3a16340a841f58f9219dc6e382e70ff907561138568836f2e24313417b8cc202fa0b7c2111079050e09381748263015430785f30d76089c11082190ad2002c088d0a500d103de1328271016a0b5a040c4eb0f15007e00f81af014a0c7404089a8803f059434b804d02ca007c07b86f902d20ad43a888290221007e07b86f902ca029418e8083136a01340638169062a19cc583801f135a0284303863f1352117402f82b50ea60ce40c38c0b001e0a4c14540f7826203dc007814282a3099413882128287029418e89a90ce6059404189b5005201340638b890ff6267c2d6826d0b66159c0a1826504e20b447fe8129016a02a20a1c7a10ce6029418e80c7035e31940bb89ac826303dc088c0271b16463a07bcb2502d101ce3fd83030bd50136052804d063a26a40268073035e02066b481b6809b05a40b280c703aa01cc0b186c5010e02fc0a1816902ca031c0ea81050356013405f8087062a01cc15a80a501021b6c5fb8187017208d483885ad0b6608e41228ce70a4d02060b48165018e075408281ab009a0204043831500e60ad40428079001e06bc0b186c5014a05c40aa803d1d3e18a43398677035a01ac11480d303ca07a423a90ed019302d4209403d817e021415d80bb062a01f40b0803b031e1a443bc86290722143c01e404d817e02040b48165018e0754043831500e60ad404280a500f20aec05d800f035e058c362804d10461cf40d581050ace01f40b080c902aa1de4286850f0c5200f60d681b3046241c4419803d07b20f6c13c884a81930c5436d8bf7030e08d4098404d817e05a40b280c703aa021c03c82b5014a0c5406480130db62fdc0d58105030e0e8c1d4813f046a01343139071012a16b412140c9810205a40b280c703aa021c18a8073056a06bc0b880c916760eec081805d210e19cc34883b8819302fc0b48165018e075404383bf0ace03940b080c90b2204d483881aa819305a40b280c703aa021c007807302c633e2040c07302ca031c0b481d5010e003c0b186c5017e0204703813481030c540b48165018e01cc0528079056a032405f8085035e114c22681d5010e02ec00780ed081606ac08281110e7a05bc2b380f703ea2fdc0b880810dc605442408f571c4617c42cc817a8103159c2268677091601ac394808116960a340bb41f580b6061c11a87fe81ef01cc18a8165018e05bc2b381110e7a1d0c39681ab017e113404281af0b5a16cc0bb806b0cee03dc230895902a22fdc11c824481ef159c2a58e83013240cc02f80f70a3d05de0698bfd0a8d05be0b0807d020a05a40b280c700e6029403c82bb019202fc04281af089e114c0ea80870176003c0b186c502de05dc0c3930d0be22fdc245817102aa1b8c3bc883f0a1e175c311416f82d2031c0b281d5062a021c0d5810502c205bc6b2835e82df06ac0b48165018e01cc0ea808702c605ba088c1ab02d20594063807303aa021c0b186c50b060c540b48165018e0ad422681d5001e10e421883a3030a0efc5fb8171023204442b3869101022f049c741d5856a2db441482848193031c226807300760324043800f0a9e058c36281d517ee02e41ea41d58a9e11340638073010a00ec246848301923f240a881350132095428e4151818e05c40b28169062a06ac08287c916e601ac348808101a62f045a5847517fa002c2a384130b5a02d43fd81e5163103268d48f44818f029412981d500f1001606480c7000901ce36b826f02ca02940a8831d010626d412981f502d20c5467080731d3505be362858280e72de40c386eb056a020c4da89a900e6159c145407396f202e40c3810921ba3a0c1af863d02de0e84039426f84de0544052831d010626d418a816904a60efc1e9899f05332de40c383a906bd09be0528151063a020c4da86e910c905460fa80a502ca05a418a8079063605440d586e916f2009c043806f0d8a09bc0c382b50d8a0a462c1842e8237046c121426f8ad2022431341518dd2021c0b4826f026a1b140a842878e4e340a142c3b3074507d605286e916f21bac36b81f5050a2b9c05f4285820a06ac0b88027001e059434b8169056a02941428253063a0a441498287036d0a460b481870356029418a828b934a2d0c5d783bf133e4294217428788de26b2142c00f062a01e418d806f030e08d40988293022108d61df83d3085e429431341f5804e1b1409a8083063a021c0a8ce09017d02960b48165013626741298285056a1a5c05289cd026a208c1f780350d8a1ba44e089cb01361e0c704403590460ad482e8e45006902960b282850d2e05a415a88ab133a1fe411a89cb1382029414386f90ea6) (ReplayFast.packedGroup 6 0x1e204fd03f0181025e05f80b30c4e40fc06080d51ee201ba040c775017d018e2d980628087010c00b801d02c6009407a802901021dd44e8408182c600947be80f480c71f2c083401d802e01cc00e806300de02cc03c82050c4d018e0398017018a0076119884f1e8a339c0ae401780e61f5400b806300e6007404b8081013e34d442b86150395027e0318097022602fa040c0bf01660334037811310ae074c07f82c902fe16cc36c87cb0ffe1fec1df86f906260c34061821d043638ac3a9401d80c601cc04b80bf0102159c0898d351eaa29a406c84f5088e094400e813b242d02060318097017e01940428073022634d416480bf0b6602bc00d87cb22d201ac30886130102037c5668251013e098407741138166043e81a809a81df01e406086851ea5027e3ff83bf013d025e03980c50ace025c01480630f961ffc1df810f1a6a3d5453480ef2245043e03187cb012e058c01280f5255635a40b640f594523eb44fe40c5804a058c055c0cd0f4d027e18682610185025e012806302c616cc8578fad1451020669a80970c220fc41f980df21da1532031c0730faa018c00bc9b5093a005c71b8a3280c701cc119808104560a3403182250b5a02ac07a80af0f921fec3ff8001077e027c08740638466091c03186d90432428a055c0ab15121f245018d69146d02ae0398233010216b40ba854f019a148428e80b91336428422b80b50226072c90f409f830634d2040c151048609142b384e3243901fe0a189ea80e7020403980fd030a0592039c0fd00e601fc0408d1904661f2c04f80b300fa02fc0b08b9701360b245c28e2e813f08cc3e58d19075a04f406286f9077e177203fc07f010326d424e89f714662ba450c407f80e604bc2d385a9046616343e58185016601f405f81610a16063c5cb809b059234d430890690102148c03f90cb130102060aa8b8509c6218461c4073813e1b643fa838721420ebc0808185010a01f403280bf010202ac2928ce71fd601ca040c07d017e02140f782c90101040610c8023003f007c0939104813f0614059849d00fa02bc05f8161031e1f240808249172e026c1648d350c22184c04f85210a4a01fc6739069129a432c26587f501520db4091907902e1027e69a86130c220b2405787c9246a027c5a183bf062607cc98d4101830a01940b48b6d0201061601d817582c6077a0b8c2c91a6a184c90b90cb062607cc332821682db398c4fe41698242031c292851d017201fa0b2c0b30c4e058446b4155851234d20a8ce1f0489052e28e825b08ba18dc8514149829204fc0638524828728cc1e389d6827b2f643fd85b31419031e0118f1b048503166b68b35141902f65198a27147902962d987cb243d023e466852481032aec039cc1700d5018e882908280b7073c06d867718c1010e02180b2809f017c68c852102921fd2026cf551732018c66c403d844e091200ac0151c7a2bb402d824c806b3b342a2401f8242050c71e81288007020401d8002800b0f4c5e24003803e02040b08031026a06ac072816900061be400281cd001e1fea002c0030df2007c0408161006204d40d580e5196e05c2001c01f010a00140408161006204d40d580e500fa0134052816502d201cc0b8800300d6000423680350a71000e00d82b500f20aec0cb8027010e000c03280bd009d000e03e82bb0f9202fc05d87790a1e05840428391007a023c29c8469090a188c0d980031c4623ca047c2e9168501ce00f804d02ca05a4039806b136e32ba039c031026a007c0b48085010205840d580e500fa013406380a502ca0c54324846d011e19cc34b81af0c5614e2002c0810076059406280730d2e0012039c031026a007c3b6808102c206ac0728bb8800b007c0b4804d02ca0ad43a98d9700e602143b985f50102058401881350356039403e80a50d7605c430286030a6a171c0028245004609cc275816c818b17d400f804d02ca05a40d781550bee031403589b70d7501ce2c6804d006204d40b4876d003e02040b080bf035603940b282b500e500d617586548063007c040816902ca00d404381cd02e21f3c15a80a5062a04f403580310de224440ec413d803e02040b0816902ca013401a8087039a05c43e780e5014a065c14786f90e22189c6c081aa806b0204072816502d2029400f80790576013406387870f8a00d40d5807d00763c2201ac2b50026208c1f780350d2e05540e0408182d200bc04040d78b2202fa040c01f062a05a40b280c7009a0204854806b039a021c0078105035601e405d80a5017e035c0478697035e1f941e58211027a388c4258fab1079050e11086150d7504f61ec8b5e8207003c04380bb0b2a17dc1e581030da606ec3114103857617dc3bc8095108620fc6a0886d0a221c1411b813c811f0ad4047875281ef1a5c07b40d7839a02fc37c91050e1a2e240c280d70c4e15a40818175024e16cc0a541038b5a052a047c2b51b2e023c02d805d0a0e050c3138b890df2040a0a1c2b50ad2040c88287371615040e35f8dd51e4218240cf8228811f365c96a87370d7e3c8411486c7112d020608281ab003e0134063816502d20c540a880bf011e0a3c043810301021be483c87150272035c1f1828d0285020618a816902ca031c0268151011e040c147801f010e009c348801b03560ad43a980810ad20a420b5c6131acd))) (q (q (ReplayFast.packedGroup 6 0x19406f806b093a01e40438627072a00fc613815b01e21a4403a8f830096026a01fc097010e01e4313808502c6019406f806b081602fc369810b018203c40dc80f900de038401f410b856a1a44085400f801e0702004c00904a905fe0048192802300240084179801e0a0a0bbc00f113105d600787e482e3003c111416d801e0a020b5c009040d059600483ba81d3003c074415d801e4c0a078c00901e1009e004802682ab00248964153801e407a0a8c00f02a5053e0078faa8297003c53e4149801e388a0a1c00f0b9104fe0078778827b003c5a14137801e1fea099c00f0ff904c60078570825f003c3ff409180120242043c009010d04b600489f4825300245214123801228c208cc00914a1044e0048a06821f002450b4107801e1f72081c00f0fc50406004899881bf002424e80bf00f2021c05d864901be02bc00087930dc60f2c108883d18ea16f42df884b1af609f463040df8012127405f8079010e03ec0318e09001e002404386c5017e164434f849d0f2619243ef83870206026c1ef82c918fa30c4661837d1bfa091c5e181f70626334c06f9105036a002a031c0c5003e15a4112806281f7002400787930bee01e404380bb0c4e0e54101808107ae212c3ee821101e50386004800f010e01e43138395017603843ee80f38da61502070c00f072a166467840c9803e03140ea8022818b02f400f90a515c20dfc12082d100be088411c8022818702f400f8b0c812f025c2f480e0817b08ec36d810080c7089c0ce403f807e018a04bc097002600240078097026a02f451d8a290b22030a05ec107012e0024007813523da004c10f814f1c1231a41944097817a002407980970192024406240d398221d3a062c0090d2247b407d87a70a9e0334069817708ee0a3438a80c481eb0f340ca40e38d8a087c30787090d7a1aec6cb8c2d0615025e004809701e60324004802923da1a4403a80fb01c61e9c6b4854f019a26ec0bb80d30b5a0a3423a800503d22d2c5e881a900a21dec09490731569038e00491ed01e9028e36280a3043d032600480c9012f47b404b40c99496002407191ed020e480c34080c913fa16dc4f240c9801247b490186810ce61e9c08380f30052297c2a789fd019a04e41a6817701a61be427a847502d60324128410b8d8a429c10f4107801247b4448920281f700248f681a681e700248f6853b2405038e4d580e10d02268a070c0091ba1030e8f6828280eb0d0403a40b188f230c203ac075008207ac0c683e92061028e38481308143002415e80f2811f0f7c3134081801e35f200fc12117ee007a03ac2b50d22303a007c009001d01ce342808480c721c4788404f8bd2463a025c1cf0119010e09b80b080132c94004403d807a090c093800a80730cf40d04031822e176a00ec0a30416047411580e1164d005e348830a8013002400b81c30012127405f80b3002e00c400e862700722d540404039801202cc00e8627002e00c430486df0466013c2c78dd3011e116c01c8043092a04b406040438c121b7c34b81f91ede09c408f92c50486365c863828c8073127431383c70f9a046200ec01700621824004849d017e02cc00e8d35021d00c6004849d0166010c313803101fe0852018c0090086189c24e80790166005c025806300e60c54018832b00720302039c607078e01e405786e91762130434481ad1782142466e875b0df206fc4034063809e005a025c009093a02cc0218627078e02bc3e481188087002424e80af010a02fc00b86e900c601ac8b48017001201ac02180af0466012c3fa80c121420ebc33f845d1dd614947a2809b1ed6030c7588d348087097c0574009801201cc00b80a10086206c68b8d45151e34642d3826b04ce14242f3875508f61c642e6800b00ea2b72050c009010600940504073802e181c004804310362ec43448baa80871ba400b40098012279400489a113d600940ac4009801201cc3c1804301c603be5198a0908de2912071c783002e1ba401280290f4e480c2a78a5f0352033433981331506099413881ad1ffa4494320400980e61e0c0218025002e028437487a72406153c06686730296099409781cb016a0022050ca5f168d02760e4920280e709d402189ad004a03ea021c017098206b40218063150600940d48b4680c7005c34486e904ca336a021c0170dd2312c5d889b51352010c4cf83c71ada013e34486e904ca13045d8860704661fd414b826b029204fc0278be50e12090c8e1895d0cdd010e00b891b21421fd468c85a90a2a146c0508bcd013a216200bc163002e04d4041804300e6019431387d3057a018c03585f701de09dc07140ef80e6005c021881b17e605e46e98aa51b26331a04fc46100763862031c017010601cc05980430c4e0e2405f806510362ca45f983bf02f23964552806f1b26213c0318259013d0316155918880e7058c01280c500e628d43f09202818b01cc0128017010606440b192031ad219d4500407380e6061204bc7a7145215744ff40738086005c0398d53004a020c40d8b290e222fcc5b190b107fe0e1c6e983a103ba117c2848e1323524452039c19b0596098c08e881708ea3aec2a6406390362ca465289312319010e2f28016803b08cc36c87f50202428200bc10b002e01cc00e804300c60192040c0ff0ee9018e0598627017e018c04080ff012e) (ReplayFast.packedGroup 6 0x29c03380550151029e006802700f6069a049c027034d01ee00a8bb10c0e07e411c868917822d2c146811b0015018e7be811280771be409c4035804e00d40338015001a00ec3d3406180aa01ec5bc823902d10156344860702fa336a01ec2af151a378201dc68914be03340d48d3f008100d600a800d0d12181c0138bb103f200d43d340338d12181c3848032806b153c52f80cd006a0d340c380b917fa042200fd0e900a2005c300818b214a08fc23884590895005e1ef8c7d0161003600a802700aa01e424e80bf00d6005c06080670c4e003405980910c76026c01e807d011a01f405f85f9010a00ec386870f08da04ec824801f1d96008a01ec2c9010e01845c885b30541003602a8027002a01e400b80670c4e01ac05f849d001a01f40b0805f01190036313806b017e018c05780010c4e02fc043813900f202ec00a8027169a00f41df800d0135018e00a80630b66017e36b8609026e017c097401780d602fc24e80170166022431380a7012202cc043810b00e31a5c36b82e104ca11740384089878e04f4049401780d602fc24e8089002e029e03e805780ae023200bc08900d602fc05d8087005a026c00b80af007b05d40a481110422082401e4089856a1a5c03580bf010e022403e80a5a5a235dc05786f90c1200ca044c627010e027400d8088813b1a5c30486d705c209c4132845d00d207e42d685b30472047c1214061859234d456a860b0316060414a405580aa009c04e802700c1003600681fd1a69003663e83df059234d4671823d0c16062c109829f001a380c1464061a4061e9c2ae81a50cfa280202fc15d077e1be49c98061038e179c73082d107520dfa02ac02700aa069a02bc6970dae2e4413282d080ab009c0778027002a015c04880a700aa02a405e809d08ba116c038805f014a2de202fc45d08b601c434b92d50562017c052c0a5012d01c616886970c121b5c06981f904e2441403880b711f502f634b8041019a23a2054c02703521e9a053c0150d2e009c3d3854f019a29a40e5843f008101ce4d689a9004e066202bc0570252009c091846f022500ce36b803280af009c0d38027002a015c22e845b00e602aa04bc1210472031a039c34d0ace01b405c8187109e03dc2c686c502ed01b634b8b7903f209c40534057802a009c34b80ab0083159c1cb8e832681005e15a86970c121b5c170801704e2099422e85c105a242940fc807100ae0dfc020841d045d015690187a7039215745048a0100da26ea01ec5bb107500c616483df06821a5c14c827104ca432c05a8cd1015218fc038845d03f100b616483df06821a5c63e8c73199218945c882651c5a2de41d490c51785005e30486d70059005604b80bf010e005409a859102c6004c0bc4015802a025c04380b3093a01e403280e3002e03fc01e810a802f025c032849d002a02440718031010e02cc03c805502c2005a02ac0b3093a02fc048808700f214a402a403d8c9219cc7c18073039e036c1e1809a806301ac04380b3017e01e405d80f302c2037a011c2c9017a007c0b58fb706fe017c0a6803d00460884113803081e702cc05f806b010e043403c814b0a52024c31380870176006c30f80df0b5a16cc05e801f0486067411c8221044e48a402f82d105763edc09d809a81c7005404b80870166127405f807900ca02ec071816101fa037c03580fd02c20244059849d010e005e46b801681c700540488097010e02cc05f807901e603ec08280e3211e042a071c0b3010e038c0a540fb812e02fc00a809101e614a4059849d00f2021c02ac093002f189c08580b3010e005c362814a802f1c2430780550d76034c6cb8016812705c404382bd1a760f1c46b84e51eca3f54067809304fd03ce04b80870166127403c806502c601ac07f80fb01e6042e00d814a81e701e4059849d010e02ec06f85ad0b66007c45a824281bf05c40ba92d90093212c01fc14f079605ba00ac097002a01e401f80fd093a058409b8163010e02fc03e80c50c4e01e4051804b015e01241df806501762dbc70487bf0b1a050c0ab809a807f01f424e80bf00ca058c035808d01be189c03e80fd02c2127405f80870176012c09783bf042200fa06fc0fd02c2127405f8087017603260ba815f025d028e04386c50036028c30787090b22142c35d84990261031624e800501e201d404d408da5a202ba025cd1d1c121634064403f818a305c0254015812e019401f801500e6030200ac09700ca00fc046806b017e127406f80f30c4e0054057807900ea0414085809a822322a442383d90265042e04380bb029e0f2c108883b02921efc09b81330b7a078a00ac6730c1e1c246968063178201cc70a8569002a030415a81d1213e044487640f3812e01e4070c089010d037e032808700e6042c060408d8cee0212036cb890c960232034cbc5000a0efc300809a80a30b2487481e72691012e07985b30b221b44369879302ea05b430e884b02a217ba01fc097017e01940b180df00d600fc00d80af0096025c0328079010e058c5b78e090b1a324c0d681b901821a4402881e903ca0a3412182450426049c44a404b812e051c043403f812e058c03280df00d602fc043803f00c6382405f80870b221c2430781630d8a042c2f9805500c2012c1c380368097183c618806d0ce2075c0ee90ed0ad201a201fc09702c6)) (q (ReplayFast.packedGroup 6 0x1a2400686270592078486182690e2609ec865400d800e01e4005800d00360382006c001000a000c03a803c8017001c24e80050002000c03a81a100f20cc403780bf010e0b9418a802700ca033c07c81b9018a189c63e81e1008a430c03e871303e2432c051861108e6012c33480af0ce6324a003c001000a000c03a822d135200840028001000601d411689a9007200a418a80f1133e078402290c30e2607c4865847311f2268c6b489aa800300140018001002600440418135000e00940bf810d02f5001e00280030002004c0088083026a009c003822d00a9001e0028003062a208c1f5801300220ad491b843702aa05140b280071d9e204a004c01b0075001e15a882303b622b41f790930bb5000600380ff000a002403c849d017e01f40b0800100de0cc419680c10166002c34b82b500d601f405f849d014a021a005c079000a01ac001802700ca0cb405980bb010e03240054001800e00240b0807d017e01ac24e807901fe0014007800101a202cc06088d700ae189a000c00f000e00240b0807d00d6127407f80050006009c042800d0342019c33f8015015e0004530401580be189a006c0bf001a063a007c0ed000e00240b0807d017e01ac24e80790176021c07f8005000601942fb80850cee11b40c78a7b0df2003c00a80d10166030412e88d70c4e014c0028003025e05741df8022802b02fc002800305ca009c205833f03fe019c3138c170185003e01f88748017189c04685f701861644285803705aa04fa004c0270032001c0028027066a00244b78977121a25b2004c00b000a08b419a8007004a000c013840b05ca00c400680ef01fe002452f918f039200cc1eb800f142228048a78a3f1aee05b437f884910b6032c24481b1008617c2007c67b13f24b44501400d80621a5c15a86090dae0b84132864101ce117486580b5038a07e454b824b022e441414d80408017001c0138a5f009d00260878129121a044a003c0050006002c03c8007001201bc198832d018202cc016800b093a02fc07f800700120034002800300f201bc19880c1065a02cc05f8027003e06f40438395013a0072004c007001602fc03c8087000a000c013802b001203440598091018202b401a80710c4d002605f808718fa02543134007801602fc035849d00f2001400180ff062a009c032800900de0cc419680c10166003c2d98017010a00341648051008a001c02d8015015d005e3008069011d003e03c800500de0cb40598331018202fc05d808700060214007862707be014400b8601044a08fc852823b0489003e33b81750102003a004c49d062a03647aa856719b213d4015825100ee059c0b9810917323d0c1888f2f1dfa02e416481a303fe02144ac800900b6017404c8f5f015d00ae7aa8cd909ea159c04380ff062a0a3401580d1016603046648b7d0a3a348c313402b81b231f40158626801701cc002800b066a00bc4bb401f87be007a020c6d7220a1d4a017c005066a25cc013846f12d900664d481991359005630a9105095637541d48016801f0f5c024400b800a009400180ff062a03647aa8c7d009a336427a8d4f1e860474045800f051a07ec0058009056a055463b400f804a000c0138a97005608b44cf4005804e001409a80130106003c014801b002a03940088060802b006400a800f000a1a240148607010e020c09a80bf0b22083c5e0882300fd00660078029004e00140418087002604940088627072a006c03d8134801f00140098019010e003c086801b02a6020a00cc027034e009c0558019001e00140178015000a1c4447c868917fa38542b3804700ee0a1c5e88867016a0452017c2cb1ea9006601381a70032009c0554019801e009c020802f0082003c0028083026a006402c4041800a020c020812302b2044a02cca2b0b6e27ba020c0150d2e001400780130ace010422e845b00da016405c90dd109e16340a080e905a22b5461a402f825a04a45bb8100801f00140418015004e00bc031807d026a05840078711013e23e2007c135002602bc050806b0bfa003a03fc20102561734878402f805e001202ac0870036015203dc0d70205018e0138005005e069a030c08700ab02fc01dc6270b223452003c3f3000d00d608580868033009c00c91788067276c33d89d0803b006c08340198cfa19ec4c44005800a00a40438079017e00742c8820f000a03fc00a8029003202fc00e8087004e00ea00ec005020a03f407f801d00290036043859101d5001601a80bf000a021c2c88079002a003410780bf010e009c019803b807a00ea019c0bf010e009c15a80330077006c7044005806a02fc24e8079010e005400686890c0e001405980890c4e246c04d82bb1f7606b46f08bf5012e2ada002c015006a12740068027000a019c01e80610c4d001600a8bb10c0e0ad40fc8075006608e404d807b02c200140b48626806b00ec0918a3313fa018c00a800d00aa00d4048802700fe02a40d3407f806a00ec4f58a33024626a40068649002a186c013807f01261e9c09780f50a9e03342d686a680c73ccc4c7403b80aa00d401d8119136a16dc4fb403b804e018c00a800d00aa00d404886890c0e024c5e08201014e00ec7f240a78b6602443448607014e02a63448bb10c0e2f04038824f124e336a053c20d1ab21be45b24055804e069c00a800d004e) (ReplayFast.packedGroup 2 0x219240028003000e00940bf80b301ba01e4195832d0e2241e406080db00de127481880d5077e03f40b09070800f00140018027000e021c03c80bf001604d400980110011002e00380050002000c03a81a100f20cc403783150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268670 : (runProg 6 (evenMask 217) (s2268670,get4 s2268670 0) p2268670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h64 h90 h100 h105 h106 h112 h120 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2268670 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3235 u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R Z4107 u100 100),Z952,Z952⟩,Z1582,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),Z1800,Z2661⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,Z1356,Z2022,Z2821⟩,⟨⟨Z760,(R Z4032 u90 90),Z760,Z760⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3297,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z988,Z4135,Z988,Z988⟩,Z1622,(R Z2562 u178 178)⟩,⟨⟨(R u65 Z402 65),Z3904,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1187 u56 56),Z1881,Z2703⟩,⟨⟨Z616,Z3978,Z616,Z616⟩,Z1381,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2846⟩,⟨⟨(R u65 Z830 65),(R Z4050 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u106 Z2362 106),Z3072⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3376,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1039,Z4155,Z1039,Z1039⟩,(R u65 Z1673 65),(R Z2589 u122 122)⟩,⟨⟨Z480,(R Z3923 u112 112),Z480,Z480⟩,(R u57 Z1226 57),(R Z1926 u166 166),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3996,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,Z2205,(R u120 Z2898 120)⟩,⟨⟨Z875,(R Z4069 u112 112),Z875,Z875⟩,Z1535,Z2393,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1746,Z2632⟩,⟨⟨Z519,Z3942,Z519,Z519⟩,(R Z1294 u154 154),(R u7 Z1976 7),Z2785⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u157 157),Z2242,(R u57 Z2917 57)⟩,⟨⟨Z925,Z4088,Z925,Z925⟩,Z1562,(R Z2433 u112 112),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z973 u148 148),(R Z4112 u100 100),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1586,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),Z1805,(R u120 Z2674 120)⟩,⟨⟨Z576,(R Z3964 u112 112),Z576,Z576⟩,Z1365,(R (R Z2059 u100 100) u112 112),(R u120 Z2833 120)⟩,⟨⟨(R Z787 u112 112),(R Z4036 u100 100),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1482,(R (R Z2327 u105 105) u125 125),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3305 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,(R Z4140 u112 112),Z999,Z999⟩,Z1626,(R Z2566 u178 178)⟩,⟨⟨(R Z417 u105 105),(R Z3908 u90 90),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1194,Z1889,Z2729⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,Z1385,Z2170,Z2858⟩,⟨⟨(R u65 Z837 65),(R (R Z4055 u90 90) u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,(R u106 Z2374 106),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,Z4160,Z1048,Z1048⟩,(R u65 Z1685 65),Z2594⟩,⟨⟨Z493,Z3927,Z493,Z493⟩,(R u121 Z1255 121),(R u70 Z1941 70),Z2759⟩,⟨⟨(R u70 Z676 70),(R Z4000 u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R (R Z2220 u105 105) u123 123),(R u120 Z2902 120)⟩,⟨⟨(R Z895 u90 90),Z4074,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1539,Z2401,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3505,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),Z1751,(R Z2641 u123 123)⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1328,(R u71 Z1991 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,Z2259,(R u57 Z2921 57)⟩,⟨⟨Z931,Z4093,Z931,Z931⟩,Z1566,Z2450,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3259 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u148 148),Z4126,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u121 Z2528 121)⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,(R u71 Z1153 71),(R Z1821 u164 164),(R u120 Z2680 120)⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R Z1373 u123 123),(R u57 Z2081 57),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2332,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,(R Z4145 u112 112),Z1003,Z1003⟩,Z1635,Z2571⟩,⟨⟨(R Z443 u42 42),Z3912,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u120 Z1202 120),(R Z1900 u69 69),Z2736⟩,⟨⟨Z633,Z3986,Z633,Z633⟩,Z1389,(R Z2191 u171 171),(R u120 Z2890 120)⟩,⟨⟨Z849,(R Z4060 u90 90),Z849,Z849⟩,Z1522,Z2384,Z3096⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1056 u69 69),Z4167,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,(R Z2618 u179 179)⟩,⟨⟨Z503,Z3933,Z503,Z503⟩,(R u121 Z1261 121),(R u70 Z1949 70),Z2770⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,Z1420,Z2228,(R u120 Z2907 120)⟩,⟨⟨Z900,(R Z4078 u100 100),Z900,Z900⟩,Z1544,Z2422,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,Z1783,(R Z2646 u123 123)⟩,⟨⟨(R Z551 u140 140),Z3950,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1346 u155 155),(R u71 Z1999 71),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R Z2297 u173 173),(R u57 Z2925 57)⟩,⟨⟨Z939,Z4097,Z939,Z939⟩,Z1571,(R (R Z2460 u64 64) u176 176),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3291,Z35,Z35⟩,⟨Z981,Z4131,Z981,Z981⟩,Z1617,Z2537⟩,⟨⟨(R u1 Z377 1),Z3900,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,Z1852,Z2688⟩,⟨⟨Z609,Z3974,Z609,Z609⟩,Z1377,(R u106 Z2158 106),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z821 65),Z4046,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2345,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4150,Z1032,Z1032⟩,Z1639,Z2580⟩,⟨⟨(R u106 Z460 106),Z3919,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1216,(R u6 Z1918 6),Z2745⟩,⟨⟨(R u6 Z651 6),Z3990,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R Z2195 u171 171),(R u120 Z2894 120)⟩,⟨⟨Z860,Z4064,Z860,Z860⟩,(R Z1530 u90 90),Z2388,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3424,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1725,Z2623⟩,⟨⟨Z510,Z3937,Z510,Z510⟩,(R Z1290 u154 154),Z1958,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u90 90),Z2232,(R u120 Z2911 120)⟩,⟨⟨Z913,Z4083,Z913,Z913⟩,Z1552,(R Z2429 u112 112),Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R Z1794 u100 100),Z2651⟩,⟨⟨Z556,Z3954,Z556,Z556⟩,Z1350,(R u71 Z2004 71),Z2806⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,Z1468,Z2304,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z948,(R Z4103 u100 100),Z948,Z948⟩,Z1576,(R u57 Z2493 57),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3236 u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z964,(R Z4108 u100 100),Z964,Z964⟩,Z1583,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),Z1801,Z2662⟩,⟨⟨Z571,Z3961,Z571,Z571⟩,Z1359,(R Z2034 u56 56),Z2823⟩,⟨⟨Z768,Z4033,Z768,Z768⟩,(R Z1479 u125 125),(R Z2324 u105 105),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3299 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z993,Z4137,Z993,Z993⟩,Z1623,(R Z2563 u178 178)⟩,⟨⟨(R u65 Z405 65),Z3905,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,Z1883,Z2704⟩,⟨⟨Z618,Z3979,Z618,Z618⟩,Z1382,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2847⟩,⟨⟨(R u65 Z832 65),(R (R Z4051 u90 90) u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,Z2363,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3378,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1041,Z4156,Z1041,Z1041⟩,(R u65 Z1676 65),(R Z2591 u122 122)⟩,⟨⟨Z481,(R Z3924 u112 112),Z481,Z481⟩,(R u57 Z1229 57),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3997,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,Z2214,(R u120 Z2899 120)⟩,⟨⟨Z878,Z4070,Z878,Z878⟩,Z1536,Z2394,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1747,Z2633⟩,⟨⟨Z521,Z3943,Z521,Z521⟩,(R Z1295 u154 154),(R u7 Z1977 7),Z2786⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u157 157),Z2243,(R u57 Z2918 57)⟩,⟨⟨Z926,Z4089,Z926,Z926⟩,Z1563,Z2436,(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z974 u148 148),Z4123,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1587,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3824,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),Z1811,Z2675⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,(R Z1370 u123 123),(R u57 Z2076 57),(R u120 Z2834 120)⟩,⟨⟨(R Z789 u112 112),Z4038,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1483,(R (R Z2328 u105 105) u125 125),(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z88,(R u120 Z3308 120),Z88,Z88⟩,⟨Z1000,(R Z4141 u112 112),Z1000,Z1000⟩,Z1629,(R Z2567 u178 178)⟩,⟨⟨Z421,Z3909,Z421,Z421⟩,(R u120 Z1196 120),Z1890,Z2730⟩,⟨⟨(R Z627 u69 69),(R Z3983 u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,Z2181,(R u120 Z2886 120)⟩,⟨⟨Z840,(R Z4056 u90 90),Z840,Z840⟩,Z1511,(R Z2379 u112 112),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4161,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1687 u105 105),Z2601⟩,⟨⟨Z495,Z3928,Z495,Z495⟩,(R u121 Z1257 121),(R u70 Z1944 70),Z2760⟩,⟨⟨(R u70 Z677 70),Z4001,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R Z2221 u123 123),(R u120 Z2903 120)⟩,⟨⟨(R Z896 u90 90),Z4075,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1540,Z2419,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),Z1752,(R Z2642 u123 123)⟩,⟨⟨Z526,(R Z3947 u90 90),Z526,Z526⟩,Z1330,(R u71 Z1993 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u106 Z2265 106),(R u57 Z2922 57)⟩,⟨⟨Z933,(R Z4094 u112 112),Z933,Z933⟩,Z1567,(R (R Z2456 u64 64) u176 176),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z4127,Z978,Z978⟩,(R (R Z1613 u64 64) u160 160),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R Z1823 u164 164),Z2682⟩,⟨⟨Z596,Z3969,Z596,Z596⟩,(R Z1374 u123 123),(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z802 1),Z4042,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2333,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,(R Z4146 u112 112),Z1004,Z1004⟩,Z1636,Z2573⟩,⟨⟨Z448,Z3913,Z448,Z448⟩,(R u120 Z1204 120),(R Z1901 u69 69),Z2738⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R Z2192 u171 171),(R u120 Z2891 120)⟩,⟨⟨Z854,(R Z4061 u90 90),Z854,Z854⟩,Z1523,Z2385,Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1705,(R Z2619 u179 179)⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,(R Z1263 u90 90),(R u70 Z1950 70),Z2771⟩,⟨⟨(R u7 Z694 7),Z4005,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,Z2229,(R u120 Z2908 120)⟩,⟨⟨Z902,Z4080,Z902,Z902⟩,Z1547,Z2424,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,Z1784,Z2647⟩,⟨⟨(R Z552 u140 140),Z3951,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1347 u155 155),(R u71 Z2000 71),Z2796⟩,⟨⟨(R u71 Z732 71),(R Z4024 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R Z2299 u173 173),(R u57 Z2926 57)⟩,⟨⟨Z942,Z4099,Z942,Z942⟩,Z1572,(R (R Z2461 u64 64) u176 176),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z982,(R Z4132 u112 112),Z982,Z982⟩,Z1618,Z2541⟩,⟨⟨(R u1 Z383 1),Z3901,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1168,Z1860,(R u120 Z2691 120)⟩,⟨⟨Z610,Z3975,Z610,Z610⟩,Z1378,(R u106 Z2161 106),Z2843⟩,⟨⟨(R u65 Z824 65),Z4047,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R Z2351 u42 42),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4151,Z1034,Z1034⟩,(R u1 Z1649 1),Z2583⟩,⟨⟨(R Z468 u90 90),Z3920,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 Z1220 57),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z3991 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,(R Z2196 u171 171),(R u120 Z2895 120)⟩,⟨⟨Z863,(R Z4065 u100 100),Z863,Z863⟩,(R Z1532 u90 90),Z2389,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),(R u106 Z1727 106),Z2624⟩,⟨⟨Z512,Z3938,Z512,Z512⟩,(R Z1291 u154 154),(R u7 Z1965 7),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1425 u90 90),Z2233,(R u57 Z2914 57)⟩,⟨⟨Z916,Z4084,Z916,Z916⟩,Z1553,(R Z2430 u112 112),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R Z1795 u100 100),Z2655⟩,⟨⟨Z557,(R Z3955 u100 100),Z557,Z557⟩,Z1351,Z2005,Z2817⟩,⟨⟨Z749,Z4029,Z749,Z749⟩,Z1471,Z2306,(R u121 Z2943 121)⟩,⟨⟨Z949,(R Z4104 u100 100),Z949,Z949⟩,Z1578,(R u57 Z2496 57),(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3237 u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,(R Z4110 u100 100),Z965,Z965⟩,Z1584,(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3811,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),Z1802,Z2663⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,Z1360,(R Z2035 u56 56),Z2824⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,(R Z1480 u125 125),(R (R Z2325 u105 105) u125 125),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3301 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z997,Z4138,Z997,Z997⟩,Z1624,(R Z2564 u178 178)⟩,⟨⟨(R u65 Z408 65),Z3906,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1191,Z1884,Z2707⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,Z1383,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2849⟩,⟨⟨(R u65 Z834 65),(R Z4053 u90 90),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1500,Z2365,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,Z4157,Z1043,Z1043⟩,(R u65 Z1679 65),(R Z2592 u122 122)⟩,⟨⟨Z484,Z3925,Z484,Z484⟩,(R u57 Z1231 57),(R u70 Z1938 70),Z2753⟩,⟨⟨(R u70 Z673 70),Z3998,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R (R Z2217 u105 105) u123 123),(R u120 Z2900 120)⟩,⟨⟨Z884,Z4071,Z884,Z884⟩,Z1537,Z2396,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1748,Z2636⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1322,(R u7 Z1978 7),Z2787⟩,⟨⟨(R u71 Z720 71),(R Z4016 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u157 157),(R u106 Z2252 106),(R u57 Z2919 57)⟩,⟨⟨Z928,(R Z4090 u100 100),Z928,Z928⟩,Z1564,Z2439,(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z975 u148 148),(R Z4124 u112 112),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),Z1813,Z2677⟩,⟨⟨Z578,Z3966,Z578,Z578⟩,(R Z1371 u123 123),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨(R Z791 u112 112),Z4039,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1484,Z2329,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3313 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1001,(R Z4142 u112 112),Z1001,Z1001⟩,Z1632,Z2568⟩,⟨⟨Z424,Z3910,Z424,Z424⟩,(R u120 Z1198 120),Z1892,Z2732⟩,⟨⟨(R Z628 u69 69),(R Z3984 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,Z2183,(R u120 Z2887 120)⟩,⟨⟨Z845,(R Z4057 u90 90),Z845,Z845⟩,Z1516,Z2382,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4165,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R Z2615 u179 179)⟩,⟨⟨Z496,Z3929,Z496,Z496⟩,(R u121 Z1258 121),(R u70 Z1946 70),Z2761⟩,⟨⟨(R u70 Z679 70),Z4002,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R (R Z2222 u105 105) u123 123),(R u120 Z2904 120)⟩,⟨⟨(R Z897 u90 90),Z4076,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1541,Z2420,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),Z1754,(R Z2644 u123 123)⟩,⟨⟨Z527,(R Z3948 u90 90),Z527,Z527⟩,(R Z1344 u155 155),(R u71 Z1994 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),(R Z4020 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R (R Z2274 u100 100) u112 112),(R u57 Z2923 57)⟩,⟨⟨Z935,Z4095,Z935,Z935⟩,Z1569,(R (R Z2458 u64 64) u176 176),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3262 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z4129,Z979,Z979⟩,Z1614,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R Z1824 u164 164),(R u120 Z2684 120)⟩,⟨⟨(R Z602 u5 5),Z3970,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u106 Z2154 106),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z806 1),Z4043,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2339,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4147,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2577⟩,⟨⟨(R u106 Z451 106),Z3914,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u120 Z1207 120),(R Z1902 u69 69),Z2739⟩,⟨⟨(R u6 Z647 6),Z3988,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R Z2193 u171 171),(R u120 Z2892 120)⟩,⟨⟨Z856,(R Z4062 u90 90),Z856,Z856⟩,(R Z1528 u90 90),Z2386,Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1069 6),(R Z1718 u42 42),(R Z2620 u179 179)⟩,⟨⟨Z506,Z3935,Z506,Z506⟩,Z1270,(R u70 Z1951 70),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z695 7),Z4006,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1422 u90 90),Z2230,(R u120 Z2909 120)⟩,⟨⟨Z905,Z4081,Z905,Z905⟩,Z1549,Z2425,Z3158⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3582,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1786,Z2649⟩,⟨⟨(R Z553 u140 140),Z3952,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1348 u155 155),(R u71 Z2002 71),Z2797⟩,⟨⟨Z735,Z4025,Z735,Z735⟩,Z1465,(R Z2300 u173 173),(R u57 Z2927 57)⟩,⟨⟨Z945,Z4100,Z945,Z945⟩,Z1573,Z2488,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3294,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,Z4133,Z986,Z986⟩,Z1620,Z2553⟩,⟨⟨(R u65 Z396 65),Z3902,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,Z1869,(R Z2697 u100 100)⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,Z1379,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2844⟩,⟨⟨(R u65 Z826 65),(R Z4048 u90 90),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,(R u106 Z2360 106),(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,(R Z1661 u161 161),Z2586⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R u57 Z1223 57),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z3992 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2201,(R u120 Z2896 120)⟩,⟨⟨Z868,Z4067,Z868,Z868⟩,(R Z1533 u90 90),Z2390,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R u106 Z1736 106),Z2626⟩,⟨⟨Z513,Z3940,Z513,Z513⟩,(R Z1292 u154 154),(R u7 Z1967 7),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u90 90),Z2240,(R u57 Z2915 57)⟩,⟨⟨Z919,Z4085,Z919,Z919⟩,Z1560,(R Z2431 u112 112),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R Z1796 u100 100),Z2656⟩,⟨⟨Z563,(R Z3956 u100 100),Z563,Z563⟩,Z1353,Z2011,Z2819⟩,⟨⟨Z755,Z4030,Z755,Z755⟩,(R Z1476 u125 125),Z2311,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z950,(R (R Z4105 u100 100) u112 112),Z950,Z950⟩,Z1579,(R u57 Z2499 57),(R (R Z3233 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z4111 u100 100),Z966,Z966⟩,Z1585,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3817,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),Z1803,Z2667⟩,⟨⟨Z575,(R Z3963 u112 112),Z575,Z575⟩,Z1362,(R u120 Z2040 120),(R Z2829 u56 56)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1481,(R Z2326 u125 125),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3303,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z4139,Z998,Z998⟩,Z1625,(R Z2565 u178 178)⟩,⟨⟨(R u65 Z411 65),(R Z3907 u90 90),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1193 120),Z1886,Z2710⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,Z1384,(R (R u106 Z2169 106) u122 122),Z2850⟩,⟨⟨(R u65 Z835 65),(R Z4054 u90 90),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,(R u106 Z2372 106),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4159,Z1045,Z1045⟩,(R u65 Z1682 65),(R Z2593 u122 122)⟩,⟨⟨Z490,Z3926,Z490,Z490⟩,(R u57 Z1232 57),(R u70 Z1940 70),Z2758⟩,⟨⟨(R u70 Z674 70),(R Z3999 u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R (R Z2219 u105 105) u123 123),(R u120 Z2901 120)⟩,⟨⟨(R Z892 u90 90),Z4072,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1538,Z2399,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3498,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),Z1749,Z2639⟩,⟨⟨Z524,Z3945,Z524,Z524⟩,Z1327,(R u71 Z1988 71),Z2788⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u157 157),(R u106 Z2253 106),(R u57 Z2920 57)⟩,⟨⟨Z929,Z4092,Z929,Z929⟩,Z1565,Z2444,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z976 u148 148),Z4125,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R Z1820 u164 164),(R u120 Z2678 120)⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,(R Z1372 u123 123),(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨Z792,(R Z4040 u112 112),Z792,Z792⟩,Z1485,Z2331,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,(R Z4144 u112 112),Z1002,Z1002⟩,Z1634,Z2570⟩,⟨⟨Z433,Z3911,Z433,Z433⟩,Z1200,Z1895,Z2733⟩,⟨⟨(R Z631 u69 69),Z3985,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,Z2188,(R u120 Z2889 120)⟩,⟨⟨Z847,(R Z4058 u90 90),Z847,Z847⟩,Z1517,Z2383,Z3095⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),Z4166,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,(R Z2616 u179 179)⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R u121 Z1260 121),(R u70 Z1947 70),Z2762⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,Z1419,Z2223,(R u120 Z2906 120)⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1543,Z2421,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),Z1763,(R Z2645 u123 123)⟩,⟨⟨(R Z550 u140 140),Z3949,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1345 u155 155),(R u71 Z1997 71),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,Z2276,(R u57 Z2924 57)⟩,⟨⟨Z937,Z4096,Z937,Z937⟩,Z1570,(R (R Z2459 u64 64) u176 176),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3263 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,Z4130,Z980,Z980⟩,Z1615,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z376 1),Z3898,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R Z1825 u164 164),(R u120 Z2686 120)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,Z1376,(R u106 Z2156 106),(R u120 Z2840 120)⟩,⟨⟨(R Z814 u145 145),Z4045,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,Z2343,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1028 u5 5),Z4148,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,Z2579⟩,⟨⟨(R u106 Z454 106),(R Z3916 u100 100),(R u106 Z454 106),(R u106 Z454 106)⟩,Z1210,Z1905,Z2742⟩,⟨⟨(R u6 Z648 6),Z3989,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,(R Z2194 u171 171),(R u120 Z2893 120)⟩,⟨⟨Z858,Z4063,Z858,Z858⟩,(R Z1529 u90 90),Z2387,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1073 6),(R u106 Z1724 106),Z2621⟩,⟨⟨Z507,Z3936,Z507,Z507⟩,Z1286,Z1952,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z697 7),Z4009,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u90 90),Z2231,(R u120 Z2910 120)⟩,⟨⟨Z907,(R Z4082 u112 112),Z907,Z907⟩,Z1550,Z2427,Z3175⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3610,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),Z1789,Z2650⟩,⟨⟨Z555,Z3953,Z555,Z555⟩,Z1349,(R u71 Z2003 71),Z2804⟩,⟨⟨Z739,Z4026,Z739,Z739⟩,Z1466,(R Z2302 u173 173),(R u57 Z2928 57)⟩,⟨⟨Z947,Z4101,Z947,Z947⟩,Z1575,(R u57 Z2490 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3295 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z987,Z4134,Z987,Z987⟩,Z1621,Z2554⟩,⟨⟨(R u65 Z399 65),Z3903,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u56 56),Z1880,Z2700⟩,⟨⟨Z613,Z3977,Z613,Z613⟩,Z1380,(R u106 (R Z2165 u105 105) 106),Z2845⟩,⟨⟨(R u65 Z828 65),(R Z4049 u90 90),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,(R u106 Z2361 106),Z3052⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z1037,Z4153,Z1037,Z1037⟩,(R u65 Z1670 65),(R Z2588 u122 122)⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3995,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1400,Z2203,(R u120 Z2897 120)⟩,⟨⟨Z872,Z4068,Z872,Z872⟩,Z1534,Z2392,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),(R Z1742 u100 100),Z2630⟩,⟨⟨Z516,Z3941,Z516,Z516⟩,(R Z1293 u154 154),(R u7 Z1968 7),Z2784⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2241,(R u57 Z2916 57)⟩,⟨⟨Z921,Z4087,Z921,Z921⟩,Z1561,(R Z2432 u112 112),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z315,Z3696,Z315,Z315⟩,(R u7 Z1129 7),(R Z1797 u100 100),Z2657⟩,⟨⟨Z565,Z3959,Z565,Z565⟩,Z1354,Z2016,Z2820⟩,⟨⟨Z758,Z4031,Z758,Z758⟩,(R Z1477 u125 125),Z2317,(R u57 Z2947 57)⟩,⟨⟨Z951,(R Z4106 u100 100),Z951,Z951⟩,Z1581,(R u57 Z2502 57),(R (R Z3234 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268670 ok2268670)
