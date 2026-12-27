import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 4765294659) (lf 1008928926708973774)) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 468418346611146760) (lf 8121032745)) (node (node (lf 120409073868947) (lf 119860189937736) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 14966972615) (lf 139104396091627)) (node (lf 1008894837821505688) (lf 68723570810909) (lf 123709622509769) (lf 679987))) (node (node (node (lf 13423149193) (lf 3195173) (lf 13423149193) (lf 13423149193)) (lf 10994736881380318609451) (lf 55531042021443) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 1245208) (lf 118208171548823) (lf 118208171548823)) (lf 11216124835161333678124) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 123709085573321) (lf 9298240007368016167084)) (node (lf 29139809902627) (lf 139101174472885) (lf 51683154083914) (lf 1024108))) (node (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 125908377215173) (lf 7181459491)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 5167996997) (lf 495455339819909162)) (node (node (lf 10805829787) (lf 128658162139236) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 5839151171) (lf 131957436268750)) (node (lf 99517413531813) (lf 11732417495893935505438) (lf 16980336797) (lf 141303956250817))) (node (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 113812943986883) (lf 127558718357668)) (node (node (lf 7969822190145161560200) (lf 125356808634426) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524872212) (lf 5436465227) (lf 68726792478821)) (node (lf 35736342732825) (lf 1548349) (lf 1761367) (lf 132507191877809)) (node (lf 385063) (lf 106115691389089) (lf 53332690034767) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3326229) (lf 1335443) (lf 1335443)) (lf 128105521160329) (lf 5570617411) (lf 1843297)) (node (node (lf 954848893111279762) (lf 98966247473176) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 981886983818403986) (lf 131954818023496) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543129) (lf 1712209) (lf 130307900350669)) (node (lf 1335331) (lf 95509714830349899516968988) (lf 123709622493385) (lf 2039929))) (node (node (node (lf 147339658756124) (lf 3195179) (lf 147339658756124) (lf 147339658756124)) (lf 129204227498147) (lf 55531042086981) (lf 15101206689)) (node (node (lf 117658348609682) (lf 109962437656616) (lf 117658348609682) (lf 117658348609682)) (lf 106114751783081) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 1548445) (lf 131955757547606) (lf 1548445) (lf 1548445)) (lf 106115288703129) (lf 132505178579145) (lf 9298240007367613317292)) (node (lf 29140078370853) (lf 139100905971869) (lf 14967070875) (lf 8389492796))) (node (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 1026937276696404162) (lf 59930162274341)) (node (node (lf 119307817394327) (lf 123157382692916) (lf 119307817394327) (lf 119307817394327)) (lf 417827) (lf 7315497029) (lf 130307900137643)) (node (node (lf 10671579287) (lf 1867876) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 102157552558725185994768402) (lf 1974385)) (node (lf 810742502202319010) (lf 105565935583390) (lf 16980385997) (lf 1157563659344281792))) (node (node (node (lf 46731190542357) (lf 3342675) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 113263121064130) (lf 60480119652390)) (node (node (lf 50031738724379) (lf 1523770) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 5302214727) (lf 68726792478765)) (node (lf 10625612834976808796184) (lf 68723839311931) (lf 51682885648406) (lf 141303419314385)) (node (lf 11678310562) (lf 106115557171377) (lf 52232909938767) (lf 3178765)))) (node (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 13624713411) (lf 53332622835744)) (node (node (lf 1677910035) (lf 116558433779736) (lf 1677910035) (lf 1677910035)) (lf 62125695688745) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 4093911069) (lf 117661971955796) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 53331750395977) (lf 139104396091621)) (node (lf 3422871587) (lf 139101174472891) (lf 136903762026649) (lf 16712016089))) (node (node (node (lf 13691617436) (lf 3211569) (lf 13691617436) (lf 13691617436)) (lf 129205167055019) (lf 112713432342723) (lf 827491)) (node (node (lf 18143619768329) (lf 123156577386536) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833321) (lf 120410416439491) (lf 1117020815994978472)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 1080978823360118984) (lf 62129856929839)) (node (lf 10773132750418941878306) (lf 1564735) (lf 15101288661) (lf 140754468831420))) (node (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (lf 12684992683) (lf 47833655337027) (lf 486445941139210276)) (node (node (lf 101715094446217) (lf 136351522422836) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 1917034) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 5704925204) (lf 508967238281003088)) (node (lf 1368103) (lf 1581121) (lf 1135030266031145164) (lf 3162371))) (node (node (node (lf 10182981046451145187346) (lf 3342687) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228243495) (lf 1646665) (lf 7584161893)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 7449862223) (lf 68727060930637)) (node (lf 123705863954589) (lf 68723570860077) (lf 14564384967) (lf 9445818464107210014928)) (node (lf 26940786663433) (lf 106115288670369) (lf 12913148743045081579550) (lf 3293453)))) (node (node (node (node (lf 145140367032329) (lf 3211553) (lf 145140367032329) (lf 145140367032329)) (lf 58827026554915) (lf 46734143692867) (lf 17248821471)) (node (node (lf 5838725143) (lf 128653061865496) (lf 5838725143) (lf 5838725143)) (lf 62126769446957) (lf 8560262142083443753096) (lf 136905372803301)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 12396644407632502292552) (lf 139104396091565)) (node (lf 11476983971) (lf 139100906021037) (lf 136903761928345) (lf 141303956054201))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 125907840311491) (lf 876643)) (node (node (lf 252215324504653832) (lf 136350717116456) (lf 252215324504653832) (lf 252215324504653832)) (lf 1080961229026328744) (lf 981897982156300482) (lf 59930565173323)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 6107603027) (lf 7449960495)) (node (lf 125905424130211) (lf 4362592303) (lf 14698586317) (lf 141304224686305))) (node (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 5302181955) (lf 130307497435301)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 1679557) (lf 62129722712165)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 104466222637210) (lf 14564368581) (lf 132507192107241)) (node (lf 3154452519) (lf 292768064666533920) (lf 1135026967093543068) (lf 3227907))) (node (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 44535120437257) (lf 8121098345)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 30789681332246) (lf 16040730831) (lf 110016382146554406048989228)) (node (lf 123705863938201) (lf 68723839311925) (lf 999917878962077846) (lf 9445818464106941382832)) (node (lf 3837174995301750325256) (lf 9445602264933595480224) (lf 123710025162959) (lf 3244303))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 5033730115) (lf 1008928926708973726)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 128106595147973) (lf 7047028777)) (node (node (lf 837756402579759250) (lf 123158724870216) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 16040714439) (lf 132507057873101)) (node (lf 1008911880453079196) (lf 95507501207548606221221916) (lf 136904298930391) (lf 6577340466))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 46734412161093) (lf 15101272273)) (node (node (lf 86871620378770) (lf 98967321215016) (lf 86871620378770) (lf 86871620378770)) (lf 97318524526761) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 1319069) (lf 123159664394326) (lf 1319069) (lf 1319069)) (lf 66524816023577) (lf 132505178595529) (lf 8855504637150434525356)) (node (lf 55528088969251) (lf 139101174472877) (lf 51683154083866) (lf 8389492796))) (node (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 125908377247941) (lf 1876069)) (node (node (lf 101715094462613) (lf 109963242962996) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 7315497035) (lf 486447590205374506)) (node (node (lf 10805829783) (lf 131956697071716) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 5839151123) (lf 131957436268718)) (node (lf 125905692598437) (lf 106115691405487) (lf 15101239501) (lf 141303956119745))) (node (node (node (lf 46731190509587) (lf 3244369) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 118210990497987) (lf 129757741613220)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 5436465223) (lf 59930565189709)) (node (lf 53328528777241) (lf 35738222026805) (lf 47834326425623) (lf 141303419347177)) (node (lf 96218610196643) (lf 141300197744825) (lf 53332690034719) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 6644359235) (lf 53332689952801)) (node (node (lf 954862087519248530) (lf 102264782405656) (lf 954862087519248530) (lf 954862087519248530)) (lf 8781505959783715651750) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (lf 8120705081) (lf 53331750412365) (lf 130307900350637)) (node (lf 2617548835) (lf 106115557187765) (lf 136904298930389) (lf 17249018089))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (lf 129205167038635) (lf 11953868503918762827842) (lf 123709622460577)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 132506252353741) (lf 1957999)) (node (lf 55528357437477) (lf 7084401006900703232156) (lf 14698504347) (lf 17249050861))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 1026937276964839618) (lf 486445941139456068)) (node (node (lf 101715094462601) (lf 125356405981236) (lf 101715094462601) (lf 101715094462601)) (lf 417811) (lf 14027432139) (lf 131407411765419)) (node (node (lf 12819095707) (lf 131957099724906) (lf 12819095707) (lf 12819095707)) (lf 279256166205636650) (lf 1744981) (lf 62129856946257)) (node (lf 1026915284316102818) (lf 864796144299262110) (lf 16980385949) (lf 1157563659344150720))) (node (node (node (lf 46732801155093) (lf 3162463) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 117661167575234) (lf 57181181886502)) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 6375989323) (lf 68727060930661)) (node (lf 10625756950164884652056) (lf 33539064504365) (lf 47834259308566) (lf 141303419314353)) (node (lf 1384489) (lf 106115557105825) (lf 52232909938719) (lf 3195149)))) (node (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 13624729795) (lf 53332622835744)) (node (node (lf 2080579607) (lf 117657945423896) (lf 2080579607) (lf 2080579607)) (lf 62126769446959) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 35737953542185) (lf 62127843418185) (lf 132507057823949)) (node (lf 3615787041520735256611) (lf 103916399665325) (lf 136904298930377) (lf 16712016057))) (node (node (node (lf 647199) (lf 3244337) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 117111478853827) (lf 7181475939)) (node (node (lf 18143619751945) (lf 125355600674856) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607917) (lf 129206509461699) (lf 1117024664621220008)) (node (node (lf 2080595991) (lf 131956025983066) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 1080987069898670284) (lf 7584211023)) (node (lf 10773348923201055662114) (lf 4362592315) (lf 15101288653) (lf 141304224751857))) (node (node (node (lf 3025491222364862709779) (lf 3227975) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218155) (lf 4899528771) (lf 130307766132933)) (node (node (lf 119309428007061) (lf 138550545711156) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 14027432133) (lf 129758144315562)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 46734747664404) (lf 508967238281003056)) (node (lf 25841275035683) (lf 35738356260913) (lf 1008926177527169180) (lf 3187075))) (node (node (node (lf 10182981059645553156114) (lf 3178861) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449468967) (lf 44535120453701) (lf 8121032805)) (node (node (lf 102815008792731) (lf 128655746220096) (lf 102815008792731) (lf 102815008792731)) (lf 279253966578302998) (lf 14027448523) (lf 68727060930605)) (node (lf 106113677910169) (lf 68723570860061) (lf 14564384919) (lf 9445818464107210014896)) (node (lf 26940786647049) (lf 7121298999747529801888) (lf 123710025195735) (lf 3326221)))) (node (node (node (node (lf 110512261243017) (lf 3244321) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 55530236715075) (lf 123710025179345)) (node (node (lf 10256777031044749778962) (lf 131951596797976) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62126769446953) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 12396716465226540220488) (lf 139104127590605)) (node (lf 93469629776035) (lf 139100906021021) (lf 8265118743802991411352) (lf 136904835801273))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 125908377182403) (lf 811075)) (node (node (lf 252219172996694024) (lf 138549740404776) (lf 252219172996694024) (lf 252219172996694024)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 495455339820105802)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 5704933443) (lf 13503521126143666798638)) (node (lf 99517413499043) (lf 4362592287) (lf 16980336853) (lf 141304224686273))) (node (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (lf 12684992677) (lf 5839052867) (lf 129757943210180)) (node (node (lf 7969822190145161576596) (lf 116560715481146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986916) (lf 15906480325) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 2031736) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 14564368533) (lf 141303419363561)) (node (lf 335911) (lf 292768064398032928) (lf 1135030265628426396) (lf 3260675))) (node (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 468418346611163204) (lf 7584161865)) (node (node (lf 102815008776339) (lf 1572928) (lf 102815008776339) (lf 102815008776339)) (lf 34088618868758) (lf 13893198023) (lf 110016824881924623630434348)) (node (lf 123708011454621) (lf 68723839311917) (lf 123709622509781) (lf 9445818463007429755056)) (node (lf 3837174995301750308872) (lf 9445602264933327044768) (lf 123710025162911) (lf 3260687))))) (node (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (lf 101716705222793) (lf 5570601027) (lf 1008928926708908190)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 981871590655615122) (lf 125357748158536) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 16040845519) (lf 132507057873069)) (node (lf 1008911880453079192) (lf 95509714830349899919622172) (lf 123709622509721) (lf 2040023))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (lf 129204361732267) (lf 55530505183301) (lf 17248821465)) (node (node (lf 117657945956498) (lf 102265856147496) (lf 117657945956498) (lf 117657945956498)) (lf 106114751783085) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 12684861589) (lf 125358687682646) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 132506252353743) (lf 9298240007368015970476)) (node (lf 29140078338083) (lf 139101174472861) (lf 50033282596890) (lf 1024060))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 954875284611965122) (lf 59930162520133)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 5436448837) (lf 495454789460115498)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 6107586627) (lf 131957436039342)) (node (lf 125906229469349) (lf 106115691405471) (lf 16980386005) (lf 141303419248833))) (node (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 118211393167559) (lf 7449894983)) (node (node (lf 17044376608787) (lf 136351925076026) (lf 17044376608787) (lf 17044376608787)) (lf 103366442524836) (lf 6376005711) (lf 59930565189677)) (node (lf 53330676293661) (lf 35738222026797) (lf 52232641372183) (lf 132507057856689)) (node (lf 11275657378) (lf 141300197744817) (lf 53332690001999) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3227927) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 3615931174303144902723) (lf 6510329936)) (node (node (lf 954862087519273109) (lf 105563317338136) (lf 954862087519273109) (lf 954862087519273109)) (lf 1450033) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 1946378261) (lf 138551887888456) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 53331750412361) (lf 139104127639757)) (node (lf 2885984291) (lf 106115557187757) (lf 136903762026697) (lf 17249018073))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 11953940561512800755778) (lf 141302345375905)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 129206375243971) (lf 1117024664621449416)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 132506252353737) (lf 7584211051)) (node (lf 55528894308389) (lf 9298023808194401632412) (lf 122610245001371) (lf 17249050813))) (node (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 1026937276964864197) (lf 486445941139456036)) (node (node (lf 88520954912905) (lf 128654940913716) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 13758980293) (lf 130857723322570)) (node (node (lf 14966579355) (lf 136355146301546) (lf 14966579355) (lf 14966579355)) (lf 279256166205636634) (lf 46734814781461) (lf 62129856946225)) (node (lf 1026919682362613922) (lf 105565935485086) (lf 16980287693) (lf 1157563658807279808))) (node (node (node (lf 46732801187861) (lf 3277151) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 117661570236615) (lf 60480119423014)) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 6375989319) (lf 62129722662989)) (node (lf 10625756967207516225564) (lf 33539064504349) (lf 51682885550102) (lf 132506789224625)) (node (lf 26940786663461) (lf 141300197728433) (lf 12913153249393756454942) (lf 3244301)))) (node (node (node (node (lf 145138219417609) (lf 3277083) (lf 145138219417609) (lf 145138219417609)) (lf 8560118009301034107016) (lf 111063963566275) (lf 6510215200)) (node (node (lf 5838675991) (lf 123155503644696) (lf 5838675991) (lf 5838675991)) (lf 35737416605737) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 270233571774644244) (lf 125358553464916) (lf 270233571774644244) (lf 270233571774644244)) (lf 35737953542169) (lf 62128917192781) (lf 132507057823917)) (node (lf 11208532131) (lf 103916399665309) (lf 123709622395033) (lf 16711884985))) (node (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 125907571876035) (lf 6778806339)) (node (node (lf 31338296188949) (lf 128654135607336) (lf 31338296188949) (lf 31338296188949)) (lf 132504104607913) (lf 129207314800843) (lf 1925227)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 136902151184553) (lf 1080987069898653896) (lf 7584210991)) (node (lf 95119098552483) (lf 35738356244527) (lf 16980386011) (lf 141304224751841))) (node (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 5302198343) (lf 130307766132901)) (node (node (lf 101715631349897) (lf 1474612) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834773) (lf 1712333) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 138554572243056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 46734747664404) (lf 508967238012370992)) (node (lf 2751782947) (lf 35738221944865) (lf 1135030266031145116) (lf 3195139))) (node (node (node (lf 86321931657363) (lf 3195245) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 40136939708425) (lf 7047258185)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 34088618967078) (lf 14027448519) (lf 68726792429645)) (node (lf 123708011454623) (lf 35738221977645) (lf 14967038151) (lf 8892402629997261095088)) (node (lf 3837174995301750325284) (lf 9445602264933595545776) (lf 123710025195727) (lf 3162383)))) (node (node (node (node (lf 11275534473) (lf 3277089) (lf 11275534473) (lf 11275534473)) (lf 10994520702001000833058) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681343016) (lf 50033081278531) (lf 132506789388457)) (node (node (lf 1286299) (lf 138552693194836) (lf 1286299) (lf 1286299)) (lf 66524279119897) (lf 12396716473473078771788) (lf 139104127590573)) (node (lf 1351717) (lf 106115557138605) (lf 9150593986187708924056) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 3162431) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 117111747322053) (lf 811043)) (node (node (lf 252219172996677640) (lf 1376296) (lf 252219172996677640) (lf 252219172996677640)) (lf 1080969475564880040) (lf 1053962173398221003) (lf 495455339820105770)) (node (node (lf 6375858207) (lf 138553498501216) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 5704933395) (lf 132507192090831)) (node (lf 125905692565667) (lf 4228341807) (lf 14698586269) (lf 141304224555201))) (node (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 5839118407) (lf 129757943210148)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986900) (lf 1941709) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 2064508) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 14295802005) (lf 132507192074449)) (node (lf 3154436131) (lf 292766964886405152) (lf 1826911) (lf 3293443))) (node (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 468414498119122952) (lf 7584161833)) (node (node (lf 120407194820755) (lf 116561655005256) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 14966972619) (lf 110016824868412175078228012)) (node (lf 123708011454617) (lf 68723839311901) (lf 119311441764553) (lf 811091)) (node (lf 97318121824421) (lf 9445602263833815416992) (lf 122610245099727) (lf 3293455))))) (node (node (node (node (node (lf 141841429446674) (lf 3277077) (lf 141841429446674) (lf 141841429446674)) (lf 128105521225897) (lf 6644342851) (lf 1008928926440472734)) (node (node (lf 810733705035423890) (lf 92369177608216) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 119311039013061) (lf 62129454227529)) (node (node (lf 981886983952629915) (lf 128656283091016) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543145) (lf 8781650092566125297862) (lf 139104127639781)) (node (lf 1008911880453062808) (lf 95509714816837451367415836) (lf 119311441666201) (lf 2031830))) (node (node (node (lf 630829) (lf 3162411) (lf 630829) (lf 630829)) (lf 102815948431523) (lf 55531042054213) (lf 17248821457)) (node (node (lf 117658348617879) (lf 105564391079976) (lf 117658348617879) (lf 117658348617879)) (lf 132503030849709) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 1286293) (lf 128657222615126) (lf 1286293) (lf 1286293)) (lf 106115288703145) (lf 123709085556937) (lf 9298226494919463764140)) (node (lf 55528894275619) (lf 139100905971885) (lf 14967070923) (lf 8389492796))) (node (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 1026932878649893058) (lf 55531981545509)) (node (node (lf 101715631349911) (lf 117659824472116) (lf 101715631349911) (lf 101715631349911)) (lf 483379) (lf 7315529805) (lf 131407546245323)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 6107586579) (lf 131407344681134)) (node (lf 125906229502117) (lf 105565935583406) (lf 15101239453) (lf 1157563659344281824))) (node (node (node (lf 29139004497941) (lf 3227987) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 118211393151171) (lf 60480119652422)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 103366442524820) (lf 7449747535) (lf 68726792478797)) (node (lf 53330676293657) (lf 35738222026781) (lf 51682885648454) (lf 141303419347153)) (node (lf 11678318759) (lf 141300197744801) (lf 53332690001951) (lf 3227913)))) (node (node (node (node (lf 13020446866) (lf 3277079) (lf 13020446866) (lf 13020446866)) (lf 8560081976655523119240) (lf 13356277955) (lf 6510329888)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 2214830101) (lf 1638472) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 62128917192783) (lf 139104127639725)) (node (lf 2886000675) (lf 106115557187741) (lf 119311307448473) (lf 17249018041))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 129204361715875) (lf 11953940565911115702338) (lf 9445746397715736690848)) (node (node (lf 13745439023113) (lf 119858042454056) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 129207314784459) (lf 1117024664621449384)) (node (node (lf 4228128799) (lf 1753174) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 1008921229322191048) (lf 62129856929871)) (node (lf 55528894341157) (lf 9298023808193998979228) (lf 122060489179290) (lf 16980484285))) (node (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (lf 11611234469) (lf 1630279) (lf 468429893160960036)) (node (node (lf 101715631349909) (lf 131953475846196) (lf 101715631349909) (lf 101715631349909)) (lf 3959840787) (lf 1679563) (lf 130857723322538)) (node (node (lf 12819095703) (lf 138554169589866) (lf 12819095703) (lf 12819095703)) (lf 270248416591036442) (lf 5704925252) (lf 62129722695761)) (node (lf 1026919682631049378) (lf 105015844126878) (lf 16980287645) (lf 1157561459784024256))) (node (node (node (lf 10182836931263069331474) (lf 3318163) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228243499) (lf 117661570228418) (lf 1908841)) (node (node (lf 10404224882845128286226) (lf 117660629778496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 7449731143) (lf 62129722662957)) (node (lf 106113677910173) (lf 68723570860085) (lf 423386199232135190) (lf 141303419117745)) (node (lf 22542605918217) (lf 141300197728417) (lf 12913153249393488019486) (lf 3260685)))) (node (node (node (node (lf 145140366901257) (lf 3178785) (lf 145140366901257) (lf 145140366901257)) (lf 1400875) (lf 1613893) (lf 15101321425)) (node (node (lf 5838659603) (lf 125354526933016) (lf 5838659603) (lf 5838659603)) (lf 62125695672361) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 62128917192777) (lf 139104396091597)) (node (lf 11476967587) (lf 139100906021045) (lf 136904298930329) (lf 141303956185273))) (node (node (node (lf 148439304618014) (lf 3244349) (lf 148439304618014) (lf 148439304618014)) (lf 1053937981860438178) (lf 117111747289283) (lf 6778806307)) (node (node (lf 252219172996694036) (lf 131952670539816) (lf 252219172996694036) (lf 252219172996694036)) (lf 864788446912544936) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 6375596059) (lf 1785946) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 5839167571) (lf 7449960527)) (node (lf 99517145063587) (lf 35738356244511) (lf 15101288605) (lf 141304224751809))) (node (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 5839069255) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 15906513101) (lf 1941613)) (node (node (lf 1318945) (lf 1966192) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 5704810516) (lf 508966138500743216)) (node (lf 2751782947) (lf 292768064666533936) (lf 1135030266031079580) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 44535120453641) (lf 7047258153)) (node (node (lf 120407060603027) (lf 136352327729216) (lf 120407060603027) (lf 120407060603027)) (lf 34088618967062) (lf 14966989007) (lf 68726792429613)) (node (lf 106113677893785) (lf 35738221977629) (lf 14430036119) (lf 9445818464107209818288)) (node (lf 3837174991453258285064) (lf 9445602264933595545760) (lf 123710025195679) (lf 3211535)))) (node (node (node (node (lf 13423018121) (lf 3178789) (lf 13423018121) (lf 13423018121)) (lf 10994736874783114616866) (lf 55530505150531) (lf 123710025113761)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 11216124826914795126824) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 10805813397) (lf 1736788) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 114912858317001) (lf 9298240007368016167116)) (node (lf 24741763391523) (lf 106115557138589) (lf 1794139) (lf 2072701))) (node (node (node (lf 13825851550) (lf 3211583) (lf 13825851550) (lf 13825851550)) (lf 3020251173) (lf 125907840344261) (lf 7181459523)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 434227) (lf 1679437) (lf 4058770143806306730026)) (node (node (lf 3468267126628559306774) (lf 1835104) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1116994424494424216) (lf 6107619411) (lf 132507192090799)) (node (lf 125906229436579) (lf 4228341791) (lf 16980336845) (lf 141303956250849))) (node (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 12027664488512367419458) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 123157785346106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252230719546621972) (lf 1695823) (lf 62129722712109)) (node (lf 53330676293663) (lf 104466155389082) (lf 118761551593620) (lf 132507192074417)) (node (lf 319523) (lf 106115691421881) (lf 53332690034775) (lf 3326211))) (node (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 468418346611163144) (lf 8121032777)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (lf 4362543157) (lf 16040714443) (lf 132507057873125)) (node (lf 864779649745649816) (lf 68723570810925) (lf 119311441764505) (lf 811059)) (node (lf 128104447402149) (lf 1597507) (lf 122610245099679) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25418182f896cf10243334b6582f60fe209fc13f000d2d8e14e87d780521f5c4184b61805210ac3f6884b9102212a5afc26904ce0bd2424c861110a21225aec3910f612d6e35585990f392d6602b811901152d5e0cb81ce96ab006c06b4b5383320d5a5a8c01b0b32037a5a7c09511212d3612783569697077c31e866890831ccc39a803710820f025a4c23306ad2d1e0ce82da968b10d432d4b438f0a244208bc141022e06025a0c17501fe055259fc457166b2cd43334b3d882e2cee2848490967312cc20a4b378a7e244a59ac77d0ad52cce3e2852d0ef12cc60e287fe965f10fc32d498986be0d5c08d898893e700dc3fa87e28e431c544f9471f8e3e00bc3904b2d905e213e441884e879300b40158722878f0f2401c83c68adb115c2b64b2b812a15b2594c7a5164f04443074b258b9e17340184b238b92172c0184b2189c6159a58fc02d005e0eaa58ec5170e5a19ec36d8750963719cc3354b1985d20b940928088962f18e43c14b1589ae14ba589c63114812c4616383b305e92c3e0dc865c961b14e44c947f591061fd2585c41109752c2639589a6960f0b0416d4b058ce2192a581c1db0cd926e60d689b8960318c433b8ab095ff01ac2ab4afd8c621bac5204afb86660fca57cc1670c292bde15f8af58a7e2bce318878295e3004c0fb4aef8a7e291a576c53f0bbe159a575c67b13fd2ba633d8ae788ae2b9628b847a95c71e2c3d84ae18bbe2aa256fc69b13dd2b7634d877a95b70d843d84ad98c661932178c2f10cd92b5e17b89a305e91fe63fc803695ab0254569c4570ad52b4629f85df148d2b3e29f85df152d2b360478568959714fc2ef8568950b002c0808a8495930dbc3d24ac783b60be2562c6eb0f4129be3188a6e95871d143664ac18106038255fc6d70f412af639686390ccd2aee15f82da9523113c5484ab580ba2ad255cc07d05d52ade19e808306812ad620b855e956706b44d94ab1835a193a557c6d70c952ab603582de955718c44d34aa98a2e1832553c1ad05b52a961b1834c9547113c2b34aa18a6e291a54fc537152d2a7602e8a829537059c3074a998a6e15a254bc0950ad12a5614d8752952714dc2a74a918e56199a547c6330db21932546c4270aa52a2e34589b495130b1c543c5370f052a1625d85ae950714dc2a84a81858e0bda53fc5170ead29f622b866a94f70ecc17a81ed07ad29e604182ea94ef10943254a758a821f4a539c3b305ed29c6167878294df076c3354a6d80ba155a535c53b0a7a25ea534c6330dc610a43254a678dc21e8a532c2c70f051f5631986d90d0a192a09fc8850fa903960b2809701ca179c1dd813e94c705943fbc7f7006d298604a856a94bf091c12083dc94bb025417c4a5b8a2e1d4252cc2bf05ed295e36286bd0986128a52ac6e10f41294e03382dc93b301ac4ec4a51862e0b041b182da8fd31fa40144a4f8db61e82526c537149701ac2a84a498d1629024c1c2c50fa71f4c4c14a4788ae159a522c3790f49290e03582dc9483109c32548579106215a51fc411099a112a51ec7bb147617344e54a3b8f6228e62e789e293d714ac4f549cb874a272a51bc4d709a6196a51ac5c913a61ec42e589ca9467133c25c4a3189ba00c42e58726945f13642224a2d89b2112a515ca2514531c744c54a27944a1c644c54a258f620e8c4c54a238632004c05e4a218cea19dc4544a1f8286053c1fc498b8b82262a50ec33302fa037a2cac5950c5d286e1d082e69433048c4f14a178ef6285613e8770942709740184a1183c60842507c6d70cb528362ef860e9417096c0184a0984b60ba2420c7fb10f62102503c1c50d3a1972502c71914070e9c3d84a018c7219e44ffc4570ccd27f60e2869d0dfe19724fdc55d05d527e61b087a4939f0c9c4e7486b910621aa3ffc38b05c91f8601b87e10ffd27de08085ae93eb103c23449f38e2600c24f8c3a105c927be220865a93db1c5c3bd49eb8e261dea4f1c71713c527a6318866693cf18c433549e5850a00fa4f1c71900612046441881093c3054c1e649df872e0d624eec6390cd1276e221803093b314dc2a949d786d21e924eac5fd096a16ba4e9c71d0061274615f82de939f0ad41fe49cd864e0b924e5c3a30061272619381c50419271e22a8666938b18c432749c38e0e1ec24e0c45d0ace26fe278866690a7220442949bd8a7e17a422e856693770b041b782da93730afc18082de936f136401849b5884e193a4d9c6310c9926c61ce803084cb099410e49af8cc2197426d8715006126b631986d90d7926ae0ce82ea935318cc36244d189a2094c01849a783b619a24d2c22306b5268e04c80971343077c0f0896b92d6001a4cfc3550b5d267602e855093370674331499980ba0b7a4cbc12906b1265604a82f69327109c2a7499183b60bd24c7c4dd0d992636331865b0d4207224bcc007035e25e24c5c5bf0061262636786d504be13440184987850a066a3fbc7f70fd700a43ebc7d70fd52616396866893071f440034981896e1b4a4bfc06512fb01b44bdc00712f300a43e888830fd125de342864c92eb094c1ab470d8e1e1c34018497387160d624b8c6eb12df0de43d1496d88c212c420a496b806e1f5444287f692d31fdc01b496788221b324b2c1b705d1258e041855e92c30c1418588c092bf257c4a2867112a5257e33986791285) (q (ReplayFast.packedGroup 6 0x17045fc41d391aa24fc16081d317ce22f44ae891f126e14e43c2895b06361e0c52585510a9e311c0368065080e31242f085e3189625246268a51160e0d844e189510c821f6c3e9881d0fd205a42628614989b105c0ce81a10cc2198c3e987d90cde1b5c38387110fd21fe44a88957098a1cc43a84c4b835a2faa624c4070b42183426084e10fd2215c3e986410949311e18d8c2585823092622c2df18871df42a6864e988306840d48a6a987f14e45254c3d8a7614f43e941d383a624fa61dc5470fb1300e55a877d0b452ffe37d802910f12fc60d68ab494271a5c48241d394262f9c4a488bd12ba24dc46a81d30bc2178c6018bf1129218cc16088bd035a2f4418d8ab50c9a0b6c2bf857d0dc61b941b688a1121e1fa40098bd30fea099c0fb41d391aa25740e98bf18f0a256a55ac64f156a0b7a0e9c2c1129222f40d6854b17a20c6c44182df05b62ffc1b6836b0c6630e432687830c9e1b8c2a387ed0fd21f64402884b0436183430780710856064c286815d03a61fd2509c93f14262fc44ad88bd12ba24dc46a8a330bc2178c4a88681186930e631f85450f0530de0b48614986b0b0431c87830a8e151461986690e721fe43ec821b0342064a619c1d903ae25aa509cbf117ce256c49f895d126e235451982c112a218e43c185470a8a30cc61a8a13121d30d646a8aa912ae1c4432e819d14a223ec592860d056614243bd4c3392b622f418d82c1186611042be855f00ba2c9416e871d15b530ce4ad88bd0d6630cc51e88fa98670b0418d854b06c6294454d82dd03421f4c4008071186305943074c2f82ba30b63fa8846942711042be8a12985714443064c298cc2196c12e81c8984f0a6c1eb4c2586d6303e0d482da97e31e145f34a33964a1c743d8825b04a2198c36786d3087613fc5194be797ce303c3218be1127e24bc48f893717e22352611c537162d307638387b10cb6136409485d2981f2f9c607895d17c224bc49b88d5058214fc60e8c1f983e308658b8950983f1c1c32e87b104b62c9260ec69f148e243a60dc2c7162d284e330865b17721c6c5094c19866e1e7260bc3011321305634c865c981f2f9c4ae88d517c20b044ad892f126e14fc3c18567181e29440ce863912a21c1c22b86630882243a609c69318230a6c53f4c0f8a7e0b043c1863917fd2f9e5f38948981b0a443aa4c0b8a7e1e0a604c36105b52f9e4978be7126d301e0388c058fb6201a5f3cbe711a9300e4418bfe980320143f64bff92a22fec47d4bfd8c661e0a5fdc5cf0b9a2fe638689cb0f612fc61608bf097e710b4003884c8817102c2a8854f00ca11cc2628bf297ef0b043c14bf58fb2204a5f8c53f0f06153c54185a1080e01942608bf117e710b4423863d0fa52fc62b384730c192fbe0b48bed8fbe20725f5c2c10f060b7c58386350c6e01b4032836b0fa61fa45f4c4290a9d2aae3468aaa97cf14fc1608af297cb14dc5794be3861e0c14451488386c6220a5f0c93f125e177c49b4bdf858e0bd25eec2250da1140627b8501092d2f6e119898897b3145428787f697af02141cf82e697ab0c44187888697a70c9400981fa97a3252434688bc979f051c0c04bcd96fe1b3227ec03d09fa1b5443a8234979705440534bc997862f1e4a886e112912f164a889570e5a1aea5e1c95112922eee319864a92972eec4a586e1128529be4a48a6f11792f0628287450c0700e430346018c0600ec3004bbf8eb61d8c36641d583aa0be25dec3070612221a5ddc6db0dd625025dcc1270abd2e962dc8ba4976f0ae412c8bb5849a1b3a51ac00914692ece56487a10dd6232a5d8c63103b6158e3c1866b0ac60be25d7c6cd10ea1ca2437c19710dd2eb60d689ba974b169c2de8875006128d603e888585d20b9c12d81ca91070b041898aa691030ecc18383d690f712dc20a48758d9a094c36a486f849e0722434c2c707660c1c4c84867835626ca42dc7bd1469211613b8ba4805321140144007908a001a404c845101100de43780368fbb21bc3ee47ef90f61fba3efc87b0fbd1f6e43d87da907b21ec42d47f391021fca3ecc8810fb1208e4408822901b22044064805910220123f3c8810fcd20a64428874904f22144144821910a2082401c88510051ff6441883c8ff7220c413454990d215223f9c8670a9100de3fe80368fdf1fec01b40298fe600a23f6c7ed00511f7e3f78028800f1f7c00347dd8fba001a3edc7db000d1f663ec8006975713740184b138cea2c4a57ec67b15f9289e3dd8a26963718c458d4a018e5a28025adc33916b52d4619c8b50956719dc5594b57849e2d5a5d4c7b716b92e9e19587fe96630c9c5984265847a0992585c4cd16151f4600381b30fa2220c40f4ba5849a0aea5d1c1290bb600bc1d74ba18036037a5cfc4b50da52e7628f849097371c043d84b99896a1b325cbc17707f92e563b984f90ef52e4e18189949723006c0704b8f838608525c6c1c300612e2e0e1865c9713088c1454b878e121b34266865a970b04741ac4b83829a0d625c0c53f1221286650c87b096ff1c0c382803096fb1c343d84b7b84560d5a5bcc7a512391fd63fa803696ef094c11b4b7589b2198a217c47f090210042174b7384ea09cc17a438180ce0e0416e47f1805221bc3f84b718db61e8a5b7c62b0ef5135e3b984d70ef12db61c087a496d7105c23d4b69857e) (ReplayFast.packedGroup 6 0xbdc13882f888a31504228856a99c3157c09489da99bf1a8c00d849499bb25444c2c6391309336e29c8b1699b306b416f4c4385be310c5794cd785660fe266ac5390b45334e1598776847f063411f821e99a30c545214ccf8906103c2234ccd8c821f62665c5cb1995274e36c87508e371c6c4e949418c722502665cb7d07462c8a664c7e3002d331e0fd81f704ce0a82625c4290dda312a662c6d90c95330e211854e996f0d8c6134cad80d6154a651c6670efa159a643cc4d18fb31943f48c6f8de21e82632c3730f4931865948c2b0fd131361b88c478de61e8a620c417152530960fc81f704820a8218fc31f02ce0f6a0e9c1d311a9220631e81d70cd107be20884cd088d074e56481d312ba22040f74beb88ae11ea440c8bd0f6e23ec1b187b312ae0a6c44088bc876b059c03841ef917a256c18d81ef123e0ed45f5894890d718340988614876b25744ad81ef123e074c1da85dd10d61eec38888fb14a206746328711033a1eb43dd88fb06c6247c1608539126e262c331865d0ed61a6c1308a2f042e10441a780e30b5d26665ba8c2490d725740f783b5127e22f44ad891f1946311c16081d30f9e0f443d588bd12ae1a4c18d8c4d0d6a26644358b1693330c6c16f89990aa2155c2648c40989b190c45e8951189a21ac3c1854f080e105c331886f0d9e1cac61b87ed0fe2212c43b842d0dfa296a61bc51509921d42435c06b0efa14dc29c853b186e21ac28b851518f921ae30a813102d2205c43585f1137f13b44df4c378342310461e8515102e30da626c2df0aae06746314c378c2a04c40b44c358c821e0a4ccc2df0aae15443be8c4109822f12285c72d0ea10ed649f88bd12b6247c0e989990f761c4447d860f0c1a057c160831b06c60b740328ca3188e29440d08c6f033a319452881a106c6328c623831b058214e46208c870a160d341da8c68984b198c32e875b0d362c1e4b3844494f714e42a74999927e22f44ad891f1332328c623831b05821f3c4ab83d117da183c30685150fbe20740b4812f05ed294e31f87d89333328c18d82c100d632f416f836311f61eec4ab8cad149507be45e895b0636257416081d303de1eec47d836314f62942407c451197507be0f7895b117a0c6c1608990868b157c02e827593360b7a0f7c95b117a0c6c4ab869303a61f3c4ae893f05820d1409e8999160e0b6c16e8949033a309420b8441121e145c240847b14a607cc0f784ed0eaa09d43f7880f05f21594021809a984b1eac3314a53882e110465b890e9333256c0e987cf12ae0d1409e88bd188e0f444ae893f06da26642dd89370bc20ef45ec8c369333256c45e831b12ae1a4c49f82c1133225240d685bb17c224dc2f08a53121e145c5e98c5105221094612896894a715f43188ab4933324fc4ad88bd0636255c34982c10b762f8449b85e114a625443838b251332243c28b8c51082e1acc32d4999888215f4629855f033a2662529c8bd0d2630d21a2c8bd063624fc1608345160e0b744a4805d1552243c2208a531142163c2af4a53988e1a4c18d8a530c1e18340ae80b317b2300e138826903f1206e2a2863b0f050d1645e831b0d26311c1e8895d127e0b041b6834518c22284554890f0b1e300c4a484410b7624dc2d185470a8a157c02e82df03420ef41df87d910363132601c1ad0b76300c49b4cc1877e25a2630c36d117a0c6c3498c47127e183c554860d02ba243c5ec827504e209a463081f50dae06740d689490882198a65fc65d0cc61a7c2224cbd8632290a65dc5410acd32e629b8566984b0c645298c24996f145c6284cb58dfe196a659c663196321bc3694caf80da2a0a656cc410a2a18325f6c60f0c1a04b40b4851517d9144e28986dd0ea103a607485a2989b2f646264cab82d21fbc40e40878232015c0434ca98c7a1e0a653c1a105bd3296383866294a70b041b68a52986f1fd461b4ca38636316261bc817186d074e0e988d499431bdc4334c9f83b62f7a64ec4cb0a5d326e1b4816707b13266220855e992f1294014885c992b04cc02580f0992704f42f28968992318c433b864e980330040384c8f8086150c2b44c8d903a05a2645c4410cbd32260d0897a984b30943f541d39592074a643c2c118b20b7403280f0990b13bc2b341d383a62352641c0690179320651487b098ff1fd44b48c490aa2153c21484210fd2018c09f41d3927e074c4ae4c739496312629d853d027d10763fa87f90fb210743f441d3989231cc0e94c7d80da01943f487ed0fa61f9c0eb801703ed31d64e187070d3e197412d898a98e722f4639895b058231d463dc86911f531d63c28c7518f314dc4974c778f0a24ba63aca2b0b8228944a4870d17fa2542639c2c10b3e0c6c5f58c59184a252451588fb06c6294416e81a100ca31bc6398c5d01e20d32639c31b17d625245158c71876623ea637c813102a1f6420e87de98db109c347854f0efa26d2635c26b04e607d2634c7f50ff21fa420e8c670fb12fae16081ad0d1a31145f54c678a7a01942a8441d8a7610742a74c658a9e318e20b866298c31d4c3a8829117b1317e11486ce98bb0d8c62dc15f07b13166160836d18af01b416e4c55802607e2261c6bd09861b12629c70b0cc531460098480989f1bb428a8750989b05a43084b07835a2c1a625c1ad0ca131260e9895d17f316ec48f4be78b7e))) (q (q (ReplayFast.packedGroup 6 0x283e20b8a0e9bff139427887509bfb09141eb4dfb82020d726fcc80500dd37de430851a994f0b0c6534df5882e196a6f9c0e101be01540544df1941e1e826f7c325002602e26f6c49719fa12626f5c46f08261b326f4c70908721b3428184149bcf0ad43b94de5872e0d5a6f1c6d90d7537860938a2f1bbf002c0444ddd84661b4a4c3c2e905ca04944c34ddb85ca37661c983950061375e17482e50cba198409284db130f097c01846c78d8e09744c389889bab08c41ab82890d9d374e1ac835f025209440184dd1865e0cc400e4dcf89ba04a40184c3b8a8a30ea6e6c2cd0f05372e2e58b2313c637261cc87b094ef1bd453b416f8f8237241fb816f006137263e082b307e9371e615860d0c1e143408887f69b8b1eec15a877a9b8735ec16487d89b8300a443c86f8907b129441e88149b7f0afc5794dbd857e0bfc17a4dbb891628ba6dcc2990fed32ee2008cba9b6f0afc5f24c7380d6059c6c980bd18e61f9400c4db5825204741ad4db38b1e03626d8c4cd097136be12b82ba9b5b08e41304dab8dd626ca6d4c1270ba615742ad84909b4f093c11a4da5824606026d1c11d020936861828aba99cb13946724d9f824e367617382eb065e072a6cdc12705cd25e6214842112f130ce3188d971b2a31ac6194d998ad613b42b44d959366219c6ca4c33986625a40fa82450fd531ae0ec8c6b0cd1332e3de8cca9b2f06ac6cac1a312f5364e0d382c305bd364604a80b68d1f01ac3474d8b8d4e1e726bcc01318a235e423e468f8d1e362a6c2c0131b09363e1be87a49b1b0fdc1f9876b0f8d362e0d68cd90efe26d26c4c41b0c6a193a6c3c7d3002a3616229847c9b0714dc2b54d818a0a1b326bec2c50f0509c61388d7c9aff06440c582da9afb099c1eb4d7b859614f43c14d7989c614726bbc61509ca146a6bac39705d535ce210854e9ae30a6c6b7c5170ea935b60ab860e981f0dd46074d6b84820f5a6b4c02306ee0f7469a829e9acf0afc5634d6586ee05941ec4d638afe157a6b0c2890799357e15f82ff132135761dc81e105e9356e15f82ff0776026417b4c898352322262bc37718ad10760ef841c9ab3050c0544d5782ce0bfc03580b696d3076c5b44d558f821a943ce49b980d626e26a9c7bb0f61354637a87a09a9f01140774d4d86fe311a6a5c38510731f7c41c43df85d20f7c1754d498806128a6a3c0990ad1351616382f887071f7c41c838299d701ac6754d4387160d5a62ec3b718b9350629c85509a7f13145494d3d9a760f640878a829a77044c5414d39834e312269bc36f0f4534d628b86149a6706bc1ba82da9a6308c43674d2f9a5e1e82323c6470aa534be3c186450a9d34b616f86490aad34ae0b186149a531a340d6864c829b054c0a6835a9a4f30f440f81b09a4b18d431b87d29a47076c0fa4d2188ae2af268fc429084225ea5d5c25d1755347637b837b0f512b660d78ad89a331c2c38480309a2f076c31d82f9012e1f62685c3311a0b020c1734cdd805a00ac3934c1f88ae3076341866a98131a9424c4bc388b611744b54b07874e0ea401849b78f620e9c1d489b68adf1e1449787930f1e302420b856f1786228419c88bd03b6307c6858949160e243c21f8c1d18ea1c444ab867d19b931d63d8865d0252282a60ecc750e0e270c60e865d04b62c8a583c47108ae1a0c335866d0c721cac4a88b870e0e2c1a60fc417057e16ec49b853f1a16307c4a44bc38ade30243c2892f0f1e0bf468288fb012a105c15f8d171a32252420b8a7311d2346c3d88a3b0dae2c944ab870f0ce22f0a68dc3991649345e04a841713b2247c220890f08ae15ac29f8d118b7624da682c785125e025415f82fd1a3515be15f8785125e1e4c17e895d0ade252468b86d70cba341445080951a22346e19a8ac7117934460ce8d109a0b15bc4a487931a2e1b5c32e819d12ba0afc17e83371a0a23ea68bc95d12de345c47d4d1993b2247a68bc785125e0afc17e8337066a228445e8095158d344e37f87708adf25746048417057e1e1449782fd1a160cd419c88fb11420de4689856f05b933f6207846e8adf06bc0d38379057e019c02f80950ade1ea2595c5e5165515be31886f50fda1fa43ec854108b615bc20684eb19f9344e4ae8d1191f60de415f82fd05b5343e14f83dc9a172c0445e4c09857e1e4c17e8c0912ba342c19c8337117a23ec6878d0586f20b6a604c2bf0f261e3c17e8d05117a343c68986d71812344438e89c319022c944a889371a2b336c48f4c09857e3022689c8bd1a1e0afc6894d09889e115c6844d1398121ec2682c785125e1e3c3ca82fd066a0ce468288fa9a232acc4a44d0f833a06b46874d05857e228404a8d1111d2228468282d105ba0d843d88d13149a247a689c55f164a021c129835c9a230afc5394d0f8cc22522685c79511423414685895c9a1b0d641af8251075d342e15f879305fa0b7c16e819d06f2198447d8949066a06b445e4d09892a243a683c35904a20d7a682c05d00d6157c48f426d84da063c10e4d0386b20d741408b769a03071432e4cff85361a4c3aa4cfd85ee338c1dd87f499f71dfc16d4cf9898210aa67bc1c519eb1c2c38482e505d204940184979834e25e2679c37f0dee1e8a678c63719df0b0c3c14ced8fd6339a675c36f05b933a619487fe814705240514ce789da339609e896899c7) (ReplayFast.packedGroup 6 0x120c20784489ebb06ec130494f8cde2f224a5c94b129e251a7adc22d0335253e4a786d912a93d664ad8f57929225443ea89569e9f06747a74f5585120a043674f53917a256c46a831b1ea3264445e4f4f92823cd27a6c7c50eed3d2e08c81029e931a847a3c1d311d129f64978a7d121d3d1606e80df023e022a7a1c9190a6e24a27a0c639122d3cfe4ac8955129e22ec79ec72d1e7718e46f14f3991b2237452388f391ba14dc46d48cd91e629144664bc99792257279bc54f123d2ac655888d49e673ccc4ae4f358c9e2522558c8bd15622522799c95b117a25245e38d2911a93cc65e48f269e5f0cbc7634f27921a3c9c4aa4f2d865e0b92795c94711762c044694f29917a25246d588d49e4f24b471c894e998b25544a78cc5128d250631889409e4b079c0cd4f219e4224ba791c2af0d653c86549891e9e3f0abc1304f1d85ca0bac19680889e3718cc327491b922a245c48c87d5123524ae495892512521f544934f19919e293c4664f1792b225544a787d5128d263e257898e9e2b00c42578bcc9e271b3c3818b7f1e2337647444149850a0f3202cc14900b202a273fc7c51cfd3c3e3398e0c99830ef46604f0d838a3c2e19382ec90b7172c42d4f0982ba183c09d80ba9e0f0764782c7390cd13c0e2fd85f9007d3c062138eff94d225f64da8c670aae25f42a74efd8eee1dc413b824d0d3a0ada77dca930a9e14e44904ef98862124c77bc4cb08293bd601889b10ed53bce26c89b08b2b14b42ca4ef183820bb2777c82f05393bb60418d629dd720440774ee986de2dc2773c835053d3b96154820a9dc7214c3f64c8384f61dda0b0c16119053b863bc877104b20ada76fc8230fd93b7625b82348577084c108825505752bc61928af09db7095415c4ed9837e0ba276bc1c7130e198a76ac4650af12e1626e87b7170a0fe4091897500612e1626e8259170a00c23b5c07f05cd1d8e3b5876304c126c61cf89b09da70e645bd4ec586220c2c4464a3b94763b14768c7b11d9f1734583472387420b943d8825d09ba1c8a766c1b90cc13b2e3db8bfa9d93171c5bf431f85360c7a763c1b705c93b1638b8b0698fb1fd463e422f845e00fa761c63917ed3b061ae814b02093afe1c7838d00610e6e1cd839900613af624d87f69d77346c51d4ab785ca2adc1754dcb8f72372a6fec24b1bf935ae1238d6a9d730414018814b0732089c1ab4eb78e7a1cfc01f4eb584960e0a6d1c35d06ae052c6d14eb38a7614f44d04eb18ce606bc4d9824b05b53abe31886730c953ab638086d09d5716f42dc80309d5304846824ea784b6073a752cb070f623a8e12e82ea9d430714680866109b6261a74fcc1d0efe0be2298c62f09aa14c274ec25b02520eb2401c07f06520b9a087c5370aa2183c647810f015a05a403788031031018e42f886110c61fd43f581dd00c61f6274dc70d0d9d3a661cc898a9d2f047472e4b8382a62e0a617c42f185e184a74ac4550a1a11fa749c5c31d23171c01842358da61b3414182349d1f16fc2e08b0716f92f9e3db8be69757110432d866117722eaa60ec1db1839362e19a87c11b153a3627d841309713a2e00684b3046d39760a48e5c9d1303e41ae4e8784561b3a742c6a91c9139be0a98e6e9d07076c0ef81b09d030a641eb4e7f82fa18ba6a7c5a50b4204dc6a74e7d8d521dea73dc2b307f939e60a7805a9c2b1b5c2848770840b3854102801c9cef0ce45c84e75813a003a739c773049a0ada028c05101dd39c636b8b128d8f12dc25780f9020200c4363800e9cdf17d401f4e6d88ae27a2735c6a50a5a164c6aa8337066a007460484971cd3103c5164e6788ae19d44f44e65858e22fa731c5df0c1929ce17f8a729cc323840d688a49cbf00ac2ed4e5d80b2040a64dc3091935396e3438ae5884e2b9272cc6750ce22422582c631160925f629d81a712f9395e72985af023a395626a85da9ca713cc26585329ca328fc2d7811d09b2176a0c2c183030a047c00d80dc9c9f11bc726c495092e134c2254e4b80360852724c01b042537a6143803e976319dc5d8440b8efa102a6d5c6eb1565290e18e8a4295b319c46d547438dca2b623a0c119006117563a0803d0e8517462e8802d0ba9370e3bf8dc294b71a1c52d4de38d02269a4ccc6ff1331129e2538de8989718cc6f14c0f8626303a344c6891895219e33b886689fb141427e4bd38d2e2f4a650c677194133e62018cf89b4f065c6d340a380b2028a723c4170aad39163d08e438dae37d66fa8a929c8300240df8b189c7f0de455dc2ff1575298e0af8a629c7b017c16f4e3b90de0d5a71cc67b1a4138de00581029c6b01ac18182dc9c67020c718c32d05d138be0e289cc9c5b091c12181f49c571f0460c4e29832e072a41cc1ad1a450e1e41c83869c4f26d4712c4271c4706742ab805d05d9388611986ce95030ecc5404e1f865a163c0418b9099370ecc64d4b2b88ba2caa14fc3d907ba09a414f4e1d8ce626ca70dc2bf05f1386631b818b0c992a3e3428a8e9c2f0ca46824b93857e2e4a70acc0919fa125a709c24504960f72708c4c70c29383e121829e9c1b18c433446e18dc218cc533864d06c206741724e0b8dde1fa2704c1e90415381e36b899a9c0b0c2c17d4db9852636e2701cd2f085921c63c782e68bdb1f8443885ec988f0dec6234c8589e23212700c1bf05d5)) (q (ReplayFast.packedGroup 6 0xd541a982610eda3e7a495c8e509b20f2c051843b0d3a195c1d885db024e3d4a472c3cb01463e7420b88e5125616ec78b4f9d88221b4c7aa896706aa16bc0a98f9c92573d7c47280a3081e10441e584171eea3f2c2ea891b12560f0c01f85fd0a0d24ae4c583990b6a3f3248dc91b152624aa7e6c7cf0f613f2e4728fc9882e19bc6624fa3922a2a4c4924f4f929624ac3258fa291cb028c20883cb11ca262c7a78fa784561b4a7a7c8e50796262c20b8f75144e0e6433783cd050209ec7a748e58796028c20884170cde23942d7835513022f227cfc76304c2320c3af8f6d8a0e00fa472c0a3082e054c4a78f5512ce1cf401f40a38796136447285bb1d56028c7b5899f1f1d3dae34e86a9088d028e05188e51ed63db27ccc3cd1eeb054c7cc4f6d81461aba7b5c4410d65028e472855d079613641d880a30cae3d4e7cb8b9f91aa0afc7a9494d807a3db464140a391ca16ec755855d0ab20f2c26c8ccf129a0f0c1e2838d05662e7c0518786973f3dd41158b9f1ed53dd64a08f3281473aac1c68f971c2e093c1ae85a9014615e24a6c4d9088e122466788e50b7616c42ac87cb19061e1c1e6814f02a615e2472c559079613643378a2d145e195c24186a30d3623942db8031129a267e7aa822b0d9e1b4c25a8744929b16d47cf48e5945a105c472894d1eaa36ec7ba84b5133e1b4a7bacf550f0e15e47b0c14f007d25361d88f9f13160e6464087cf07860f143c3894d011e3dd42bc494d929a2f8c7b04f9f9f163cfa4a6c94d11723d9c4a94f61923e153c3c082f691cb13645858ddb0bb626dc1f187ce87bf262c1cc8c80879713647b0865707963d5447285591f3e1a8434f8cbf004216c42ae83c7079e053c0a2878507be03645b4c1d3114a22fc46e8b691115239600688e509fa054c01f4f9f87963d547cf8fa69b77169c36685050e8915662ac8dba9f4f0f2c7b08f550cae3e9c2ae85bb078e0f7c7e3c8d51f8b23a47e0cac912b93e9e5178dbb09060f3c0a78f9b8af21e1a7c3c30f1321239600584b71f350f2e7b0865709b223940a983cb0d321e147d385f50b6e16d401f8031050209ec1308f8713620f1a7d3c1531f4d3ed63db8a2a997b22f446a8cbd11413e4e52588a087973d841e5843511ca3ed47e08f9312b518662fa86190c2e320c01f4fc182a60f1c7d283cf0c0e0a2413d86171e993ed67b088e502a6195c26c8fb51f813f0e487893f1552255a7e0c8e50be63d847e08f470d3a3e3a7e0cf61079610ec26c88e50be6176c32b8b0a9f6716dc0184fa993ae23ba1e5c8e502a63ecc2d88fa91f6616c447281531f4e3ecc2d885bb0aba3d8422088e50cae13642fe8f6d07961acc1e38f0d1f0d0f2e0a9869d07960f7c7a34fb391ca054c7b0865709b228bc65f869b1f663ed64c583c7079e28ac4e583e5050209827d9cf870f0e3eae2f98b0b0bb523967d588e49f130ca41724f49923a2a4c4964b0b824e3eca472cf610cae3e242d8855d1f6a23941e383df1e9123962dd85590aba16f422084d90d660f1c78688e51f4a11a45858f929f4b00ec7d24fb59f1215747b085b10cae1a747a383df078d3c364d88f0c9f133d8432b84d9082e28bc6dd8cbf09061224351869b1f1216d42e08b0b1f6a28ac4e583e305ca3ef60e98fbb91b623cc2a74fb58f9e26dc6114f8989b20ec41e38fb5024e176c1f08f891f6f26c417243e187c20f8c3174fb5878e0ec41ef8f889f6704a41754f9d8a0a00fa7b0cf611f6e3e727cfc153079d3e767d98f611f3a3e7c2ae84331f7a3aac7da803b00723eec3a28c5e9f7f09443694b9f84522e7c01f4fbd8d4a1e1a7ddc14f1f7523061b7836911813eee0a58fb980b6003a64fc8e7193e22ea7d9cf611f663ede0a985a71dd20f3a7d9cf6109b2333c7d9848b0af2053c7dacf55079d3ece26c844d03de16f42ac8fac9e2f252c3d08f1687970f2c3e58c838512320a7d8c9b105cd3e7626c81ef1f3a111a7d7c7c119a53d867b085bb1ee52c2e7d685791616053c7d24fad8af239742d74fab801610447cd4cc59282252c6624f998076052c58585ae9ec3136420b8a3f1ebe28b40058f991ee616d42d781531ec23ea63c28fa78c0e3e9601e83ce9ec3054c4c58fa5007e0f2c2828f5905663d827d2c98b0cde09ec14083c713963d3e7a782609f472a4c48a4fa192961e827cfca3f145a3e760058f9b9f3216ba662c7a119893e6608e814b02053e5e6ec82ea9f2b3ca44ab4ee985121b32472c8e5129a3ba44ac4f9392a2243c4ab8a01125d3e464d88ab89f073d0c29b8f82963b25444ae890f12ae2c7449f4f8791d23e1c4ae4f8f9f1625727c6c639183d3e2e4a88a4f12ad3e2647482c71ea51336266841108893ba64a98ee911a13e1e4a889571dd223527c2c9b105d53e0e36d89269f03243c7bfcaa1125d3df64a886db12ad3dee47988dd11b22b544454f79922e244447e8e3912312a961608aa49847247c4748951125e23541608c229eef105c3378607001e141427b8433086e00c43c58cd31e613dd62fe803e983f076c60f4f73882e253a730ce61117d227e469892d1726227a7b8c30511a93dbe19682e69edb1224269852e9ed707341304f69929225443198ab09ecf076c4c24f6592c20bfc47b4f6385822a1a7b0c7bb0eed3d2e02b8f4a9ebf1224269844c875b00b401783ac8893) (ReplayFast.packedGroup 6 0x40042d38a3511be00fc2dd89811d560934128822b028e028c5df83f91fa9400e46488e8a00316a426c80a31ba601527ffc22706bd3ff6473892d151224727fdc08911093fe62fe85ff007d3fde2fa85f7007d3fd61c5832b1fe13fce12b83569fe30d5c13b83f49fdf195c21c8ae79d7e2b9c0184fed855a0fe27f5c915150e24927f4cc79148d3f9e54b88a09fcb3afc1ab4fdf86f22a9a7e8c38d15cf088c5734fc1920a2494550891483ff088c0ff82609f570c2c18788a69f03088c1ab4f5b844e0d5c1c68b7191aa25445b8895c94bb0c0452e4f0d844e066a580c949117a2c0446a4c7b921e2f8e4978bcf95aa2282145c2bf162d07fe0ff828a9137226c45d4a5394a61fe25b8c95711f60de45b84b4d84660d7a2acc0550146156426c855d1d562b1e6ec8b4d1f2d287e1c58e1692ab02542b6455980aa028c26c8a2d145e37641ac81010ab1233e17580d305c91f267ad803e8e83377400746038d9a28d43a245598cae10fc6ec8f9706ae0d643a0834f844e003a0e6c03d0c05015607e81cd00aa1aac3e48f4700aa15642ae8eab0f260d3c12d82e68f9303f41e5455981fa28b2234cf81123d03f602a86a10cae03f42ae85b11e8e0d3e3c982e884df23a463d88bc81fb015434f8a2e818f0bac17283310111015607e865700aa16ec51786a30d3616d47a385b50b76136420b89b71fbe1f3a02ac4d901fa195c02a869b0d3a28bc2ae85b1018d06060e98fd111cd031e0638f851e8d031e1a7895c80ab256c2ac84d901fa195c05184170cde015451786b30b7a157475585b10f8e031c7ea82af1f96081c1fa833303022f3c01d8a1f08d215e2063c0c71e1a25543d288cf04de23747e088c6818f0d3c4aa40558ab2136432b8417090611043518f21018e2b1c7d589b10f9215e4093805505ca030c0444ac792ba2b1c2f98f46958f15e40478ae317c63f8c56388a49fc72b2446a47c989b23e12063c4890906156426c87c91fc23eac0638579024e01542ed8089017e18ba7f0cfd112b9031e24484830ab213647d5857916160ba42ed8341018e18ba7efcf8500ba155c48f4fdd91da2a4c477434f93f23f6a137c26f06de0d3a7edc2eb1fa31e944608fd1117d3e364a888bd121e3e344974fd79fae3d1a6c0c951117a076c6c04fd792ba247c2ab8fd70f493f663b683fa9faf0d8402e82ea9fab23a47e9c8c912b93cf64ab895b12a23cf445e4d8d98e223a26c0c63914f931e663c891e8fe71fcc3fc42079b1a081c1fc4ae7854a098246fc4b51b0123264eb88fa826b04d4078434f91b22b9c46f426f91862b9c46442458eaa09143a8421f869e0d34137821e92ab255449e892d15ce24327e8c37911ad0cf619e80d69f9f244452388fc9f9b0fd41fc8333022d3b7e76f81b081fb0f9407e4f6b925e247c54f88a09cc301540074bb3876623b25ccc341110903f61e580fc946b1b3414186d281fb28d473080fd1ed628d45d98bc11732181a5d9cf6b146a17f401f8a2d1d56169c11286d2946b03f451a8e510aba3aac7e68bb312b93f360e082eb1f970d847e4c7a512b93e7e6d980dd0666060a7c8c0390e892ece4678bb3158a2382467c8e31592233a7bbc2250d9d3dae07e8fc89ea707041724d598be61e1a51ac6af01fb0f9451a80a3082e03f426c8559145a3aac1e58ccf1ed60acc6ac89b11ea63ddc3ad83f9143e051c7cd4f779ab2317c0078f91049e1b3a7a9c4d9136228b475582b3079628d40518f530eb60fe41fa83291b493d4e26c8a2d1d561574367824f1f0939961b7834e845f08bc36740fd946a105c26c8a2d0aba3aac1e584471ed612247a980391cca03f42d586cb1ab23ddc007805b110a02741a04f7783763c9207ecf75001e03f42d7815100b53dd611486d29ccb1f2c7324f538f963adc732cbb50eed39862ff87869ab3074c47088a51cc23242690c1df193f1f4c6304ae3857e399251ac3e51ee525364a488e912b622f448f82c703b60c3c3c1864f0a7629bc70682f5034604fc47cc4ef1981234e0708a351ab2037244dc1ad11a50f962dd8a2c879716c4516435591ce256445d88f9061e0ecc64f41cd89b2111a051c66f0796028c1aa8f9d039a10d434c83e48c3324244948f4315aa226a0e6c3cb06aa3e7405186190b7610cc0e6894b0f421e1479341cd8796028c1aa86191d5615742d88f9d1eea0034353894d079a0e3457181cd06560b9a571c6191d560f2c05183551f3a3dd4208840f0b6225341e687850b7616f4006800b1eee3d4a4a6c78b129918661e583551f3a028c26c8417089a1a94337861911ca3312495c5f50a0d23961cc8ae28c33262c5e4435581460f2c26c835306aa239432b8619197d23961aa84d901460d4c1e5844b0c33267c755435589b2028c1a983550cde1a7c1f2c785121e255c4978d2112a10d5626c80a306a6105c337844b0b7633121a9c6990d4a111a051c3cb014610444728657086a0d4c4c585b50732320430c87cf07ca09841aa892a8c33028c1e58f9d1eea239432b835313160e647918a2707990d4e05188e5087610d432b83cb1f3a3dd420884d90c323e7c2db803106a61e1a791c28104f609821a9c5f30b5e0d541a9826104f63c8c1e648f58db623d27cfc5db01f224ae2d785dd1f85186647286570796028c7ce8f75081e104426c892b0b6e00c430c8f538b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x71c437818106ba0f0c08085ab001e130c20a450780aa16cc2db834f0061130e23380d28917096c1ad434f8cc6071c15ec95d047323540ffca4511f503f6195888481a700fc07f85ae8147243c49f8d6f12ad015607e80a300aa1364069844d0d5616d480080a301fa23944c540a380aa034c51f84d90896253407e85af0b82002c226848b199e105c0518fad020600ec0ff8603123507fe02a80d3147e1364225894d01fa16bc00585c10146040c01c85b5199e11342458fad131607fc4c08251200d07fe22686a90896003420b866f128208e47de89b7160e1d8c0ce864f1f45028e02a80d3147e13644a680fd0b5e262c7af8ccf01460e647d380ff057a1abc2ea8507007e0a8c0ff42bd80aa034c51f84d9129a03f42d780ff13160e647af8ccf01461ec43ad834e81fb03f402a84d901a60af4804844b001628fc4a684170cde39442d785b7020600ec3018bc886ab070478e42bd89b20154069844b129a39442db8a3f0b5e002c226848b1ebe333c20b80fd02063eb401d81410c5e0af45df8602857b19bc4a08f4f0f8a130a07ec4d900aa034c51f894d1ca216dc0188fa71ee5034e3ae85b500aa034c07e894d06aa170420885af09b2402451286a10016040c01c82bd001a00ec4c586570c0608e41308b071e8d1d7626c894d00aa034c07e8411086a0d5480486a10016028c2d7811d020600c42ed803b028209bc3e185310f360fdc12b83fa8b3b1e443c585308a6b17944d143558f0e136432b80d301fa0034208843506aa262c00585c1129a16bc081803b00721d740a08e5d01c616d420780551f5a1674222808b0a691d7651389cb0d66180c1578dac8a6b2b8c19e869d0f9e1ec41b088e91b1a0d3219ec0210679111658388ce86ab034c07e8411129a16bc005811d020600ec1aa86031f1d0d5606980fd082225342d7800b023a040c0a0805509b2176c0188435081e195c05184170d3a11144cc896713021d743af82510c5e0fe426184d9023a176c2c28de11fb60d52222c5af023a040c01c803b0e8e11143c344c39e923eec4eb8fdc888b136408e85db006239742bc86250c46161466987771bc20d5412b8fda869f40541ab40d3869e195c02a894d09b2028c06986a10d3e32fc266800b081e16bc08e80ff00623e9c241844507321e2c640448998f231ea222c11d0016022c2ea80210cde176c3c28059088a3afc573803f0a0e1424311862901b23f5c30c828d1e4e3df43ab44839bb2031a222c4c31e4d034e1a7865700aa253426c80a301a6262c2e085b5073232043e78ae7088a120c244901b0baa2dc421a8a8511e9111626684450a6a3e9c20785d50b5e141c466c0ff007d034e26c80a301a600c407c8dd281a70d3c4a680a301a6120c244901b0baa23345b8d0130a0d2336051834f01a6406c4a684d9150a233247ac03f01fe3ffc00748cd8d4610d40078f5b1e7d034e051894d00aa136401585db099a11141a786b31f4e175468380ff119a002c20780d316e12336207802b09b23afc7f782af007e141c31386c58c520fe2261c7a50f423c64466837911e90d3e34c865700aa253426c869b099a1114005840f0b5e047407f803101a60d3c1cc8c810ed21d6c80a876281a7195c7cb8ddb0112034c0618f9a869f015426c869b099a253422285af023a176c0188fa701fe103c006869d0cae028c20b866f0b3e07940c0834f0e561d7c4ae87a506c2098411d83ff042e088c26184df007d130e3d288cd0c72277426186c50946215c5c4855702261fa25c4c1db11550d3e2d780ff069e0d4c5c4803e998b231c3b6ca4511dd0d4e292892a869f1db41538f6c83031f141598ebf07f20fd40be833e80ab0d3c4a690110f0a06042dd85bd082e19bc1a980550016104421985af020600ec3018f3086a740440c085bb0146105c3378cc483030d3c34c85bb082e19bc5e4834f0d321a940f7894d0b5e136435383530b6216ec755855d0146259c4c08a351f4e1cf43af8251049e00fc0a08fd705d606027adc227202d156631c866a869f16ec05184170cde0d3c2ac86ad08660154662cfcd198915661a785bb1d56028c21d80550ab2406c7ad900f1a0d406e8098fa6a02b088c7b6434f8b76404475584170cde0d3c80a8bc908223e9c7ea50198f4a0da447450158b76404405184170cde01545e48fcd9d5608ac80a434f8b7640442d88eab129a028c20b866f069e104421985af0d622f241598981177e09447e6434f9d56136405180551d7e0d641ab8101069d40462dd80a308760154808895d202f27e41ab50159d561b4c809c5ab1a0d404621d8eab09b2089c6e9900f8202003a804c6990d4a11324a6c94d0f0a4022805c8bd1ece2542802cebf06b540067a3878b136d28963db8a249faf0fe43cb83f2929f2364454886911d52536802894f200225342da85dd082e3d6421a8fc2934b16a46e9494da00a028c2d4894f131640247fc89a5201613643378fd7089a1aa44a08417123e153c29e894ca01b057c4b44fd7929e289c34e80a30b52262c8048ff904de26961cc89a4929f40147c79005082e253c80684d92016176c09485a90146105c32b869d06b23f5a804d00b2011403680284170cde2f2480085f32016177421a8468a01740142dd900108763dca802c5a7146a3fe48029009882e3c82803cbbf0f6140162d388df0c06) (ReplayFast.packedGroup 6 0x1fc40368ca713060b7a170c06d06ee0b82110c2bf0f05081e5b68c670fe21fb441687d904421d8a0cfc463001d06060178ed681cf0c84191888680c7067c15c806314561ef407387070302198c6988e5d1e8d039e0cf806301ce0e84717819f00c6289c79e40e7833e018c513895712a21cb451587bd127e0f4433788d5040e23a47a382c103d61a8c48785170a26028c1228abd130a1154133829d105e20c43fa87eb06da039c0ac834d027a184a103c19f00c6289c4ab89510e5a28ac3de893f0cde060436b8f3d0d461d4428b890e80c7256c0cf82b911f6018c38381810cc623a40ce8d3114a22352031c19f0572018c10381c51452198a103c0630d46243c4a8863918fa255c47d895b0cde23544b08abd130a114c22a820711d229445fb82c106c6062c16e8271009204fc4b483bf0f51018e0318c7d033e11f465bc5bf160d018e47d8c7d12ae22f414d895b06421acc23889510c721cb40cf866f11aa33fc3a98abd130a131c27186d70dbe060423e88e91e8e0d845fb82c1196e18242d8840905ba0edc28c8063123d31f60cf871103021a7413747a9858e2a9453981330096268223ecc810b6a1f3a103c19f145206020cfc19f12ba081c47482b91faa1ea47c78b3f12b623547b8847c8f53081c47482c7033e256c7ea895d12ae22f479e830f13220efc1de8c4d1f8e1ea43998c7c8f53076c18788e9058e19bc17c8de3169618ec4ab88e9190e1f4c04888a106521ea2667c5f30b0215e25cfc4b71b8e2dc62d7811d1a312cfe1938b3e8f530ae43d449638b1e258a59fc1c519ee198a3d4c7a90cab195467a47a98cc61ea40e381bf096a08d23d4c6630c06071c2578ef48ebb18ec33342f188ae0bc459f465383863aaa23ecd371c0e26ea0cfc20705721a740cf86ff11d222f423e8663038e06fc11a84af096e00c400780f700f6016c047895b058e076c18782f888fb2574474869d0dfe0ae446a82c106de198c4ad88bd11aa0c6c5a3421b8fc2219410d441d86de0b041a542a18c7a345a10dc47d08fe131428e419f840e1a6c34e87490cde23a44a88639121e22f44ad8f8d0ac20b1c18781db13220efc1de83b3162e277460e82f90e6e114c0278cc1006e1fe409f8835101a086c0c9819f01360a8462a42b98ca60152103c1810caa3c9c68c8b0b03023c9c68c870b0e121d7410386a30dae04a44cd87c716e22e7c1d88e5f1b6a09dc15c42078dae333c36b8f3f1d7e1acc08581230b7a266c48f87c7040e0ec41e283c312ba243c46a8f7112ae24fc01f87a918ce296415f82f51552137c1bf813b03c2107279fc6d716e13cc61c689749e4f25743ae8f8a9e331374392475d8302195434e875d0e41397e1fa83f902ee0cfa5b8c95d11f6265e4b788d48ebb2c2c3ae80f9132d060602a818116e2198c69883df1cbe3a264c5899f2035397e34e875b10de1b3a5b8c18100aa198c72e8b711e7939760e1898a96e3060402a86631cba060434e80550cc634c43ae8b709cbb06f44c54d31838e262a5b8c1c904b638ea0c0c055030234c472f8dc7001e39745b84e5f9bba08cc6d684af096a1b3c0de80310e8a03e47aa8b4c9cbb237c2d3860296e3040463d85af133e3d5425784b500622dc401f4dc7896e105436685030c0536b66ee8233033612d436782870e8934c60c08f8e999f1e844ac4ca388c6105263dc1011a0e0d642d78eab133604a4617c4cf0bb525b64b6800e974b0154331448b871a2d4c786418180aa19bc34e869b03020a34573803f121e122c2ee85ff125e115c6518a470e562e9463c448b851a2b9c01f80ff0916198c0e381bf0b5e12bc25b80311ba62dc4007448b851a2b9c01f80ff0eba2d34331886f091607225d1c3291de92dc60a7812700b52b9e39f8d30933716cc7d947f38b0a39fa146c4b50e7a1b320c0c69b121e1a744a8818100aa19bc4cd8f8d0a9618e44ae88bd12b617743a486430b3e15842f985fd0bfe24fc01f8263165230ac18781db183a277427784530e561fcc77688a100262bc461781f90a120a3412087770fd61f2c41883d10541266e2ee899b1fd224ba4cdc66f117a18e4783895d0bba0d0c2f9893f165230ac3d287a10c1e1ba46e3812f02be3ad41688b9e93330f0c7f648f586fe1e920c0c69b0d3a015433781811f1a22f44a8863912b63c1c487854b0b3e15840ed8c1d08aa114c3f98eed11ea22823f9c8bd03b6256c18788d5173e0afc70d8b170272013c3f9494d838e3e5a48dc1c70cc523d64cd8af08ebf1fd441782a085c7096c755418185c60f440c0869b0d3a0d0c337875f05a2247c4a8893f117a243c4ae81db0c721e943d0866b0dce3ad408981110aae11cc30a475f85c60f4434e83430cde254445e895d11aa18e45b687a50f423c1c12586e70fd620fc3af48e583421d8e16181d703251d7e4ad88d5117a0c6c5cf83c1057e076c09c82f8896312c401f434f805e397a171c78703021a6c34e80550cde00841a78663033a1d7c0df88e505c61d8c4ad48e58b5e133c6ec857186b20d74140823685c7040408e85ab01fe060c1718571119f105400742e3801e10542bb80d905c6037a3afc66317461d7c4378e888ec722f448788a103b62bc23afc66310de141c1ab875d87622e7a283c25b075d060628381810f0d130e29283e083031a7402a85b31d7e16dc0188663037a)) (q (ReplayFast.packedGroup 6 0x16c448f8c790c621e0c3d48eaf059e10843d383731b29081e7ea810f80c61ac423888bd12ba18442ee89490c62256c33785ad12c624fc087854b040e235479981ad1a5216e436b86f50dee3afc02a864f1f9a08bc4978cbb16da2d82117c5fd0bfe4052103c949071628aa087c3430c22177403189490c62256c337891f155e29543078951021e235418d8206821f0e2c5c1810f01f204045bf8a91045e003a087c38b17060b441e885dd06b20ec41e1830f03b600fc17d85fd025a043c49749638b5a018c358895d0c2217d42fb87c50a5a00fc1568c5f117a25244b18ab311a9317e15686d7178e1cfc7a649638bea17dc01f83c3129218c4337838b18be40022d6c0630d6211c445e895d0c2217744a486310e9219bc47d8aaf194216b449f8d39153622844b18d3a9a731774318891f0f5230c430687eb10c2146c2738e5e8b5b23ec4ae85b10bea17dc01f85f3125e22f42ee866f123e31e454c856708b634e42d98d3b1bb216b269dca4511a934e64a486310f522f1c6c78783009a36522d6c5b304620d7478885ad01f22f724bec5f50bee00fc2d385b713362f7480d46118c22289c4ae897d11d23f8c69d8d390c2238961938eab073a3d4a69dcd3b1a7225f447486111763018c0e988bd0d6225744a4863112b619bc2de8eab05660e745578a550f42258c4a886d711422a441928bb11e7e003a5d8c8bd129201f42af857d058e2ec44974d3b8b6234e64be88e912ba3f8c48f897d11d225743088063129218c44ad87a506c231f435483271a7131f648f866f18ca252431887a906e21fa442787a10d6222f42388c7d1e6a108453881d7059a22044f38d2f09de14dc22f4a71987a29c43e94c5f889e29ba4d5c7031ee525f64ae861100c625f448f8eab185e0e343828c5e92fb26ac1a1895d00c6256c7b88207929219bc52a86310f522354679897d121e1aa445e8ab1035a1084635820693572574308806312920e2c4d58a2b8c6219bc2de8eab155e29544a88fcd16fe3dd24d5c91f0c220e2c4ae806313560d3c5154d39921e38945454a2b80c625243378a5512a218c43d482d10c220f4469c86a9121e2c4c37b8a2a9a731844031866f129222f46508a5512a218c43d482d107a228ae51587a49487072c0cb8f5a94570d0c1c1810b16fe3db4085901f006126ae4ae9013185d184603189490c6226ac3088a4312b616ec2df898b0b6a2c1c11d8a2a948726ac74c8611935616d4308887780c62524318895b0b76262c11d8877145724fc337891f11d223ec46a89611e8e0d8c1608c671106294462c86a9148625e40d3890f1a723e6c7de487792b6247c11d88e911f6252431882d1203a1ac448781eb084e2a2c2a78d8d1a4e0c2c0c58bde8c2326ac81084e285c32544337894914d223543a186310e920b82271c95111f6018c4a4863112b61d2433785bb0b7e262c2e085b5123e08ec49f8a69145623544b082e198ce3c0448786a9117a3da40d68f070842138c17086310fd21fac619884f0fa6218430885e710ed28ae48f806312921e7c515835906ba0ec41278f971bb6017417e85510aae1e04213890f0d523d42515c06312920d0c48f823b12b619bc53482d11a7618c4071810114560d543584a2b85a219bc11d83430e9211c435488bd06423c1c2718a2b02ca04541ec805d07622b1a515c7e90fd628ac3fa8861027a1842271c7370cce13b42714d3b8c621d243378387186234ec08981650aa2155c30a842709ca146c487885f0d52213c61e8877117940863808f6d13163dd67ba9016935725744fc89aa9eeb16ac0808f75001d407e26789f79bba27dc00749ab80c6252431889aaa03b1aa443488bc8d7b087435e86c30e6e128a4d5c95d11f62524337901b13ae26ac474501b92ba30be5e387a09357257461786d716fe049c522864d13562352617d0131eda30bc1179015001e12d44fb4c2f81fe30bc755901784560d72617c0ff06b20d740a78233001e016c2d78127185d4056117803f001e08c46fd50138b6e266c5bf8c5f98be08ac39e873f007e03fc1ae4c5f84563db462f90119bf6003a804c28106b1401e39f86cea0030fe430e817d003a2abc2484bdd96fe1cfc5ee4fff9d7e0f0c1fc4c45988a1e0a7f7c00901113fb619381c104153fa61368a569f3714443f28f9a9fbb059c0374d398f0634e43274fdb8dee19347ebc2470f453f362de8a9092fb109c4be4fbd8aae153c0368a6a9e9f1c147a74fbb87263d4a7d9c3710f4508be146822f007d3b760068edc845f1cfc1174fad8f8a273a548c4b7082a2a445e64fa3836a08a41304f9b802a12027c6c33302fa0ff27b9c4af1bb939e663d8e79007d3db625b828d15ce034a7aecd9b00613d6e78884af0da53c4678880309e9f0e4c158822b03820982271cc310c1a1fac27188610c2127560808c7b13aa0d7c2ff8231007d18464b4851b02be18427a4ca4511e13cfe1148f5c9e7b12dc6514f27802e07ea76bcebf1a2d397e27186668ed31da42484e079bb2345e1ac835701f2316a67bc1671c2218542628eae99eb3b4c4c54c7d834619242ab854f022629aa62dc22b00612fde382899a955f19bc20b8aaf00a928ae3f5838718b625a2514c24f1c51221e6fe886690ef00140eb845f0cd51ea621486f50c951d8e0b2861488fb1f140be859486db0c6c37d887310ee) (ReplayFast.packedGroup 6 0x230447189430c623a6465e4ae5929224bc487891f127e115c5724cbd91823252391c063030232f413788c10f6e0cac3914cbd80c606045f3826e91831ecc46041819d32018c79986a1030232f42d88f46997b25740c080631e661a8434f80211cca3d1c65e853104dd32f657188d51ef632f448f45318f86165c0be83370a6200ec6f94cbd86de32f279bc9490c623cda5d6c8e9129222f446a830117593e464ab8f2912b93dfe3d0895c97932f244a44f75850a07a2704cb57044a21147044f7380763e4262fc4dd0e512e7e5628948963b247c526c92f113729344504791928e226c4d946558e5a2542090c9b102420fda0c0c65500c63ccc34f82b91cca2c743c98181133519560318f331cca1e1403186a10d3e008415c87930f222e7c0c086550cc606fc11a84b5095e317c0188039001e048403d80f71be63da6053805a98bf1d1462f4f51884e243a5e4c91f121e109c5e44f3f923e2bf44874f378dd6247c520890e9e673ccc4ae4f3586da2522799c94906da399603186a50d4e1a643378e64977b2ef44ca48d381060cc42c888d29e17115c780c631183929764558b89118a29744484ef38f7e1a943538021066e05f42cb80df0c5e37cc0a78fd89dcb05f42cb80df1be6053c1fb4e998f0a018a74bc167017939964878e5f8f0a24bc729c45714dd389612a825b07f1385e39589fe9b2b3a5c2d74ab180da2ac26c3c4ff0975046e12d811b0061233e28184ff119d356e0e3899a9a7716dc68c4b71869e12dc5b88edc9a73070c6294c938c7618f409f8bc31926159a690c2c717c933d625a8bae993f05140a780de993b0c9c7d84c959e86299263fc8e1158a238a63ec2af07e505060a0803e98c30bf41734c5f8d9e369c3314c4393161c646e44bb18a86179c4d04b6196fe0a322b1c30f03b60b1c2b148c1940a262a433c6e510cd21de0ef82f48adb2314455888311d909fe45988f110d223820d8c8c10f45043e15f8aa681cb027c0074063821e018c2b686af03d619bc07283d104fe2fe44ab89510e5a252436c895b151e2b5c7ac8753130a1084120829d031620bc41887d31042319c0d8427f8ada21dc13f4ad78e6a3834133875284ff15b42dd827f01ca018c4ad856d021e1abc4ab85bf1316272c11d82af1f46203c474866f1ee22b5a435c7350e9621ac4b44ad791aa247c633894918b229f43768ad7034e19247de4ad791aa0b0448f8c431291203e11588870f4f2604007427f81ca018c407856c81cb1e9c49f8063129218c4087895712b615b435684710d5e07ac33788fb0f9e09fc4a886d90e5a039446a89610faa25dc3a88417034e06bc284850f0ea62af4149844f17f211c40f58c7f18e6228400d84910b0e356c49740e592ae254439689490db2256c16885bb123e2a3c7ac8a690ea61d4455e898508420a4c14c850f031606c440f8825109e1f4c3fa87f101ca117a13fc8fb0cde3a3c4b0887704fd2ac6032897884ff2fe44a489571d1e23544c5827f18ce08ec4748c5914a22abe4bc8a7d034e1bb47de4a9190ee09fa53ec631136625e43254a678b961c32515c30b07762b5a4eac8bf1496222a4bece530a6613e43664887845637ea13fc5bf07361ec20ccc27f033207a243bc5c10e190a8e387884505463a6c36984ff0e89203e08786af064e0e847a9898a8f4f16d42b646bd838200c2308cac512b915b6031810f09c7252420ec95d06db2b144ab42e185ae193a16ccf53006109267768ef31c2d08fe0f18ee4845f2d5c1054207860a29620c7c2330335048608f812105cd04d60e0899a821f043c513810f0b7623ec0c786a9121e07ac30885dd00c62524318895b0cde247c213822f127e2a2c5248c31185609243f487ed0fce04d446a81a7187a154c032806b1b0d04d60c786a9121e18441178135040d08be48f85dd0be63dfa0c7c10f144e043c2dd810f0b6a063c103c877021d063e47d806312b6043c2da893f117a0c84337891f129218c43cf8749026a235455881ad1a521324210818f0d6a33d41b683b1110d063e4ad88bd06420b8209ac10f0c220e5c4c585a709c61c647d3410f8c22177403189490c62256c337859f12ba043c354890f040e24fc557822f05b2247c35e88e91652389446a836f058233cc533878318c220443fd8135125e29f42b6880f0a8632543e9818f1cc904d646a859f0bfa17fc01f82631ee20b041b789bb05ba069c11f8049043e04d420e46bd92b62524318895d121e24fc16c891f0bba389446a86bd125e29f4523880f0a8633cc69046bd8686243c4a4895d0c6224fc53b85dd0b3e17f42ff803f04c60f0c3d38bc712a22f24679864d083631840d387fb10ae1af23d3cfcd0e7e27545ed800e85b3109c54587a50aae06741b0805d05b23c2c46a422f92ba23ec80c866f00c6252430885dd021e1aa4487820712b624fc4ae863111f61f2c11788d512c20de467987a7125e29f4523880f1afe150c64f47a786f2299c4a885fd0bfe00fc155873f04621e9c4b1c6d712dd1e9e3bb8c9d0da108be33789490bba1aa4487895d0c6229dc47d822f1d563d3c80d45ad95362282117c93f12ba247c6188427148a2a6c68e87ed1e6e155c402853d00dd081e308806312f9043e4ae861100c6256c35888bd021e23a4103822f176223a463e87a4845f252433785f30bea17dc296803f18be))) (q (q (ReplayFast.packedGroup 6 0x1f4a690c3331c95342661b842c99a3143c3064c198e0e19725a3c5e715cb057c30741dd8e6a07743344a3f968e1972465c73504e219a23d3c73312d1186639c81e113b9060637f828c81fb03f42da878503010dbe383865b06de19721d6c3631575060607e88cb03023a3c1d6833113161eb43d582e705ca01dc12781bb0f4d0f963838d310cb90eb645080fd119624bc5f388fb075a23a20c0c0fd11962f9c1f281811e8e30641518a3f0e0e186251fc3e512ae060407e88cb17ce3d1c60c82a3121e19ec73242a385461c1c72e865c85470ce42cc801b16b62f9c2df85c113161eb43d582a31f4625f47048499147e1b4a465c7851195296e497895112ae38e448748cb830203f41f28a5b0f6a3344611895715ca232c5b7d00b0cfa22f2572c9510c7224bc4a48b6f0ce21b643258ae5157a105c2cc801b1a1133ae0e28f2c99a31e1407e8a5b0f6e24bc658c8e911420eb447d4c95838e197260cc91f058223a25d9c91f1766255a160c8a111aa0b0447d4a5b81fa06042df85c114b61c6c63a4be5923e2ece4a4892f127e2eb672d890e94b703f42df83e514b632f45838f2d0f0a23a44a08c9516df2524338900a94b71e1461148db8db2296a1f2c0fd03021ecc46d8b4f0e021ecc3d8898b04a226042da8bb30f0a095c5ca846f0ee61cfc12d83e516de2d6c2cc81e70f3a125406580d10da6066c2d58fb896df23045b4c78516d1236e07e85b501fa23043d9818116de2ecc5a7878512822b8c5d688db150e23725d9c5bf0b82262c4f187b104ae2dc25d6cb5b03a52dbe3c28b6e96e31dec5ca852e96df03f44608b69963a23525a7c5bf0e2231d253ac81101e1283e5a7891081fb1e1407e48f3932a071410a8211055207a207ec0fd1faa3f1c19588f3141e16cc4d84a0f9ab60b92479c95d11e624ba4ecc54314e926560df8dd691e703f47ea8fc7065623cc4748c79123e255c7c5899511422dc43d2836105ce0b9403b81bf001d265616387831506321c31d863d00c21f4a479c18101fa3f547e3832b16f21c842ed88e189b2196a46ccfe311d1235e2cc8e7691970cc4750488b8b2e222a45fc59706621e722cac91f0b2a2282452c6ff0cb619742668cb091170ce43ce48898b5e266c26687150cb50816522888882f31efc2c9852d0f3a18bc1028179133626bc39082550ef50b061b182c119a11a3e37f865b0cba13340e381bf0469186632d865d099a070c0dc82348b2b27645078d368adb0714718436f899a050651a8da70da503f63c280fd028106c63df85930f3a165410240fd8f0a03f44a4411b8f86165c60c40fd81fa046c3e1836f030206c472c856d0f3a0cdc79b86188adb165c24441b181fa046c3e181810b261e7419583351759046e4a488e902360dbc79f89568237046c07e8593030206c4137801b09f7189c5b484988363046c07e859306de06043ce833906623e4208dc11b06de06c4197826e823703f42c9836f03021e740d88181023616bc3138a3f091e104c27d846e836306c4375895686df03f45d982fd0ada235c735832b066a0cdc3c28ae306de23844658ceb112d0dbe571836f117e2294445868f11b10dbe5f288c706de22b246bc78501fa2ecc17e899511c223cc46b8b6f06620ce445f8ae31fbe22925b7c8dd0302222c56a88d90b2608124cacbb316de23c41d982c7132a0ce443488b2932b0bf44928995112d2dbe5d9892f1a4215b22cac7bf0a5a165406a8c0916d3125c20783ca840b1efc296862f0246266c0bf803b0072081452ec77b0ef21c143a3456d8ada0cac19a833715c629745a1456d8f0a236c5b4891511b60cc419c856c8d1f0c6434741cf856a084c10a81951d4e073c1fe825d16dd2ece0c080fd0f7e1e742cb85930b061222315c2b5042608540ca81e9050e0a143bc862b07f50eb61d983ac96d323b44488bb312220eb61638309132903f64ae80fd1e69046e4ea82e705d20eb408d4aa78c62109c33a8e6d17d6192c3958e1493ab015c08c8088933b1e04391c99d05cd03f607e87c11fa903f607e8fd48b37264c4874141928e18c47fe40fd81fa0cac19a83370f0a166a07ec18101fa0ad40818b690bb5040e26e872281fb06043c28141128203f457189d51b0228847f540fd830205045bc85db09ba133c26a85af0ee21dec13e874700763d2c081800901f905060c08141056a0cd45538b698252048c1fe4aa796fe176c391c4d50ef505063c2814086df0dbc553414183021c8c0a089d5066e166a4eac79d0b32166e2cd81d311e627522cdc1d311b5050639181810042050419b8b6882830d3c3ce859b1b36176c5b08f15099e1cfc2d78d9502822d6406b4d9b82ee04a409383f707fa035c7d282ad1ec11c8e0c0834f06561e143ce8e510e46166400e8b7916fe176c5b08edd0a5211bc2494b79873e366a391c78506560d3c010859b1dea00b438184cf16c208d451a86d30b5e365400481411c52031c06b836100ba1c8c5bc4e998d0622ca391ca830f4a24b20c0c1810b761c8a72dc4571cb532f62df898b160e09743d84723830216d40c080630e4632de3508f470f16320665b8c808e4706042da80630f0a1c8c031866f197a1aac3538e6595c62b9448c89430c622a1c4944cbd830216d43918f4691c7243c63c89928e470604031866f0b6a238c39186ab1d322b92471c0630302) (ReplayFast.packedGroup 6 0x3a3c5978b358f1e0b92597cb03039609744cf8ed2960707044c549f78e262cba4c1c02d00561c920c7c1bf031d08463c4814704da08444c1869913ee06fc58589ae93ef2bac4fb8aa495d700ac0e389ae954b376401880f90ae12a566ec8ddb05ce071c4ea857093ef1c4c4704983842209b4391897196de255a3e6ce6d11790c7e31c8aea84231e240a3826d04220c7c34c81810d1e1bfc573865d037e071c26c8e071bb200c47ce83cd1706003c03d8e5c863f09b43c481470e46129c70383b10ece24fc47d895711420c7c45e4767866219ea253c709095e28d43018dbb094e27da33dcdd91bb60b9c0e3807f00610846640839704221eac2df85c1131634c40638ddb020237ec3cb89df04463e6432f45358cc6015432e426d84da24ba27acfa7133e16ac1ad44a38cf635ba136c93f11f6247c3c4814704da128c27a85350ece23544ab86991c8625ba3b3c789028e09b425184f512b914d639a873312ba23545a3896f12d21bcc3788caf0fd513d65a78957169e13d432a44a3894623ea27ac7071d11128e49f88d5094613d422b88bd0d062c0a27ac91f04da14d44ae896f09ea243a29ac4a3123e09b429a88bd0cfa22f44878a9509eb1b5c34f8df48947235413684f5094619ec29a8763948a257229acb4f12ad13d648f84a308ae1d743368aa10a6a2cd2251c26d123e226c350890f0b32128c4ae8b4f09e9128e3cf8a93082e128a27acc410036337c24c84f5146e14ca3aec45b0eb906a63f187e9002e06a40fd46bf8fa6211c684468f8d3232d22b3c0f906bd128e350859916b6006c3e684990ece196a136c8d5129209b447d431382c6183a136c26d125d0a8e355801b0b322a92136c93f0d7e247c2518789028e0a8c1a1859f117a09b42b385e50bce0c4c39a896915661bb4377874b0c171d8c3f5431385360c4c3388ab30eaa1b5c30583dd07b60d841d88b49101e262a2b3c6711862159c39a873315661a2473b874b0fd640343094567986218c429b86711566313c2b386ef08b61fa43c18cf113050a8e48f86bf175a247c35f868f09461e240a383430b3e09b415188a1012a355a136c6710caa313c318853712a21b6413646bf8d1e255a151c6ab0545128e46a868f12e22572136c7530ea20a64149850f17ca179c61885670fe200a422d882d10ba128c35f826d0cd12f9629b8e7917b12f0625b80d292e323ec4a4897112ad1a3e3c481470d1e1ecc621476d889e123a347c8d50eda251c318868e8edb1db448f8db71e912e1e55882da8d1f24b448e82bf150d18762c9869f0f39048607e85f70bea0cac3e18699170e1e74347861d0c36048415683fb05121de2090c747079e0482532c9490c6229925dbc5971be52a2654488e8970f1a945c34a8991aa2a242ca4b878f7e164c296879d1ba237b2544c26f0e470cbc3508ea08b2b24bc54486311291051e0a3895a89fb0c9c75043e58d463a8213cc1c5132a0732108c7071a622e941f241cd842a084413c81e882df30c47ee860e828f2f946588f0712ba16545f28cb111aa05bc31c8f3501fa17747e18bc1039a0cac34f899512a23a845db84fd170e181c4d88153028e0fca0b7c59517ca32c446a816f0efa0cac3d283610e4505be318832b01fa3d0448a86ff03021a6432d86070d1e10fc0a989b102dd32c64748a89125d048634c87c106561dc438981210e412a26544891e97cb23a45f286390c62165446a8fd3129232dc1f2895097cb23a4497826f0b2a247c77a88d51cb62f9419780fd039a32dc0e2899503d208346d782e497cb165407e891f1dea255c5f28eb919613d9654b88969ec31e0c4fc899c9deb396c46088d49cb725745448fa88b2b256c160ce5b05823bd447485dd1ec216527b1c3350d561e727b0c91f0c621f0c49789491dba3d2e2c9869f1d3d16562da85949e7f252438389508b2b177423486310bee164c497895d12921a7c2ca826f0ade2d6c00d86211be5285e50b803e86770cec3ce4f338b2614b46c58f15803a37b20e7c335039e362a74fc56f0f39285e3df86a50a5a285a1b7c2ab1d3d0b0672d8ef505823c1c7e242c191d20b440e9891f0c7218c478a82c11d722524350836f12a13c561688fe09e0f3ed45f38940962b1de458a87729deb24bc4748f63123d3bce19b85991aa93b76550890e9d73166400d86ab0a02181c0a8814716a10b0616882c091b71cb446d4c0785fe2aec16e81a7180d2d3e3d98699169d3a966338a7c9d3f1a9c3b94e69855e070c6904aa5892e39a424c43b7876e2a924f6c52913d93a2e5f48e770fd639e603685509cef1bbc0d789b29cb703f44ad4c938efa324a178c67f05e12bc600d8e5a8c4b002431248038d2e2bc2364c6c917510e7e1cf88029cdb19f47b34e658a721692519c5bb146531ce3dc8a05164530ce33b8c32862b0c546394d6982ca35a20e7c7c5039d158e34085629cbb040473c4e5b8b1e3e7a312ceb9021113ee31284fa95af19c456b4b859de6046a3d7c3c31fe11b263d78b848d8f1b243634e4b805e3a9271cc1db1d3d36163418d8483bb18f40ee4e2987863fd2563c02f158d38562a58f829c1318e47834a73857e29ca5eec02b17b937861578fec91cb18f44724ca78636329a6ebc2d11ec9373e01e8e8a9a9313046a44db18aba37826cdc4111b61365612f8dce9a6f1fac3f4896903ba)) (q (ReplayFast.packedGroup 6 0x81654f82048293372c3df82ab0d4e2c641b784d7169234341af823119b904d6108828b0f7e1a9c445801f16060aac0a4832f026a08520a4c28b16060aac01c82110f7e1a9c445801f169e35840a4836f041e2d6612e899a969f0a2c58182110f7e1a9c445801f1b960aac3538b1906de135c6e98b4981f200c412f8f80963300e401e82831bd20d7c1ab820f01f2141a581c21105161efc353888b1b962c0c197879d16920f3463d813516312d2601d899b0c460ac452e4b0384220a2c3df86a71b962c0c1e6803f0b6e266c1588b9504a6097c1ab4b0384220a2c01d87bf0d4e266c1588a5d142b188c444c79d0adf15bc46a417198f602940aa81711a190166108828b0f7e1a6402c85f50bee22245a4803f160628546b0827b050227ac3b987151e2128565a780f913aa1c8456380310a5628544f54b4f86b20d7c6ec827713d52c0e2fb86990f7e0cec30d8b031ac22d3613d87789693222410880590bee17d414586990f7e22fc01f8b031ac209ec30b87789607372c58180f9135e141c71d4b038b6e3432444c28b042201643df869911161a3e2ee8f6a88d31bfc573405985161a6410887bf08d2016401e83cd0b6e266c3908b95049b09347f9405984220a2c234868f160601642d985b713362a145a7405980b21a646e587bf007e0cec44480f90e4226bc283886f06ae188c641405980421a646e587bf0b2e22fc44480f900b22d644d780d90a0e21bc1ab8d61079a09ec31487789607084434c87bf1116007c01f82ab13d616dc15586990e4200c41b781c31bd2083a347c68f0dfe3db451744698d32084407f888885170a2c2344a958b2a23a2234c46901f9296e1528ffe922f0cdc0be8bb6823f047c1fe46c78f860cdc772453184563464369428b851611a62ee8468889b1ed454842a397262282145c2110b6a1134151844d04221b1c2da85b31336296c0108531122e0a2a52dc3350d420abc0e1811b003e085248bc32b1c822a52145c95d05163d0c3d08a4f1c2a245a145c95105162352226c6c7042216d452d85b31d7e11341e283c3007e33d43958b2e889b266c4438b4908992a7615f8e3494b7084436384a70b6e266c68c822b133e3e9c2d590048d8f08442da8b0314b62a742d9899b04562d346b083cd133e2ab43638bae969b345c6e98d950b561b4a52dc2110b6a2c0c5a68a5a969f071c2414b4d84222d341e68d3b1ea92d36253821118f6345c70388cf001e2d3407c8d190a0e32fa467c4b7133636547d3444d801e12dc2d9844d175e21ec467846c965f24bc4878e6712912c0e10885b5007603fc2d785b31336374c26681450b3a2a8c4ae8fa1155b267c1158d9506b92a8e330825d0cb52a765e48e591291290e51280ff18f62d340074a25807200ec5e049ab9a0e266a4c7c95713131bac4a448df95b22522460c303155908463c28210913703e4442d00906b909f63bd877104fa0ada39fc91d128e24342138f2a89eb14ec2ab8029109a10b226dc7210cb5134e24b849509a614ca246c81f036509e6350832f04f10bfe17f830711450ebe17f8a58824b252449f8957121e236c4a8408d824a02321a8c5c113161c6c5c5425f84be0eba146c4db08990846016892e828f28a41ab402d923e08440a3802c84b318c433a8e268443088446a4211923e14dc12c8211005a252446a88e304db292c77988a084b300b412c891f028f0cac3c4826d028d0966108828d04b20a8e4a58f7e84b3247c0168789028e084429b88d51766096419b8f9284b31edc512898b04b20e441298dfb04ba0fd41fe83c5078602a46d2803f0b322d6c3ce8f451e4a12344b6428d842200b45f3891f12ba23547ca8bb311363ae472b82a28423247c0168789028e0844195826d87162a741734211805a08447da891f12ba1a647224211805a3ed47c7891f005a1e240a384a71d7e345c10883b111aa22f415f8c16842308443508e44842300b47da895c805b00b4497407b85961f62016c02d0422406c03d8789028e09b41cb80090b82262c0dd80c680f700b4108901b0f12051c1368397005a01ec0808dfb0ae2340c1278b350f6101ee3c4814704da0e5c016821100f6247c14680f9018e072c12e87b10f1e2a74442428d8ae20d74017802b1452120a03dc789028e0e5c5818f2c805b1e240a3826d00f600b404ec23301a63c4c39e803f01fe0d744d58dd8805b1e240a3826d00f6034c460802d02020a3401d809d06a20174541891e851b04041e6803f06b2365414643518202016c5e58e5c813b01dc04e805a805b1e240a3826d00f6034c0078c790059034e39f82311e2500b625b826d00f61e240a3802d0076034c2ee8b831bb21364551887a8337059c450402d807e0f345b0802d1c0d01ee1088789028e09b403d823306a236b40cd84f503ce0a14143898889eb365479643518f12051c136821100f60d440db81bb18be290a1a8c23300120e5c6f28f2f06ba03e438680c7133e290a03dc789028e09b4597835109ea0b94175833113aa0d741ac822b04620f345a7803b001e1d1403d898f006113d66ec8393095e2d3c007810118be16bc46f860286a31e240a38351039628a412e825b09e90d463c48147065e07045a7800f18be3d6c1a888df0c0e180c5c184af1bb10d460808c7b0b5e0d442578f5c969f317c25b8dc7146a36ec7284b2f872e) (ReplayFast.packedGroup 6 0x266c3ce866f02021b5c4cf894a81fb0f0c3e185930c3a39bc1e183c507c2148401f405b842201643e1805500b617d42fb803f01fa043c3c987af0b663afa087c7c30b263d8c08d8f1481fb149c30f8ebf14b6226c018405b80b2084402a86c901fa043c38f85d518f616cc75f8dd306ae03fc07c8b570062122c7e8800f00b600fa087c211039e0162080c7a10f2103f6108805900aa02762c987c30d3e3d8c2d98ebf1ba605241ab80f9086a21bc0188f31197d016610880550b2601643df86a50a5a027407e85f7028a18ba04ec21100aa0164352809d0d4a05e42fa85f7026a285a07ecd61169a0f3204ec1b10b66269202cc059021e02744b88211089a040407e85b31bb21ca4015888706dd02760878059042205c404e814682e3043c02c821100aa164c34f85b502e208141168527087e12640dc801c845b37644ba8724840b197432d81bf038e10fc55241b9842216cc3b34171894e381a087c059042201542c986ab065e1e7439187b5021e05c40dc895c82e303f40b8828904f60a14140820d0daa0704257872882e30f3407f8aad1335043e02c821100aa1c8c1978171021e06e64ab894912a219c4370410f821e08420b8c5930d560cbc3ce87b512b9043e2d98e0681a70ec4087405980b20ec4069812191f623546af88bc81a7084402a80590762034c087c92f05462352080cd3b01fb267c4cd40d38b26006c19c8c9f079a00f4069405980b208442da891f11f6257446a88a106f22a72069c5930d56006c44583391bda18b46f940a792922354046cab31179016e2908461096224aa02cc05900aa08442da8f9104221aac00d84fb1115016610880550b261a7c02c805b003a0cec046803d0c4e37b2046c05b00b208442da80550d3e02340f3810f007e17d463d80fc811b08442da80d280b7016410880550d3e048401c80a702e2040402d808d110905c601c803d02e2003c0f181b90f9105c621a8aa31335048602a821100b216d434f80d3021e00fc2fa8c7b024208140dc898302e219845a9843f1e1a00c2102cb0f024105c64c1825e824308144b6410f8b6a17dc07f817081a7034c087803e81a717dc5214059842216d402a869f00b2048406981011355034e12c822d06ae0d7c06980f904be197212ccc29040b10d400741218d3e16d410281e7007e17d463d80fd0b6a129c01f8d170bea12d44678d9518f61d02087c4b50b6e14c44cd40fd821e04840a48435087e196407e800e829338ec33041219c761972087c10f0cc2196c4c18506821f10d421f800f01a6197407ecf0d0e49034e43785670a0d016634f82110b26006c44583390f6a016401c8df30c4231ec0548f4480b30aec0f481b916a636bc10a405584221e241458055058203f454488d50bba04842ca8f3880ab0844145805501a62e9c1c5832b05ce043c0a4801f13aa0d7451486a700b1052608d86c70d4e0082087cd5b174d034e02a828b0422043c1e283c3029208443df8699007e034c09a8b94821f0a2c108805504b2043c0a4c14905060a9e5108e9912090a0e4978e53121d043e15682110f7e1a6408789eb05063f9212cc28b00aa09643958b2f04221efc34c811b003e0164452874701a627ac5ca8ebf16ca1c8212cc28b0422372c02a810f029200840e782591fee31ec0528b41007e0a9c66e82ab0b663f92153c5251f5e266a12ccb850bee245a0e7c5b31dad05263df86a7039e222c00f410f84221efc34c811b003e0164087852b1d7e04d471d8c14826b1c544cd410f8ef2034e159899a80b31efc19a862b1b1501561088055021e0164141828906ae02762d98dd880b308441458059021e02742958dd904b1027614582111b9601540878059026a1efc04e80d3190633740a44259923e243c4a48489066209620a4c2811b2a37ec5ac80c6813b08440a38dd90a5602720a3c35906ae03e40808a29018d02763df899b04460a9c3bb8d9506ad015609a8059051608446e58ff70292043c17f8055079a31ec2d985b71bb2051c24140558eb2015401d846d0e8e02742d9887b1bb2003c443899a85ff08441458059026a043c7fb814905fe14ac292803f1bb203fc1ae85b7133628a41158a85018d0bfe6e587bf05fe0d4c1e68c7b049a1ddc2d985b713360dbe12e848286a71efc01d8205028a18bc2d985b71336165c3cd8a85090606ec7fd42ff813a16cc5fb8dd90eee3db415b8887001d043e108828b1b96016409a873f11f6252446a88bd06f20bfc08742ab96ee1344006803f08d60d4a102c0ff1355052609a828b04221efc0a48205079a00ec07f82ab0e8e289404e800f0b66266c6ec888685573b842958dd906ba39cc129899a840b084414587bf029222fc09a80591b9631ec12682ab040a00fc5ca873d19ba266c0448ac68557135c3b98dd91c0e1c9c66e825d018d052609a828b0422372c3df82ab067605241e6803b01fe16bc4cd86231dc229743a386cb04ae0d72155c28b04221efc2cb888882930524126c24d056d05260a48205007e2e544cd8d9512e9081601d8a430e8d052677084d70a4a23346e94135851608443df86a71116007c09a85f50bee00fc1558149065e1e74109861b050e1de20a4c28b0422372c3df86a7111604d42ee85f50bee00fc00f805902920ec46b0836f0dae0814476891d12de2312102c89f198a08144758aa711e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37cc0ab817d017e286c1f5c35f11ae0d7c1f583ed11ce2b1449648e79b06113c5498b3d0c2915de06480c5011e0ccc00d8173172201fc2bb844f123e360c4974577829e0fbc2bb8e6111bf10c446d4577829e0fbc351857711b7135424848d792222b2c48948cf8ae615422bbc00d145915ce29c853712410d7e49d835f1279135e2938a2d092107f60db83a11e39032606283330036032401d80a102e623cc70f81fd001a393a0fec0c5066603240b98b9100fe028400d803b1bda07340e084d50061032606480c50666006c041807700fe02fc26b8e6103fa125423180a889af00340db8995142200fc05484651c9907f67308431136200c415781fc87df26c463e803087db24cc49d8acb12510fae498893915962492062c333018a0fac176836107423f221f5c1c5033a03141998a1b07d61aa406443eb92ba237c4ab41fd83fa07a410941fd807a00e4154821313ca0fca06bc9b11de200c2064c01b06660b9c064821307d60fb45ad84d71721032606b833305d207f40db82e7193a006c0be817307de2d6c06480dd09af161c3c340c9803603240f4803d050e135c269857708de002c05440d78666006c46b80d7172215cc3c34505863a0b1471e44f989f2141431748a58d3e227e2c68baa81c3021419885911d52038244dc77d183d20ae3048be11551205e29c89368c3f0e843db87b08ad71ed43d885c9160d159e197856e87c31e0416582c90ad6187c5e1402d92ae23ec0b38609061200b44ad87cf0cf236442b3891f00d60f8446a8e8f12a1159e3cf8566805b18242b085bb00591e6e5f08a96846b346433181c7037e08d4267803082d703042bc412592b6255c092816b0f36216c4ae479b8ace04940b586790f36254449f891f0caa018c31c8de30cd20f8445e81d1125e27242ff85fd055200fa3cdc5dd07a2254449f891f1ee2235415f86550c7219a430c860d0c1e143c316879b1d66292a3cdc2bf0c5a32ac036811105b91cb65d188a08c5b04bc09682f68acf16ec4ae412592b625740b585b512ae25242dd83d112be25044a8893f024a247c32a8de30db211c433383e1151e274c2878ad71eb21d4c2108241053a2cb422f445d91d20f961638bfc82d7256c4ab83e512ba19e42b385f70bea17cc304859f12a223ec49786390caa199c2d8816b123e0d0c364845c8acf17743e785bb07be32044a88ae30e5a2c5c31c8c23123e23ec49f85610cce30c45a5856687cb256c4ab895d1ab216ec4af83e50ac225042ee891f12a223ec4a4893f1eae195446d866713a610a4210850f08be1b246188ee287cb247c4a8893f07c224ba131c32d07c905ae2ee891f1b1a254447d88e918f224bc01f830b058e2a5c54382631a7a0bdc04b80990c8218fc31687d9102e1fe40b5872f0f36384c415488d923e3d444a448878612227243dc705176a1dca415c82b0fd21c9c16587d2905734fc3a8882189922a4a3bccc470ef11fde0e189ae8ef319e418587788f931b9c37487ec8f5f229c192888c8f3737fc59087508ef331bc6c785370fda1de46e1877f08b60bba285c6790a15117631c866908b6117429b87831b8620ac42c8fe88f23365429a47798a6e2a1c31d863d0e4e00cc51543058a6e0c147588caf17d2179430f87f68a5f1a6c29740c79616031a3bac7150ee91d9e48c8ac512291d665c3854e8d1b1cd4346474198fe239a1d6c19d07591cfe690873d832a07a2394c7ed0c7e3332393c7ed0fd21f64316809719c51c960e2865e8dc3093c11b46d5838a187619682e48bcb11742f243e18e5a14dc31c89c10eba2614500861f03c2268c4b48a991042187436c8a8f1d160f82364c2990dbe1d4a363c7530ea234fc6dc468d83c23832343c731181919660ce81f48c5b1fd43e980971b3117962f28cb88c57109c5458553033a189e02e8d748507108c3fb42818502254c4a1868b12110a06141828112150a0e34282828c4721f439d4621971a26ba177c56b05de19aa30fc5e71a8d18762f387e1109a3424549436586ca1faa30dc29b1e4d16563838ba51831159e29d8c3d189221442b38cd108bd159e28b8c2b048a1fa2067c3f9019e0fd2283cda507f1134600d8db28963094c3ba44a78e422b7a249cd951d45122e6eb896111a112263518ecc89070ccc5d0446d82ba2f62235c4c50c191136357801d09250f8639689850ea60904741436f838e314a1afcac512710d4e28b8245094618c47878c4f0cce099c3f484550fe90cd60e889e685ff19e433f890885830abc5c742bb8562070410a41bd837a1972155c6730cfe2412151c08305d90a2e1968ea085071a4448242818d0e251212fc07d040909660b98afa845b1a2c34688a8840b3e5c1c9824f06b9073e0d88df2837333f426941b18246060a0bcc0790abd05c66ca825d13f505261978fba828f307c22b877d14c104d626a853281ab035400e410f84561c143674101844e0d7207ec8fb184e22f204ec6ab0672392202dc7bf0d4e222a02ac78500a901664ab8afd12910156108878900aa01641608a8911aa1f0c195861d1529016610880550b26016402d8d551de61a94296832b1e6617d473583e10139016e10880590f8601542c98f6300b62e9c1c5832b1c523b6c30e83fd05ce28a40be89d506b9016e10880590f8616d402a85931ec6016c1e283c301fa00fc2fa852107c2) (ReplayFast.packedGroup 6 0x6e604480851a1610cc2308b2503720b947a9825d003a1ec43c58494837310cc1978dd1092a1e5c5be89708113342c03b82e705d616ec2af8dd1164a173c2198e4b03761e5c00781b90076041c7b44077872e237c3da87b70f660224004800b0f1a23cc03b807d0f0a0b9c6ce8dd10f2e1e64017855f04be111c07d81b9018f00f41e6407791be23c43db87b500ee1e1406383ec8f1b23c4044800b0012237c3d987b70f6a01dc1cb8ceb122600743c28871110a0d6449087070f161e341e6865b007606e4517487191be0e5c044805710e124861cb8571005600bc2e943ed97c20fb2489c089072e2ae40e38b2491e70224004839713be015c5638d9c91db14fc2d140c797c20fbc7f3408991be01dc1cb87ab11e2368c0448b25049e2cd2044c0c7032e093c044812710e10226044803105ce367426c87970cb5237e47688df11e316ec02a48ed872e1ec426e888f0012239c5be80311a06015c72548e78056367a46fc3970f6213744478da304a62c9401880c7024e065c6ce4077872e0cc468282e505ce015403f807711ae093c01888df09ba1ec246fc39706620b9c03f8d0500aa01dc46b82e5032e093c3db88df007208dc386800f006200ec3d984ad1585237e0828885079a0d6246bc3971d823792467c50109a5223e1cb87b113861c6c38e811d161606fc2b8487991fe2a5c44747c18dce1e823b7c2df05b6044c1258d4a8e831c1c65942f183b60c3c34086690efe0be417a81390c7619b444082f1012a025c5e187d31992300a0e6ca6703990ede15a86a9166503ae07583b68e7f00ac1158e9a8e7b1eec5cd43398e163a1a10ac59100362d6c19c81cf007600e46f6876f1d0a1cf410a472d80d2154237cc3a10e22354a2cec4d905d62c2c2ae85d282ff1e1408d817d170a245c01d859c824737b401d85010c5e048c0bf463f864a1cb2303c05d0106154448f45778f86164c7b1419f9b2a04a40cf45739b2a04a4331819f89b210447df8030832b1f042c883370f0a3bcc3ce8d8b125e243c34c88bd08ae3c044a440038a721e943d0854f0496044c26487e90fbe00a4403884d10f215cc001806f05aa06540cf87828007000c0238e028ae714e42a784c9084e106437c819500de011c02287830d7239920cac54f0992319c0ca87d28acb000c0228e6519aa13ae27584a482a3054406f451f91d20b1c28f436586ce0d9228fcd8d11f624bc5de88a089070d741ab814b1ac10fbe1f78573122111565e3895c88932434213894687df15cc59b43ed9126248c54d88ee87d731c45ef43cf83b611541afc7330cd905e62c8817886ab1bb470542a9923e14e402a8936847f114c22a896a83fb26cc3a98e19048207b476f41cd8f620e64591419f9a4a18fc37c419599e20b0c61a86f8819f3654768409d813a161c2cc8786818b19cc4a4409f8666006c39f8212813b027c00d833301ba01dc062848302e606540fe819f013a055c041805d0aee2874154823f013e120c00d833301ba01dc50e857701060274062819502e607f40cf82a902ae01746f681cd11e607040188529019d0aa610880631caa37b20cfc19f0af10656062809f1daa006c199809f01ba020c2bb8a1d055208440318195055e00c428f84d90931065604f801b143a0ccc06e80830422018c03b8577042634840ca800f0382118477c80308553027404f848302ae006c19980dd00ee020c02e8a1d047e0aa414580ce85530ccc00d82b50a46084c6908497032a1184007423f8d461aa4067c3eb06be183c46789111226159457640c5813a027c2418157003628742ee80c50a021a8c354860f06bd031604f848302e6006c19980dd00ee287430381fd033e006c199809f090605cc0fe8a1d0aee031406741fd836e08fc01f40cf80360ccc04f80dd019301dc00740c58c0e00343c2860500c6073477c86bc813b031404f801b0666037403b80830aee07f4007848302e6118401f82a908c603244f2809d0f0d032604f848300360ccc06e8077010615dc0fe800f02e6118401f82a908c60e8406787b70f0d031600d8333013e037403b80830aee07f400783a111be0d54018409f8666006c06280c90d461aac03183ed0492027c2bb83ef074207f4007846314360b9405f81c1040200c41f98431079e112424844d789ba174a1f7c3ef09ae0f3e1f680a1013e03243558063018a15dc082833300360f3c1548285041637840db8031001e10c42568ca2879f00fc1e7846507160d7411582330062003c2188b9c89af0fbc06280c90d560fb435180a1013e1aa4199801b0e3e1d0426b84171e2d1d06062857707da092406486ab00c61a8c00d800d08c611242488431136200c40e08de11e4607a22bbc33300fe132e0bb8b9088933d7c20a84cb09e612f21f7c3ed0142027c06283330036112426b846309223bdc062833307de2e440bb80d687df0ccc03f80bf07dd135e00781b7047e00fc23284910a3e3eda224c3ed0142027c199801b089202fc0bb84d7007e035c218800f036e08fa26bc03d09ae003421881e91bc200c226bc965001d11261f6824901921a8c22484170d56018c35480c50666006c5c8805d00fe0fbc2188e610312247c26b87c707ee0e2c2a987410efa14e429d8935126629c464343ed818a0fb4041855f09b232721f6c0c90d56018c35486a3018a023c199801b0aee)) (q (ReplayFast.packedGroup 6 0x1a8444f43ef80ba35021d5c77d134d05e61fe817907ed0cde21a8f3c81ef03dc0074319957e1c1c4ae42e38d0222da153c127164a16ec03e824f11ad05fe3c0855082f309ec76d4151861e0bc471c8c1d01321df43bf82a1190a050e5b987f881c31e1419b817d122e05440bf40a981060cc401080e101521e1446984431a0a282c17440a989a60cc42c88ac1028605e477680a885230afc31883010cee2fc2142cd1b0507173c5be4265908e21343fd87f50fa600a413285e30a8e03a213fc32f01063dbc17182e884bf23c47d0825e84fb16c402a425f91e22572108c8fb127e22f4608890e83732c9438e8dc8828f0a140f3411f85220a0c6284119893e3af2053c11f0422029c35381190d4a00840a3878511a606e412b411f823e029c35286a702321e1451e891511fa22ac7858910828f051c3d98a3b0423047c05386a50d4e046448a88fd115618c460f8b42828f047c05386a7028e06e44558891118a2e2418c82bf05f21e14507414795c6051c12f8af2828f029c35286a7023222cc48288970f0a051c492411f84fa047c10880a70d4a09fc57182bf175239c4461427f84be2bcc13e411f814e08443d9811e8423029c352890f11e224dc1088b0d00ee029c353811904fd084647880a70d4e0464108878517c2372c12b411f86560e8408f87b084bf23c412f8a3d037223c405386a50d4e0a9c3c288ef115a21a446e42a78efa14fc4808c1f115d0a36497853f126d09f608c894884231e1405386a50d4e09f40dc894f04fa06e405386a7023209fc13e81b9014e1a9c10880a70d4e23c422b8631183a22bc57b88a284fb029c47886a507de3f3c3d980a70d4a23c41f786a70cde046413e8905118623fc45488eb057e0c0462b894284fb029c35281191f8223c44a9425791aa252447488fb110622f2108c8dd118e23bc44188ac83731ecc75d403b807600e43a34129902e247a053c12913c6049c38c8b25131604643808a311b2a1c5c36b878517c20fbc10880a711ce252c173893b0372003400e879508963022053c1290e322c944c5878502321b5c05383ef0232095a108c1290e322c944c5878507de046438089e30f66084413e82570f0a0a9c6c041b99296247c0dc8b1310f109f609487850232278c0938d950dae148c01680a711ce252c173800d003a1e542378494842336541468a2d090e00343ce88e70add04a63c287b30f620464108802f0b9216fc2e684d507de04a430f827d04af00b44a4859b123d04a63d9878517c204640948949123e3dac77988e2825304a413e883d075508463d987b1025200c458382570ef628543d98b710422174c2c68888842316ec10841198e221a643d9846080af0e5c6ba835d00ae046446b49ab82fa1f141fe49a58d3627da4d1c0630cb5267e21d866287472c8c1d18e7a92eb18f43c181910cd5165665285950b3925b62ce866290571f3c640446d8c1e11b430644d79f4e1cfc27f8d9a8793135c3d843a987520f223dbc7b7074220ac5be456b87da36542b5496b8f6a222a3b2c7b50ad61e3c1d4871a823f0e844f18765023e0b9a11ac88f0e0e270c4db812904691e3e3c787b092cb1c7464a494b86621daa49dc32f05cd20ae1958b788f37133c26c87408177162c3df8e9e80e702ec05e804300e5031e01d80c6811b02344a445378d9e13fc36944d38b220cc404180dc839f35c447d418580aa20aa044cad1126d00b6355808911aa24ec0c2891f0f0a163474f87b30f6e14dc016801b039e00ec09a402d830a247c2c686ab0112235474f87b70f661e14497893b127e228401684d28a6f02242b744d3927e244c49741858ace152c02a854b0f0a31e4355808911aa24ec5f0818511f61edc5ad8b1c81131aac1978785125e02245ad879d114216342c9827998f201543cd40898f0a1ed43d98279123e16343d6808884f31ed43c2854b04f208445f042798f6a24fc3db88fb00ee23a42d68785125e14dc00d827914c906162a583d10f0a24bc35588d51276252c5ad87b3159a166400d86ab1e8a2d440058185007611bc269494b949a235249dc7b50b263a7a0fec6711cee1bbc0fe483d8f0a01542e8807711aa20f402a86b507de252a0a5c35d06ae052c1e64135826a37b241ec91f00aa24dc497893b11f60d0c02a83ef127e2f8473c8c6715260afc3c18cd50b42101c2608b470c1a03bc270883c92873a944a18a8292a7109c77d494b857e30824a1c6d715b61d621e4c3c90f6124f649f88fb12ae145c57c493b80aa24dc49f893b015601542e8807716d124ee45080550ba21edc5ad8785127324bc568890e926b16f402a48c1857e230210fc21f12d124ce119835c926310cc247492d8cba196c0e389da925709740e54923878a0d5a490c3c5007d080610083fc86230c4445042d9864e2f5c4d882d892272b3c49b48f3911a3c8246fce331141229e75f83c507f121c636b86eb17522572413c6af026a12623ccc681114d1e5e0d380011b260b6c0898c008d731ae42d0421f904e04fc076821e8f271a8c4f7478f8b961c6a3c6c32b0f861e72299c70708c3196c26c8c7487db172c5be425f8f0a0fba0dccf65124902260448b25005e342c29981b905ca3d4c12e801d0f621e2c6f641b9964a00bc2998dd10f2637b2044c089164a01f40dc800f1e5e06ec172825f0f1e1ec212fc70f12e1) (ReplayFast.packedGroup 6 0xcc42cc88fb060e2524318895d11ba23a40e68f61123d07360418d050abe10f46ec419586620154755808314123412070c92f015223ec45e830703b6252404480bb127e0074450809502e2015428f80e112ae065429485231bb207341d882fa839b0d5c1ac8eab044623320cac6a500aa16346048ded092e10f401e80c70a063764126814b09623aaa070c095060e076c0704171925e2f841468fe681531e14044894901523bcc18f87b712ba3bcc1b640a9925e0cac4a488bd011202ec49f88a1061a02540ed80a90b1a35544ab80e180fa0f82054c279125d022645e890f01c222f404480a911aa05c4053895d039a06b40ca8e3f11f5073604480a911aa22f41808171014e257415f89490d32227c47d837912c628fa0b8c0bb011202a446a88bd060216443c2893f121e24bc4ab831f0d2a145c0b881db08ae0a444a48319039a2dac33141cd917a23ec14d86950cb105c618f80bb011202a446a88bd06021e14765895d127e243c4ab85170d2a0afc2c8892f1e520c6422b8b6b068902263c2890f017624fc49780550111035604188fe817722f406a890f02e202ec05480e191421e140e640bb81aa243c45e80e112ae05c434188d501761a6472f417182e203844ab87bf01aa095c46a87850676252434c8e9e8677238c48f42578f0a03844ab87bf01aa243c45e8683125e073422b88a1117e1a64537417181aa243c45e85830b2e073445041219baa1d1208dc6630876003a070c0d5121e046c4a481710f0a24bc22b8749063e0c6445e86950042076c0e688a10152307431d863d01c223ec137812107620eec1dc83cf0cda25a4395813f0d9a1b3c5ed8041045610444c640e18b1603820e6c92f113607320b8c78518f20354487817117c5073656a892e82e3035401085970f0a0384487892f08ae22f434a88fb183a1dfc18381db054226441dd83b906be1fe208dc64301aa1e14497890f117a1a5472940d5879603543df87b502e223544a4895d12ae1bac56c819d0f460d8459a40d581aa1a941e5811b11aa0c7c2b584e282370354352831f07960b4408d8171039a095a0b8c8bd12ae25246d5895c82370354352831f19960cea06ac59301aa1e3408d817111a90f2e2c9869f07963d2c48880d487971a7c45e87c30f7e23ec4ab831f053619f418c865d033a0c1c6914171914222f40b8827d06761a943df80bb1e96247c4dc8948867725741688f951e961f0c0ff427d814e073418f417185a205c44ae80a70f6a0c7c7a58ccb04ad05c613788e9117a0b440b88f4b129236ac4ab86a5017639aa0b8c7c303a5048e36786d309fe12e206ac27d0b261e1409180d50a42149c3ce8931063e09bc2b78dd91ba237543a28deb0d9a366c24a41238246365400e80d50a42149c2c9893106761e140b8849508de104c1e58aa306321e3c78c43cb801a3654473892b00620bac1298ddf0b8a1c7c43a848304dd05c66ca85270eca0f2c2ea831907da112c0b88c5e8ecb365400684350866239c4958ddf05d50f2e1e585c50eca28b21e5c5210a4e0f2c452831900aa260c2ec43cb8e3e317c1e584b910e9048e2c9893b0f3903562c9879d111218bc06a87851276048a444c5930f3a24f46e88593111124f62c985010b261e146f649318f7e164c352879d126224ee45f856e926314b43df86a50b2600743c28122924b0b6448bc02f1d252456497828d17c2291a18fcf8b12ba25444ab8827122a243c3c2831f125d2456016897092231e3446a48278caa255a0e6c7b50399111649e890e81a3034448888d481a3190c2a5888d082e1d241e8878906c223a42da898b0b7e1f3c5018e4b197a261c129805d06ba2a0c2d489d5125e111419680d10186134c41349118db218cc1bb897718ce25e2480c3a102f20b9247fc2e9038e338417348fd8ea21d5c120826b16c523c659283a7164a071c1758b25038e173c38d855d0cc523be0dc8b250b761eac0e3896c91d71bbc4bb47a79e6e257239ac7350f4d23760ed8b1091af1efc2c5879c8ad3118c49842738cd609cc33343478bbe1e94125853f0ad22c9c30787830b4604b402687e9068e3baa463c7c5056a231a469cb0919a5231e2968e7c918b334c749476182ea1f143b0852b114d176e16c8c9d024e176a3a3c773172a1d1a461c8151a9d22be1598e92915b0b2461a47e3856600c2328c60d0c1e131c531460b8e661d2c305886a876b1fa41aa81af0ca1012602483b4802b109c345877d0c9e29240d681af034e30f43f187e9098e155c240806b00290f4e1e9875e915718c43c18ad905a61e8a451c0610aa5227e2c88e2a819f033c14143e187c20be2239c75508e62af244bc1a70d1a33c2441c4f104d61fd2424c42d1092146a43cc5390b4616842b280ef0066129241ec2b50a5a1aa43bd88178e021c4438c8a308f67070c59147958d162eea38bc6ef06ea06bc67d89768007000c6a046c1858a019416f468d8efa1e04622461f9a3224b22f5c57d1755172636086c30e621cbc52943538ce60d4a0fec02703f9166e3388e8a842b3bcc10a42a18efe0a8207dc68513a501f6338868c801f01f400740f581ea003a045c0fb001d01d603a800e80f301e400740418082003a005c00b011504260058108820b002c08240a580160292004c0090209134e23285870af1121e29c8cc288c317ac04c8a9887ef))) (q (q (ReplayFast.packedGroup 6 0x5bc48f86910cb6198c0ce80fb117a004c5e9847f09da047a0b7c9490a9610bc32d8663002622f407dc203040103460688f7f01f603444ae89571efa257437589490de61bc436b890f11f6256c0b7891f0316275c4748063148a2354680865b117a105c21f854f1c0e1e041d88f868317247c4ae88fb126e04a43d2854f06d20df43f487ed1a8220444258d4f080610b20b7c95d0dd6252437986f10dae256c49f84410f2627bc33188bd0cde018c0ce8321053624dc3d2837d03ea182c0ec8cff0a1e2f642f1865081f7034447d895b12ae03ec4a4816f0dae1d8c46a818b0a6a198c7e483610b39062e49f869111f6071445e81cf12ba1bcc378860b127d05be0688f7e81f71074068c7cf12b6255c49f80a301a203ec487816f0c86062c48f888d1eb229ec7478936831724fc4ad80fb121e255c3e780a301a205bc34880cf12a21b645478211033a111446f416f91d223ec4a482351902254449b865502de18e4348853914f6199c55487830bc60b341678473052608fa0b7c8f1123d03ee06880a311d21f3c4ad8957127e11c40c580fb129208d44a888f1123e04a433c86390caa153c3c18667059a0b3c20086be81f7062c06888fb0f9e05bc48f80cf0c863d644a8895b12ae1a1449b8471127e03ec4a8863312ae1b6432a8bc513ba2b5c62789ad0d921d4c2018cf91c3209920b7c95b12ae1a1405188e9031624dc23880d105a223ec49f85390a9e10842a8819b03721dfc1678a71000e04fc4008855048605bc2ef85e1043e09cc4b442438bc62b9210fc45f09d213b42d041b9831624dc0cfc53915e5066e31b8dcc8317034405188e90f9e256c4ab893f10563a3c2dd894912a2247c34286d90c6619347ac819b02fe2ff407d819f031626120cfc53d0842001c42e819e81f7143c39780fa833f254431989570db2167c6a48bc4833715341f240d1814623a447d87cf12b6255c46a8f4712c22b8c068891f14a2066c1418a33163e25240dc85bb12b623ec49f8a5106c60b740d381af0d0a1ad462e8937033e1784318881b1196087a0cfc93700ba2bd4497857d0abe067c5928d950c1e2a6c1288157114202ec07284d08373243c3e7893f014623547a3895b12c22b8c068891f11d223ec4ab8a51033628cc1418b1f06c60b7402e81b90b76111455488a10afe2f820dcc55f033e111a0cdc95101461f3c46a8f4712b6258457180d1123e23a447d836312ae066c4a487d50c660b7420b878300ba16ec2af828d0afa15fc22288a0833707ac32185bb126e25441b186550cf23b0c2a385450d9227746bf87d0823320940d940d183d623a447d836312b6255c2a58a5105ba067403280d1129219e40cd811912a2195476186c9187a123208cc9c30a6632942b98118833725240ce863d0316261433489511e7e1cac2998ca512ce04663518a2e81a323ec474895b18b229444ab86850e2e2aba051c7cf01a2254454882850252247c4ad80a312ae25242a881b9033623ec08c804715e506e6142891f021601b45be839711a9066e47d82fd12c20c8c1cb82e7114201fc1e4411995220a1409489490d0a247c49f854f126e0d0c5f4855100ba04641b087b107920474499819b0e2e225c126419b86c20d0c3cf88d5070e35d44ef824312560ec41ed8f6f03350466094891f0aa201742a7811911aa0e5c6ba87b10792067436b811d12ee277c31b83b11d02347a08cc7170eb21e0416180fd9a3e153a051c0d112a21f3c1a188fb12b6255c1ef87071466270c2998235126e247c0948361073619bc46a8961097e133c26c854f18ce15443668741194a01b439586a3033a028c16d829905860932068c93f0f9e0d0c47d895b12ae03444a483df0372223c49b891f02522354633855100da153c07e82d506ea30e43c18641049a1f6c26088c281fb19e40dc891f07be04a447d888f12c2153c46a855100da319c49b834301fa0e6c25f8119049a190467741198d6a195436440fd87be06e449b88fb127e1ec41e486d70e3a047435a8359110a0d741d88237042e0f5c1ec818905260a640af81190b91034635a88fb12ae190c12b88d5072e0ea43d884dd0062097424982531bb6015c6f2835d05fa16ec1d887d513aa034419680fc84af0afc12b40d1868603445fc42578c660d0c3c182570a8e14f45fc893684af0c5c3ea86330d0a1e0c20286d912ee069c0d78d290fba001c4168835109a095c136837718ae059421583dd052635a212bcc370982095a136c6330fe21fb441687d90806312c12bc6c30e620872126c7df0fda20543ec84031a9d06a60d686930636093447582431a4a06a2126c7f10fda20ec3f3861b07090736306850f192e16820cac111022602f2070c8bd00ee23a446a895b063626ea05dc00d02450236293843f0931022660c87070282196c6cd843f086a00f46d3812280ef022403b88a500aa022403b88a5123e1a7c046865b082e04a42a7408d80ee0234054c319063d02360448077114a01dc053895d123e022434f87851c8a24ba03bc089011a16344a488bd00ee0a4446a408d8176252445e807711aa0224054895d014e255c1808f47011a23ec45e829b129219dc41c88d4811b029c4ab807711aa2524438808c81532b144ab891f00aa291447d812904d901de3c280a911f622f418381db011203840ca81cd00ee2c4447441cd851a) (ReplayFast.packedGroup 6 0x268420581a5032504c63cf854b026106e64cd85b30f8a0acc38a87730ef62e5431488d90ec23ffc01f41ab8d0222f20c6c1ff12b9002e4c5800b1545062e75585bd0fed062655f853483073aac2de8aa30e2a0e344d7843b037a093c808413192ba24fc56488e913f204c20b7c6a100c505760ae831902de256c18f89350e4105be0b78f7082bb05bc46a81830a6a070c755805502ba256a0c1c077117a0c6c4ad416f85fa060c0c481c7038a262c03b806318c205bc6ca88e083131e4417641838306256c39180768307049c3c48183038e00c426e84d91345060e17e879105c905be6308dd91b2a26c474e853482d30c3c45e415d85a23dc2051cb0714da0baa005c2b913161c740de85b50a6a0d444b2825b049e01dc46a8f47101e2544051800b06b9028e168895b05720d4445e831b1e8e262c1cc871d0a6a093c1ae85bb082e247c49f895b0a9e0ae41a888bd0aae01ac450806d00ba1e04168898b0e3a06f42e080ff201e10d448780a312ae289c0c1816881471a5c6098517155218543438dff0c5a32aa005d00f087601544ad853501f210e401881c711aa070c45e831b123e254420b819d0686002c4ab8f7d0dba25742da854f01461e041e8876e8017403c21d805512b614d407c84390062071c46a81c3117a0c6c48f8435001603fc20b815d1b96289c0c1855700d622840b4c33d011e359a0aed00f087601544ad88bd123e10d4487869712a203e421c80310476105c4ae86e71f7a2d2c35b88e4826325745b6895d00aa256c48f82d10f4a05647b8813082b30b540bf413180aa247c4ae89510f421ba437387e9148a23ec5e386d718ce18240988c3d0312056444283c301f2403c1ab8223006210e44d14159831205641d8887682b30d5c1a782368263153c3c184c90e5104a628785e10c190066318801881f7069c327401992b6255c34280b501a224fc4bb864b033a105c07d81310a12145c287890f003223544ad89570d0a034405a83a11f12190c09482e5064e1132094c44f031500664878417033a256c49f81ad034e22f40ac854b084232bc558855118ce04fc49781290fca00640b488a1003605720b4c1630319056645e890f082e1a1449f891f1a22167c0ac857d0abe2c942e6805d055e05a4450816306260c742f180bd00322b5c4f9416982de006c2278da882b3167c012893f125e2f8465d860f0856056456b8c2c8263256c4ab86850ea21d5c135802312ee06741e886150c1a058c0ac8dff114200dc4b48835053a34a40d188d507420ca417680830c0e312448f40fb92ae256c34289770c9603441e8893f01f6009c20f84c5189e11ac30a87571bfe04c41358cab0ff200dc41a829d03460c940f687d90596024417c40fb92b6255c342864b12ee067405a80d107a224fc0b481ad034e06bc45e88fd0fd21fb428b87e7003203ec48f8979187a35f20c6c31d017905762c38063093103ee28b890f0fda212c20b86850a9610ac200815d00ba03ec450816f055e2c920b7c33300360cd410540fb863a03ea0aec5bb126e2bb4497857d0abd03ee05e815d01f505a64ab895b0d0a25dc0ce864b0c8602d4068893f11aa0e840b4816f0802062e172832714dd05be2a5868502de0bf41938329117a22840d58d970fda0b2c048884b05f210ac0f68a7e82df06744f84169816a235406883a112ae256c4bb819d02d206ac4e688bc82d31a14325891f084223544bb819d0f3e0f4449f87e90fda1fc43f5883b0712370c3c1853d187a365c0c688bd11fa0c9c28787ff11d233041a540b5883a02d208fc7570bce220c1358eee81f72b5c5ec40b592ba255c4a48f7f1efa03ec05a86d713de018c22086630f26257408f857d1772175c01784cf02d206fc07b416991b237740e4411f926e257449f892f17c20a3459486f30db61bc41a3863b039903de2be8eed0abe2ee400e800f0062118c46d40b581f625244ae8f7f12ae1bcc37880d107a2256c49f891f016a19e408f80f700c624dc0948fc91a82178c2a781130fda1fac4258735037103de168891f0dae0f4432d865d1a02105c21f8435037e071c45e854f0aae18fc018877d0f0204a429d87a500ba042c07b8eb50fd23ee4538808f03a9047e4ad895d12921b5c33c893f123e11c437986db0de2235446c816f15922db445087e90fda047c4088857109618540b4874b00c606e432d8f210aae3ef421a805d0312403c097c0e51f7102d649f895712b63dfc48f80d112ba03ec37986f10c1a183c3a7874b02ae04bc46a818b11420c4c23687ed109606e42a785570f0202b405a8ce2837311c468484070802199a0c5c0d11efe25747be80fb12921b5c3e3809d0652062c20b86631f9605e20c5c91f1e42153c2ab85870252017406d83371db20392097c93f123e11c40b78b6d07a2183c5f68bef025e081a0b7c06b0aa22db427a4169923e24dc0948d410bc2353c2a784030949047e3ef8131191903ee4ad893f121e255c28b869101a21f1c7bf895d01f6105c240847b12921bcc36d86f10dae0f447e48aa90c2a13b409881110fd21fb43ef88570fea208c40e8169002602cc45e8557123e047c49b81dd08a606cc61d87d3094a14142d280ed0705047e329853481f7257437986f10dae24fc4ad890f0a2e1a444a4895d07a22aa430a815702621e941b081110fda1f7c425881d02d2)) (q (ReplayFast.packedGroup 6 0x8060418f6e83db020c2b641b7888606da0ecc00b12b1075e042891b006106de389865e805b06dc01641d192b63c3c4a441cf8dd21b9c3f441c9837e33a20dcc16502be29d43f4419f8f7628644e741438efe0c3c17882a1028505e665487d882a3057c04d4095812a0c3417d40cd8e4224b2060c22d142622ca031c45702a1006600c8948807b0ca40e780cd010e05f404e8789007a018c2d989b10392074466782e705ca030427d8178807b0ca40e780cd007a021e2c38086807b073c12480cd0372067c4d88329007a07b20cfc1cf019a06e4293895d0f12161c04e84d90f4a0d840e486af0eda075a0b9c2c7033d04960b980a101b503360e78125019a09242e84125824a073c06681d883db1dac01841d984920d3c5d141d1839e161c04e83290f120762092c1d102490766227846303ae0764031899483b303240eac0e501b507460e7809d0a521e240318587134a075c22784d9091d04960668789016903360e78587013a0ca43c483a103a2289c0928a1b019a02fc03181d50af20b942278d3103ad07562c38575119d04961948a1b039e1e2403f812507420ca42c382e5013a34c45148a2712021e244c587ab0376032423189810af2018c0608495082e3d62092ca2707421e7c19481251ff21c344c585a7054a3ba41f941d18742073c12481d103aa0e840e78587013a0ca43c48a1b05ca033405f81d908ca134c28084f70922195c35741d983aa0ca450d80bf07420b940b9809d039e161c3028579089e118c06481bf03af2f4453741d583aa027419487ab120107560e7824907420ca450d82e500fe174c26a84d9099e073c04e8789031607542278463019206fc53741d58b0e123c35781bf082a03220e8c7bb073e0f220e7c7890f0d073602e8a1a83930ca417282e7038e06fc0648ba30862118c2678414810f14b473f80871e0506e60be809d06521ef41d18900836b14b434d8d12831b322c0e18b2480f70b2403d418b8cde196c4af40f3846608ac04580f3095a00c20c4c039029506163548de683030ad40c041838d3a13f20c0c3331d0905c62be86a3175505be07a8030829328dc5b8411f8d3a27aa070c06b1445022660c8d3112ca1c1c32d814101122c9426640a993961cf2053c251164501de44081d713ce13bc22f405b9aee183a02ac1750c523adc7a6402d864e1ffa005c077001601542bb802d11f62574522800b00ee0154355859311aa0cbc3ce87bf0e4625244ab802d0c21015603b805b02de016c00580550f86029c0c6405580b6015403b86a10552243c00581811116160c5f140a780ee1a8400587b5014e14cc18f405b80aa22344a4891f121e01dc3c2892f0cea18c402d86a712ae2fac4ff874b1481016e4a4890f0cea01543c28c79125e002c03b80a900b625ac3d3895681532f3c4874055801601dc02a811f12ae02a407087b512ba1e143c5828d030625240a486eb02e223520c1c65b0cba110c0e18e9081c30154005858b00ee1e14070828d0f3a1a844a48631044205264a486310f0a0154146800b00ee1e0c16388e902923a4a08fc00b0b1601dc3df811e830303843ce40a980aa1e14146818111aa02a43188643001601dc3c182c711d209f40a48c5e830336fc054417180161ed4455895c8153252405480770d42002c07088d680ab16c4005c05502e20c7c4ab893f00ee1e14497800b12921a8418c83f70cb6243c20b8ae880171e1403b8181005a243c0058914830305c420e40558f0a01dc49f8055123e05c44ab892f17c206040c2890f005a25747228b9e830301dc3558edc82e3060402a81710302015449b80a7123e25743a480ab0005060649f800b030222844898c768303002c49b80770d4e1e144978be1042a2bbc48741718f0a05c20b7c72311a9057622b80950606386c530845112aa2cac5d841358d3a379a08fc6a70ace1e72087c44316e1034e3de8bfa810f0ab43e2817d13560fec6ca8c82807b00bc01585d88017002c4a4808712ae01dc02a80d30ce209fc46a85910b76257437585b11d5608ec4b788fb055e31dc47d893f12ae01dc0f58561007a243c28b811e807b1aac00d809f007a04d2069c087001601542dd895d0b623aac2dc807704be043c3c285db11b2034c76b411f8c1a047c3a8410f9292255c450893f12ba23ec3758077193623a40a48996810f01542de810f1d5616c405380770b1a362c47d893f12ba1a9c3c2892f042a228404a8309193623a40a488d514b20ec468680870abe10cc80781b51e1a074470d410f8016252431880771d56029c4ae890f0f0a19d449780e102ba295446c89511c2e043a0aec6a704fe007c15d40e18ace01da005c15d01c2002c4ae415d80c605bc03b41318e6e269a070c13101c2057402a831f1d560c640e1853482bb1e7c05a899b03860622070c9570f3e01dc05a899b149e2afc4a88535037a06740e3825b101e0382098c15d0e9206044ad813111aa2bac755891f157e281c29a865b117a067420b868103b607d43d2854f1c5a1df43c08c6b0cd219ac7c382f909de04e41e9418180ee062c02a413183fe0b440dc8131123e062c0c18f4682630b440ff81b9127e0f4415f879f0c86152c5648c6711d22db455f813108d2060401f812b078a290c2ee85a71ff218343078f6b0da624bc63c8f211a7e02ac10b85e5148e32e465d8bf317de) (ReplayFast.packedGroup 6 0x257a028c5a10b4a04dc028427388ee09ca097c45b025e1d7213ac1df16962c6c277873a84c3151c29c82bf1b42069c61d8833053e05940b38c0684130bbc30a41b181922d52097c2730e7503ce31a86370e4d036e0058ec5110e23da06cc0f30d9d01d603a8fb881171cec3f0887e8103153c2a880691a3d00964ae802512ae28f447d88a106320c2c06c894901b6235415f82fd01160174040825d05be364c16e89e3117a06741b083770b7624dc592830304c2254410b86330f06151c61d83170fda1b8c361408b92ba00944ab8a3912ba2284592823b0b7624dc6b18417004a255c06d88d5057e03644a48a3d11f60c641858dcb127e15842a5808b07fe10cc26b890f12a21e5431986e30f061e5c2a38c3b027e1fb40978c308117257445082291ac6105c2e785cd004a255c06d80d91b9603942238fb901162bc458040db81b225246e583191dda0e5c10085bb082e16745e8819d138903666e580d9072e23ba06cc319147a23ec18588d5057e09d4005871115be28f46e5857f1ac617342e7843b045203947dc808b0362036c06c833d04121882012c00b1142257418c8749063e235415f8f71004a25242e2893f01a202fc4a88275047a358c2dd890f087624dc3488aa90bc2178c1148c390caa01044d089dc84eb0174040871b0aba09d218fc00b143e171406840258016235418c86430e9222844ae85610686152c15f85c50b762c9449f80d1126e08ec1e880bf12a23d5c36c86331872105c4bb8d63034e017416e87830a8e30ec3e9813f106e211c0978385155200942154197832e1b8218ec2850f5a2c94115835a8637137426786d08633002c4ad43178942126c4bd43138e9206bc0d381ad15e614e461d85450a8e20cc3ed880711d223ec1b1829f05ba059c0b2807086070e641158260860337540a542fd862e34ca130c2b104c10bbe3f58df685db37e43f64043808e010a11ec57d193106e62c78c9880970b1c1d98a8106960d341ec83d7047a012c0dc42e189ca0aea0fdc77d0c8d04f60af813d07b1005e636805b002e0f540fd4007800e152216ac46b08550b3e16287d8859b19a4336863b08bd0b2e03e8304857717c415cc7ef10d90a76122829c855f0e2c17582e7064e072a154c6e91fad0a963748fb2833f0e840cf42a387421cf2150c30b01262a02114c5cf04510a6618b817f98ae01b40bf429382b6024c05b413d827204f2099c2e10aa503c61d98363057e315c5398b1105ba35fc1a68065026603c43c188130a761f620b7c1c11645047e15a811e81e71b34118822b01e600fc2548dcf02dd0a361e1892085070ad419383f485031bd43f5416d8c5a05b213fc1950f4909f61dd896884f7044c1c14279987a153a136c09905ee04f609e8a9884cb168424d826484d73c2406942658f421ae41a3425f8836192a073c0e70f5d09661dd862d07b1095e0ed8e04849f1bcc71687a2846f0c9462a4215857e338a106c7b31831079e1998b9683cb0ad47c6416b8ce637f46b589b28087010c17b4153807e14942fc87f2828f07940f38147050e2f6a0a6c4a51a9d04be40585e10bc625a404d8ce2824732e42058e6281df105c5364045808a043407741078822196a069c7f5039d02b630c8bc280a72fec3d58053074202b40698ecb147a02ec59288f1020e093c11281e90246007c6f0893f121e255c4508949003222f409085170c923142091c329054504864ad890f114222f40ed8802820f014c2e682d911e23b2c367872b12b6252455588bc80af2fec2dd8b2504563b4c02b83e3054e286a029c10701a63b2c51e895711aa22842dd893700a6048436b870700310486765895b121e28f44ab80d3127e145c0568b250b9a2aa40948615047608ac2f1816302421acc45e825f18a2252400c842506a61fac43541218476256c4ab8215033a070c2828949003218c46c486ed1a6d041e0698a3d017e02c649f890f125e2b4468840ad9d9628f4337825f0501014e765895b121e3dc43488ae301a628f449f890f126e23a446a8aa917c202fc45080ad00be0244076854700a502b649f890f0a2e18540b189371552178440d85e311aa041c4d080ad01620bd416f82dd090211fc1de819d048e105c6768ca5084a2522083c93f121e24dc554881b0bc6268417c40bf97f6034c2bf87ab020e2c942e685bb0f5a048405f8f46824308ac7d3873f024612cc090410797f615fc3d580d3020e0e4459285cd0b7602ec115812f00f203941ab83e707c6036a097c57f0866118c0928d6312fa05340b58490820f15fc12b88e8817f0ccc2dd80d317f63b2c2e78b250b9a02ec3d682af020e157403c8125025e00fc3028f55146a31f474680bf0af104be050825902a608dc2bc412588ce2ce2083c2af0666358c0928107025e10ec20886d302821ab40cc820c84af16ec06982650666006c12b870d0b9a02ec4be826b1ac6037421980e484d701e42318da884cb034c0e942578102095a12fc7071832196c221843b0b76048c1278b248453173459285bb0736189408040bb8b9a2c942dd82290175097618d8cd884af0ccc265425383d206648034237882608da128c27b162909263e981ce846f119c301422d8a7236fa111c78105dd088659f844305b108564e58f1e829b0534302418d8d46173c38d818c84230cb4778420b9cea3ee2101cf231f01)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc48788fb02ce0044068874912920afc17e86311aba33dc30780ab0bc625a441487eb0df6019c05d84fc819f1714058879f004a344400788d50016033a074c3db1aca1fa444187f504ce0742067c93f11f6059c30789490c660afc3c18547187224fc48788fb06322be428885e3057e2524345874302ce004405584fd1aba26840338dbd19da156205dc35104bd02c62e280b0814b1714068400f9d9e003a008c50d0bc2184a007c00f0402040404180cf0b8a344459285cf0b9a0cc40c3826e801f23c459281c10202033c3d580bb001e156c2ae805d0b8a03a419a8331014a118c0a080110ed212520a0c93f11f63a5c450410181d20404041858f040229e4478819d0abe105c0a041ef876237946c6410182020a820a0c95112920d2c78d410181d2171447881411a2203444a083350202363449f88fb12a222844748a9b058e178c2f087831872151c4d082f48203157468885cd04520a9c19e800f0d52118c1bc852308621052004c2270202062400441418b8a344449f88fb114200e454d410980721832074cb2504221c3c067823b11e217342e78d110b8a0cd419881090106061c0748eed03de050453c40e9927e243c47d8949125e23a401c853f168e0b1c61580e901e6302a0c3ced3045608140c480c7020a10bc1fa410985420844592870f0176003c1ff805d0b8a23c46888319066a13fa052c5c51a22109459285cf019e0cc4112818711e213dc05283c702120552112ceb7179a3a6c2598225007d0a8647881c11649084647885cd0b9e2c9468885c50542020c10885011dda111c1378f97074e0812280c50112a2252449788e90a7e0f92280c20501c624fc497803911d90a864788b250542070617581bb03810a8619a83191a2223c428082a111f5140602e83350632171468888f10452003c1ff84ff927e13f42d688fa89fb178c2f0890f11f62524450816715f202dc05e809108ee0d064d08b1a83830bac0e083408073177c497400d801a340c082803916ee0622150c9491142243c474895116221a2c16382a10c32115c0ef8b1718761fe227dceaf129113de38080bb019e1eb45928f4f067a0a9c1a043f59d6e3ab21d3c3f502090cd606d81fd01062c94108c3a7042107f60fe8fab0669010e02180708773178c4b4427d877209f214ac1db0d06307470481f703ea11dc14a8a630c2913d634e872489e70f4c1a289b105661c1402a83fc89c73b1c00744dd87521b4a26bc9e91696113c22987d300820ecc4b3841489ab1bdc0d7864c80f31a7403c44d38a6e102a117c199045d102e1158fa7051a102c80244d187960a32265cc370aad13165a584c50c761f62262cb4b0cd2199c0f0823e89832d2c11f866c83ab05f40ea828d068a0e3463e41d58796112c1a240ff8f421bc43798b6d0fd501e62478b0f00f2075206cc0ff1d6e0362143c28703090a7628b829d094512f62098b7e83cf0ad44f187bb03cd0e962c38b9083cf0e940f344bb871a3a4a25ccc3d0aa50a1e0c086a9056a0a1c04f418d831a1a8c5d58589016912de1468358896b1f64431448b8fa6122a258cd4107a912be1ab88e88957038c1ae411f8f8a047a186c3d307ae1f8c25541f980260c340fc44ab8f8a2e543bd828d0d8912a62968adc894f076419a8a450645043e56f869d056a043c32d41bf9dda10ec77684d9088a2c2c08e81bf00e90ac617382eb038a0cea083c69d020e03e432d84d90731041e34e834708220fdc08384bb1b0e00c427982b10ee9126e3d883f7073512461ac841d1d7d123e21d865a891b1fc4773448188221202245c6df0dba1fa2240c3f70061065e1ae8885032d0fd601c819703110f261fa83c9007d11ce3dd846f8f620fdc4e5446b8f5a2672234c45f08cf214442a813f03ba1f82138c63904e23c1222bc6390e6e271a228c5c7094d0c1e6608f8682871cac17840998132050a132c53f04c907f61858307066d03ce3be80f28247177c0914023804607f2182c2bf060901de33b8076889b0b0c3cb40518f020142111c77f0445036671080d8889700ac29844458b3e175a21fc59f0bb110d62cf85d28213167c08440098b3e0022082c59f020910c62cf84bc885f167c25c44258b3e180220fd00f126d10762dc8936882716f449b44118b8224da205c5ab126d101e2d4893681f303e449b40ff81fe24da202c4ab126d0fde2df893687eb17fc49b43e78bee24da1f0c5f5126d0f7e2f9893687af16dc49b43d58b6a24da1e9c5b3126d0f3e2d88936879712d449b43c98bfa24da1d9c4b7126d0ea6257893681e71dfc0794077800a01da1d1c75905b90e7e1a58a6e87331a743104309898a212211bc697046d0a4e184829287131a5c6284189924606221c2c7bd07450e0e33e83ce840b00bc10243798afa15a21b4c7bd10790d7e3518e6881af0c9c06b435b805e296a1a9c70b19290d4623882aa869f19cc18c434d9ee20c621a5cbd106310d1e2d78936868b266c49b407581ca01d2005c00b0915074600581d08683002c5cc412180160482068c00b01a102d600580b48033002c00c418b8016062a19fc00b1eb10cf60058ab68677002c1a04337801622e219ac00b11ed0cc600587ce865f002c19f432b80161f2a192c00b12150c8e00588d08643002c44e431f80161e1a18bc00b0d650c0e0058944853f002c35841378016) (ReplayFast.packedGroup 6 0x5fc3a1804100d330f43c182c51a3e154c16b8f1a809723ec1858951015a1584007891f129219cc5348023127e23ec06880cb0a7a05bc47480691502012c09d809b06ca202a034c951015a003c01180d111f624fc065816f11d21e042b0891f129219cc534863302ce069410088bd1c1208341b3816100d218541ee83d9022a07c40f98ce50692064c624420d8a7a14ec3f48d97109e30f44da80768403003c01188fb12a22524339893f02ce02b406880cb02de247c534874903d623a447d8d8d0c32012c0138365106105be3c089490c66008c49f800f123e23ec068874902de22840e0839f117a13b47c381db04fa07bc62482170346064a0e0c397065a3dbc172807f07ee1af20b7c34305a2158448f879f129219cc0b381a514d218640b7810d0fd607ac7c38ce7073d05be0b380690c2a0a4c170410d870e1232065c10d123e25444a486330f0619cc53485dd1af622b430c82c711d218ac48781c1114205bc2c3839f117a113c27688670af2298c2a7846b0c2a105c0658b3a838319cc0b38081034b1b9452f89b2815b003c48f89490ce6008c49f863318f224bc2f380ac833318cc33980ad8f06088c6bd88ad015905be196846a8283127c28d806f10122192022c551008a335209ec387027901065348040821b281424040eb8e0e1b3c366886f099a3292068c02301a103a61cb87b0816f126c208871a814f06b429c863317fa0b0c16287430c9e00dc68f40418e861fa201bc5391cf1008e011800f006e31cc1ea8041123e23541168948808331cc38087b91b96270c0538b1f00822c8a053c7b9014e0fb201bc00f006e03a2020c25b0a6e1b4c2b9842e806f372c011c319008236340758ae300463e1c45e4023806e008c05b810c81d700dc0118041021a03ac044410d8082003c074c3d500cf247c4a888e90a72306a020c06700823dcc6b081a480cf019c007891f12a2235415f8cdb07a9019e01b80670b02008c0748951117a209c79d40e9872e003c3518263038a0ac44ea89df06ba221406389e1108a066401f820f029e15e424284891a06197a05bc6a30419019e011803700ce0d3406d826303f9019e18c8023006e019c05b88fb01d203ae351826e81d323a40448c19075a235205bc02300ce1c1c35a8643006e11c4304800f0f3e0f5407588fb123e255c49788d50cf20afc62b826d1aba26f43fa885f10e6010439586c710421bf428c824480cf003c4a8891f12ae24bc32a86390cf22af430c8b4b07aa11846bd8bc2804b061c58b4023863223ec18588fb001e008c4a4891f0c6223a416380b70f05008e4a4863107aa003c48f813712ae00940e889a7169622f401186310a721e0c6bd82bf01022354450839702de1872012c949006e050409b800f12ae247c1ea856108e201f431885390c121e0c6bd82bf0592235401283bb00ce22f414d8257025a0f6a033c39702de35d4172805d065a0a4c45040258e6614e439a80e9004a04fc21085a3021a1552013c3db1c1e0f62012c7f5004a009c0334141801e255c4a483190d0a24bc48f863100fa05020d2ced3164505065438d7b0592088c5e1846107a900964b487f50fd60d542148b04801b18cc4bb4009872e2c8c1ea849300120034064802480cf217c03340eb872e2c8c1158300806f003c48f80eb006e050438384170cb60c5c69c8b228283003c44680eb123d040629c8cac81d7153c05bc53907a902c61f3803e80cf0d5403340a58a722fa2033c5191b721d5a020c73f164500de4a88037001e255c413890f0632247c348851311f61b24474830b058e2c4422b8b4b162e30f475987e906ce096201bc31912a2255c007803711aa23ec48f890f05321a441ea8539090e195436487ed157a2c5c2298186806f003c01b8041123d00de0078036809301ec3fc4041964612c40e38626806f22347ab40259fde2754681400f801e0c62008c73f1649003e47d80b1014a1c4456f8011020202c405287110e92003c2e2800b0a96344449f890f11d23d1c571867f06c607ac34e8b0f05ba123c020881b14a203ac0ce8c1912a22c5c13884570ff200dc40287d9106a01240d28d0e802302c4052871115be344408080a50e92003c005879f028224e448780250cfe059c0088067057e357402f80b70776024c1d740b78ff200dc31184c480bf017c04880b680cf34440a089390f3e009454d800f0016040468881411272243c3cf80250cfe178c31c816700220afc6ae881b162e1fd42a389a115f219ac2888477017a019c3f4837514be2aea0c3c2c3059d05062e2893e8203003c46a404982ca0122074c2b90bdd033e34282bf10361e0c2a38469068102ee0b28a0c816302c44a4800f15c6002c46a88e911f6171405d8318816302c400785c50f3e235447d800b01a224fc3a481010b9a00941cd8d11164a2a6c07480cf12a103a60b3857d063225242f185e10ce633dc3a180e9057e0a4413e8c39162e09841bb87ea8203003c2e280d1127e235405884710a9624bc688853f00720504080895082830c64576853f0e9225243198cf10f060b144de845b027e1f4c43088470c1a0b5428d86e309f504061428b250f5a168c11584aa819f08ac39f81891d6d02c600785c50162235418c88fb00162b8c47489490177034449f8a5106263442058c0b1001e17143cf8d1111aa002c01280cf0632)) (q (ReplayFast.packedGroup 6 0x252434288d500120afc1a6879f019e02ac038891f001622f40e981ad04ba1a2416d86c10d1a01b4075400b801225240678071123e002c4ab88d5057e0d3449f800101c623a462c800d121e0054165892e802b006c4748c5906660afc4ab8949127e161c00c8eb100fa1bb41aa87eb002a01745c880dd02ae023c103860f19ca185200ac9d11b26192425c400d8d0a00543c18be9001901c6688800b8156255c46a8009057e0d343cf800b117a074c0d6825d05b6044c038891f161a029436081a880e3002446a82bf001622f412e834d035a0b6c08980ab127e00042a580bf125e00e429f8c8f0f0633c403886351809002e35a89570d0a235400482bf069a24fc078891f0a723504032808b02520224005892e811302ac2b0859b011103c60008333001224fc05f892f00722b2c04789390b1e006c6b680de819f0024450894911aa0afc1a680cf123e00640358d2c819f344445088d500120d3449f8acf187e247c004893f057e255c4a480f108e218c40458129019d04ce383800109020fdc086413186be1202083c06b020e230208ac481038e1652086c40b0796112a083c19d1c8e3292079c70700021e4c02940f180a60002075c783001a06a2074c1a71569038e000841107ee1c34018822b09a5034600085cd05b10026000885b0002332c004400d884e2a341da80651a4900264a4895712a21b642e2891f0012235419f800d156212c2004c91f07aa0024065c53908b9002e2308037014a0afc3c188970c6a03cc0d782db05be1b041b587d90016204c42c85e9029902de29c8b808013172c0008ccb0f7a002407440ad827e022204dc0890117178c316860e8113202c4b4809b042901a63c1804d858a347c0994045903605e2020c97f03f60b7a011c5e10771003e1cb80e913c62c2c08e81968017319c29c854f084233c45fa800a8003008c000804d0082034400788fb123e235429c854f082e329465a819d0d361a7455d80eb06c20112011c0d1000201344fe81fd00821ad43a48023001e23ec48f893f117a14e42a78243082e329465a819d0cde1a6c0ed890f03ee07d423a8479051e19b4033860c809b01040688001001e1e7c034804d123e05cc4a44069869a1ad43a488fb123e252446a85391a820d3c15f806d00ca0e8c2a7897906ea10a45ff87e91a4a1932026c31911d201040008023001e0e5c02688fb123e24fc29c8a9b0aa2228402e8d751ede28a41ae8483023a0c6c21a404d81a200041cb80410d6a1d24011800f0f3e23ec48f893f129214e42f085e30616153c2a88993085201746ba82e700d2067470e8bff02d6384c0f7816714520cb445040458eb6270a020c00f01a200040228041009a008c47481d30d3a30640e18480809b08d4044869b177e0ea4266836f00990116022831880830fdc00080d10e0203641cd804080cf13c4045404d882200c2022c0010d6a03443a48023001e1e7c47d891f127e25241a7830b0c6201146c688e902d60fac43481df015a03c40268be900cd02b60b2836707b1019e76f8bff1c3901363188c3d1a4e21cc70e864f08521bea022c63106160d3c35a87490f3e011446a82bf02fe3ac46bd88970f06013453e8c4917fe131c13e89bf0c19013618582bf05ea077c4c882f71aba0c14758817f0c6235ec3c18a7d189200545ff8e1110160c540a8404b8f0235cc03d40458e0203641cb804186ba10441fb8c5a8003000418c400b8a720112000c001001e019c4a8800b0002034438886430046003c47d891f127e14e418588ad0a9e154431c8b17082e01746bd82bf11aa0e5c27a8d75032e047445e819d01c610d42d284bf0942127c14a8bf28003254431c80410016034401188fb127e0c2c02588d502fe0c7c00080f111d100062b0830b057e357402680ad117a1a046b38f87181e269c1dd87370ff231a44068a9b0002026a056c0b70e22041c1e484070f5a2212026c5dd009a22f43408d67134e04ec27882ba809b1c44083404b81a2002c388841107ee00c40e38c6301450106007891e80170c64007891f004625244a8863311f603440258539161a02943c1854f0aa21084026800b11aa05fc020404d808e24fc47d82430a721d24168804d18622a6c2d081410c1901360238949127e23ec3a480390bc219cc185805d121e01a4619804d117a055c0b388a1065a0e92034c1650226016c1ee83d910be09a43fa404d8c66185417786e514be1932025c00f123e008c49f894912a223ec0258c31009a002c46a80418ce601043a18633112e01a2026c04d00ef0c2c47d404d801e247c47d8023127e012c618894912a203443398a69009a01dc47483e51b1a0fac0b581df14d501de2b0891f129219cc53482d1186218cc3a4879f068601dc22b8a490c561b941068387021a09c453140778686158448f89490ce629a461886330e9202b40af81671142070445e88671c121fa43fa87fb109e1cdc03b8667043a13a44d440ad8686247c4a4867314d20b4461886330f3e184c0d2810d02620bba026c00f123e252433988fb004624fc618863318f224bc3c18a99009a02b447481990336057c0d280fc815b008c007891f1972116c54c804d127e17944a4867314d20b4447d8c310f3e0d0c05688a1038222f4433813d186502b60078a9f123d012e4a48673001e247c4a8863311f6012c00588d5112e) (ReplayFast.packedGroup 6 0xcc1d8828d05ea081c26f81df009e1cec5b387d8806719cc1e8803307820bd40ef8c3b00d100ce35a88530c621d2409580331d6e1cec5ed86671696102422f8c3b097a135a034c00f0921014e0078359110a0a341e483cb068d0056006836d001a08e400583cf11aa01b4029800d001618c43398ac911d201c457b892f0af601a44878a7700fa135400a407d91420afc1c040158c621d2430487ed00fa33c43c182c5030e005420d8453093a103203ec78101d230ea038c7c509760792036cc2f001901a676488c680a72354029800d001607fc45e81ad15b2255c6488bd11aa22b244748cf307a21f145b687eb10620134663890f08ea0e7a032c29f00371f1475b87710ee6149400d4053801a014c46a405798d6359c15f81db1322269c09c82db03ea38b439b875e80a72f1c4a08d2914aa22d2026ce930b861c14159804d00aa229c75b404d8a5a2312022c6cf10f61dcc13b82b680830b4c4ec87828077004c0ca400982f6002200dc2ad007d006629c80448017247c00c88d5069a252409b800b001900661a6801b00020064253401b8002006448f801b064a076419183030cea2c4c4c9853b009a00ea00dc019123e00040ec83230606010419b86a9056a014c190801b03020ccc04f8d21045e078c7ba819d1d4e26ec257405380d6292c01dc00103b21e941bf8b6d0606364c01d40418c6232840d68677188a1e0416182c516da03f2005ccf300161dfc0204019869a247c4a488d5001a33cc00c80410ce6002a00cc77f0f0219cc00c40418efa18dc31a8be90081013637b86f5112e25fa01dc53d1a3e155a00cc8970f0633cc5b6804c802b00a43f488650fa6147420d845308f500462a0854300521fa442687d3085603ea007c0f916fe0362006c00112b9002e44b8cf316da1ea43f48c3d00d100261c7800c800300040048a3d0015002618c80010012005437c8001002a002400782a30022252448f80cb12a1003e00082a30f76003a00ac3190002002451e8009002a014c00087bb0e22006401d8010802b00240008a3d001200441a6800900ae1ad400a87490f3e252446a88bd123e0afc01b80a515663ac45ff4057802a2f444a4895111aa22f4053891e80a700043dd801513861e6c4e5403b92a22b8c68a401996ba0002008c0010f76004200ac00100161eec15a8053002a1c4434e85331b8a006402b82870075015e00087bb0e22052200cc0010f761a742998711003204d2029c19f000100560058001147a002c00087bb002a079c0298941050e0c644a4890f123e2234155895111aa1d0c77f4053802a002c02b80531292243c586891e80a700040f38472802b0054005805300ae00ec36b89e302160c6446a8949123e19cc752403b80020ad435487bb13da272c0c2874700760a24283405780020ad435487bb13da02a2029c8d5123e223457f88a0802b00040058053147a0052029c00102fa0ccc1c24015801600041b4801507a9006600082b50f76205c3a38dc5051214ac4e586c4802b235448f888d02022282008c46f0e321202006c28d07f1002e18c80098012255c00688bd0022000400583a1002a39b408a8950802b003445e830f002a00244ab8693123e0044321800b127e000429c8d410a9e105c0ed8e6d12a23cfc652865b033a0c5c0fb81f5007a0a5c450872d015e018405982f91a8a185416485150499005600888f1001500464ab89490d0a002c004800d117a0c3c008891f002a006431881db1bc61d341fb81f5033a192405140158012004448f8949001a22f41878957001624fc0008b0d0a723504052890f0a9e04a401e842111421cb4030801900fa30cc37785e308d900466888949001a22f418789570d0a002c000839f0c6239b40ed8de312a21ccc029805708e200f447488a1058e158c5ef8d451036117c1df809108cd0036005800d00020c9c1d08f53090100360058001064e003448f81cd1a810036068800b92ae00344a887cd002a0044006895100162354004893f12ae00041e881eb00ca247c41386790c322d2c0368131121d01b628b84a30a260a74122882f16c630f473c40659a22005600880ab001a254446a834d0016190c004895700ca00543e64065857e24fc48f85391a82019461c88ad0f0604fc091812901350056006895111aa0afc1a6800b001224fc4ab818d121e1a444138b170c322af45a58d350a8e18b411f4011801a25444ab87cd001224fc46a88a1001a002c321895703d6004448f8a9d00d6230412388270cf22d2c26581b3103e209461e8e790fe1004668888a1001a25444ab87cd001224fc46a8c3f123e0afc00689511872002c4ab818d121e1a4428b8d2b104e2c5c2858b4b0a8e122a006c00b0012000438380151e8e04cc006891f0a72153c20b8ca50e8221bc2678537086a0a346da400d8012005445e8f47001a000405f8011028624ba00ac00d0156002c38388d5069a002449f800107a203cc48f801502621c1c099800901e624fc4ab890f090210445548d390bba13345178967068e3dcc71b4015857e255c01b85391a82153c03281290116105c32d818b0d46243c28b841915c2185405681dd19550036005870711aa002400088a1020e247c68880f31e8e0cbc1c88b250b9a08ac2258537051a10bc18e899f022e09541f9400b92ae2524004800b12a21b6400c400b92ae))) (q (q (ReplayFast.packedGroup 6 0x1a43048055123e23a431886730f420b1c5e386eb0dea255c6bd87830a72021c04c890f111a228454580a7013e22f2053c0070f8a2f1c19384f2814b015c3d2827b1a81027e0d18d85096a35e204cc0070f8a0ca42794087800e0f7c5e387c50b0214b4067862f010e0fc427940699292015448f809b11d218c43398a550e9231946a882c71fb600a43f480690f0621fc13a8c3c810f1b5c5e38eb70eed01560068099001a021c4748949158a255c4648007056a3a4c3d08c2f073a1b5c02a8fac810f0034043809997a223a44a488bd073e18c41638d5118ca32844d389910fd623e2043d01911d223ec04380c512921e941b88373013618c416387491aa2295403487830fda1fc461d887d04e9021e003841d05b1015e1688007800e015a035c34500d61344225406b868a017e1c68b7a800f001c18c404389d621e201ac1db05e21e0c399809905f1001e003800c8017321c2d180ed0fa5001e1a688d5063e01ac46c80070ac20d0c05683d10cf231bc6a68b6d001622f46b381db0fd60afc17a883f10a204e41e08841006a2d7c601866d013e0b32005cb6d1a9a31bc005864303d61fb415f881b00be22840218087123d010e25d804280bf0afc3f5867901420292021c54b03d6190c055805f07621fc43ef82bf104a201c17a804303be06cc4e8405f82fa0ccc63e8e92800f01ac1ef88d9068602b430483d10cf2353400388bd1ace076c15f8f8716da023c09c8841134e2204336863b089e31bc07f85790fd220642c287d302da017c4504007815a353433c806b11b2002c32181eb057e2db400380a7079e228448f88c118de03fc3f880a10231001e0038f8a815b001c4ab40a786660752052c7f10fda20940d985050fb102860ef8b4b05f2024c39a409f88ee1d52043cc67003101ae04d8007869a001a01fc69b0afa08f42208127093214a40514037924e241c03188b4804b004c05740098bbe0992003c31900ae0c7c46a80cb004a001c00483c5011a027c48f8c3f114100260528007004a032c004890f11aa1f1401f891f0a72292c450817d00d6054c01b8cc318ce153c45e899908320afc1b08c8905b500fe487867f0f8a15ec04384bb117a171c74980b90e420acc4a8803f0c7202b431488d2813f17ec0ba80a10fe60554295811d013d02360ba87c50b8622bc453403f8f8a05f44d5899907f200fc78184c2810f1f1434e80a68013033c34d87c501a2002400e808701a63afc1f4810280131604228869b0a5a1f1424b808d08ca027c01f82ad0011034e3e2847d02fa266478140d18b0211443e2811f056a0edc04f817b09f20022067c1750f8a14b42fd85810c5d02e62e387211d261f1475b8cd30a4a3ddc01f40a78af63a4c15985c70e42006c3bd8773172a1d1c05386291bd20a2400f83fb1c4a083c19740a79d26029c0de848f0ef62e54072861713ea15e2056c32f07f901ae3e2811f1d7e0792012c319019602b400380a5001a23540ff891f0c12034c4a880d10c7222f43408025125e31e470489c100d6243c55085ed02762b4a035c0d91639009634080d312a2247c3048749017e033c48788a100d6004c6538e0908ae038405c812d043625a43fc84531892009206cc7c508fa05f41f083e7068a0d6c01f40d38dfe0f4c086834481a3047c34e8ebf07ae1c8418640cf87be1f140be87f30a5614941a28ebf051a335a065c8d9001902d63e286ff016902fe05f83d70e4102fe3e280b589520acc1a240ad879e001a054c6810cfe22a200dc6ff0035022e0e787a0800f001c0528643123e003449f88d51592319c52288e911f62db404487a504960d840ac808b12a218e40e787c9162e1ff442b8c3d003214ec0ef82f51c3604e41e080350e72086452b408b8e921ad46e084c7099218342a785dd0a7201d60078347079612da003c319000e015e11c800c809f018c4874007863e23542b083d100ea152c0528749001a24fc45e86810152243c5b680ad12a218e422b8e091ace015c15f8c1d0342022c58b8453009e001a057c26b0f4102b6006868116da190c3a486b50f4223d46e08d67098e1324615808f071211ec2ee88a1089e15fc2bc40a98d3617aa03ac8d5001a07fc03a88d480f30a943e087ea80eb003418f80af014a02b415a869d00ea02a42218079003e24fc4a8890f16da19fc15f861908ae022c2098721161e02d45b8408b8f42022c06940b58876110c75f8413083e0d6401883e3058101e6199857f073205dc55f80788153029434e80a88167104c20e8030815337c405240a78afe02a203ac2b50d3a1bfc65a80a7161e123c22182531d7e0e6407a807506b2007c1f18212815f029418f869d0bd502b656488e881532ee426d40a78dfe043a052c00b0631000600081be81470004222409f800210fa04dc001016902260008f7e80fb0004224407180020caa036c00112390106000890c806700044a34015800222ea008c6f70501002e4a480010016005405a400b80020af400080150016003433986311fb6235449f8b6d1aa21fa4019892f0022115432687a3034e0102008c7f110fa1fa43f686730c621d242a586b500da00444ec815d089901b63c189c1025e061a019c2bf006601a65b981e103a100ce00086310ce63f6c5b68d510fe221f442187ed0fd22b2401984550f4100ce31886730f06158447487490d6a) (ReplayFast.packedGroup 6 0x13c3a480ab006a22f448780010092000c48f806d00c624ba024c001002a002c00b804f006a02a47d5890f11f622f40ed8063125e16141ef802b12a2382422b8559089e114c2bc808f05f60be41dd8048805700ac0034001800e00d44878017009e22f43a480ab00c624bc03480030002247a034c035121e00540058017009e02a47d588bd00c624bc0ed893f11f601a46c787a10f4a0d84125804512a21f0470484570f9215643f5865112d2114c673813b00f60bca022c071001e2b9c022830107921b2c1a3406d800e020c7768e9308862532034c0070dfe1c841ca80f900fe38046814035802e1d240558067013e00d400b80070d360f5c4d280ac806b005c00a800b00ce1d24055809f006900f634088b0806b001c0388263006a1bfc01e800f01420114064820b1d6d00d6003869b134a2bac6ec803101f201fc7008570802f00343a480ab006a027c00a8035002e001c0058e930b8e170c617839304560d5c0a5818906ba031c5ee8105085d00d60038017001630bc015c00f07a60d146ec9016802f1d240558017013e001c01a802b053e0054038800b0f4a0d8453c8a2906ae052c24180c704a1005e01a802b01821d2403480150156252445e88fb1f56005a034c0070016020c0038413083a30bc018800f040900ae01a80150e9202ac005847112920d2c45e88fb1f5624fc6a8801700d200ac49780391a3a042429f80bb0b4213841774017927e354448f80891a3a1e946c780110fd21f9443080170c92068c13c402b800e020c776843d185e37640518f970056047449981ca80d3001c041858f0abe104c20e843300623e5c0dd841f040900d60068007006a0cb43a480ab0f4a000c1b08d05123d00d601a800c8083001c7a78344806b005405580350082252447d890f0d161e941be80b8807b001c007803c8083001c196800b1a0a10746ec4035985e001c005800f006a00f611989331bb21c0c26e4035800e002c0078015065a27e4442835913c20f340a28347029e0ecc0d84015801a001c194800b07160b9c02e8a1f006a00546a0891e802b001c194800b002a19ec1e9809a806b001c0058a1f01561d2404f8007002a002c1c586d5006a0ca433d82e70392032421c8a1f080a1054227800700160e2c173805d123e15443be890f183a22f2019c053063d0056003800b143e01a403c806d00660054194838b007a010403e8e2318d901e64a4800700f2002c01e8a1f0ece243c1e880b480d300340038079013a002c50f891f07a202ac06580550a72002c1a18ac50a9e241421180690149032e00580cb000e0ca41c58f530689032e03c809a816b1e943d0824b00160d0c37a8427013101e600680070016287c05580350e9230bc03c809f8006247a03cc00b11e6014e003838b00a5016608d80068017002c03b80cb001a027c02c8f8b000e071405a870916e901660038079013e002c188891f013a243c02c800c80f301e40664091800e0f2c1eb83d301220d1a066c09b013f002c04f8076808b1b34367804507520f2c2978efc813f027c00640cb82d2002a058c3e10161027e18f800b02d2001c474800b03060c44055803d0556319404f80b980ae2524446891f0c623f6c6bd85570f520bb2050c69b1689027e00382d909b23bb204cc0570f4a09ec2ab409785b2001a048c9d501ad01e6492800680d31bcc3d04067800e020c0dc405580062462027c0070d3a0a2a01ac03d000d009600188908013226400488928037115c70480248017003400590028033281c003400b801a015447480790036255c6378c4d1f161ad401a891f0a72321c63288570fda0b1c40d8783003218f4076800b09d6399201acf8b12ae026c04f88bd058e0084497853f0069008600385c70c3e245c03483168037001c03c88e900aa190c3a48183117a013c48f8539058e019c3e2801b125e0bc458b80630e5625440da890e803722f40ed82c7123e14e400d890f00422c5c4a8854f1a8a1bfc20b8663011e067405c88031141006e163891f0a72006c610404f800e01540c188bd00f223a41638091125e025c228804e812f24bc29f893f05e21e0c3328aec8123001c0c188bd03b60b1c3a483d10132029c00e803f1f0e0ef41df80911a8901e603c88e912ae015404b891f18ca313463787ed0fd6321c16386430142243c06588bd07060c1a065c09b07a602d600389b11c5d0286003884b0cf211c401e88a1014230f43c1863b085a228c3ec4097879e026a03cc00711d201543218749030622f4163809700ce01e44978c7900c62c5c48780b512a101e645e81db058e1a043a483d1017e243c01089911a8a0ef41df808f0172228403c88028173001c0be83290b0a037a048c90f117a076c34088a1024201e611b8091002609043af84c109de139c23f4067923e076c1638681127e3e1c3d287a1077a0efc1b9837100f2370426384c90c1a153c03383aa80f301e42ac88f913b9025e00381830e92029c45e81db058e24fc7c383bd077e351405c892f012e324c2b140b9917a1a0449f81db07a2026404388a1121e048411b801304823a543af40af819a001a00dc69b019e006a056caeb006101a6003844100d208f2053c0070b8e3a4c01781c70e423e142ae81d6813f08840034099800e0ca42bf80d4810f001c220823d083a01a655f81d680ab0c7c00690031292)) (q (ReplayFast.packedGroup 6 0x6002800300020bfc0c6806c8003001c0078005000619bc000800b002a02a43cc85eb08a200f4008803100722a6c004401180fe02ba007c005000619bc000800b017201c403f80d6800f0014001866f0016020c05485eb063d00160628003801a000c0028077001600040418bd48007001c0018f8a800f0c7c001809b000a00040058007001e004c008891e8027000c04d80050002002c0108e93009205c403c8c531b6201ea007c00312ae002c002809b000e31bc1a183d1010622f401081db123e093c052400780d60d1403c822b09060ce2001c31f000e000c0028001001e22844a888fb0c72363c30c8d7b0026005c39b8667169613a422c82490d75005e3fa808a802700040ad83bb05260f641b0805d01ad003e000800b001e00463d2836107de035a007c6ff15ce0354007802b008a0f241a384cf0111001e18f800700060014000800b123e0054009801d0676005c749803f0021005e017804f0109004e00180050002002c1e78087002a0cec45088bd127e23ec487812102ce004c0ce80bd00ba02ea00ac0490d3a00640db872100fe027a008c8a1117a254449f88fb121e363c00d4007923e001437f80d50002002c56f8147016a27e4008400380161d241e88015000a020c00f8007000601a40008017017e243c45e89510242076c7048457033a0aa40fc807b0ebe01740498dee802f24fc002800b010600543a483d1003e001c3218343002e1e843d28471049622f44a881db0f8227742ac808f01321cdc20081630612185200fc01500160f443a480330007002c1a185390f4a000c3d08a7b0e5a13240474015863e00140058083002a001c48f8001003a1d24053801f117a00fc487893f002609fc00d8950803f00140438017800a002c04183d1121e001c00088bd12a2048400981db1c121f04154827f0fae309200ac91f000a1bfc56f80010016020c0348147016a0046090819d00b201ea003c001114100160068c2f1e6a1ad400880070016003c00b801f000a00040738011002a247c45e8949114224fc47d892f1e422a0c6c786310bca2d1c67b8a870842011c619401f8016003c0008015000a01f41d888bd114224bc0ed8094802b004435a80070016003c00a8017868a01e480b4015802a0014000856100221d2448f88bd1292228449f88fb1a3a18c454d816719ee363c106861513261394177401580161ad40088053000f001c48f40118022001400587a10f4a1b5c1b08dd5029628a404e4011863e001400583d10686014c3d087a50dae00444a486f5011e042c00a800117aa22f400583430f42252437a808f0222005c30a839f1142243c23b8194802f225401d8902802302340088064802b028c01784cf09b2377406440118f8a0132003c53900160d0c00a87a50a9e0df41bd8d410f42132401487df10ba20546a78403008500166178f350022000400380170d6a002c3a4891f000a010449f88f318f22524450892f11f6059c595872d08e234745f48208800b0004005834311f602dc6a087a5004a363c1bd854f0f420184264824d1b8200a43ef800512ea34bc42e881510f213b400f40179e6a158435a80070e92005c48f85390f4a1e841258003002a350453d8d8f00c213246e080810fda264c697864508420644429821f0cd5007e2528050802f1d240058011000e07ac000800f0082036c48f8949114223ec49f8d1d0c621ea46c787a502ce1fb43f88361009620d41ac8d5d0762009a008cc2f0016005c00080070022247c1e88015003e026c058834501220a3402f4015802a1e8200fc00b000201a43478074802330bc00887a0802f0f0c11880ca8023001c48f83d10022005629c800b06861e942a7824b09920292008c00b00a6263a003c7a11312263c5e386d700220c7c000800701b5004618f8bc7002a1b5c003800b178e02b42a5800111f6252445086f70dea18c43d2837d00221fb440280171d2624fa00bc86102ce2a6c02b805b0c2a09cc0114007801602b40008069006a0ad40168097019e001c5738437095a10540f4812508c60a3400f80d3177e084a00acbc7131e002c05680b2800300343d08055002e005400088fb123e1de449740018002255a00bc01701ba015406c800100ce0c5c03186db006e0304749406380aa000445b892900c6242200bc0dd0dae0154000800b002e033402480d1018e0284331805d082e10e426680731bba3de470a855280ab01543d0406d8cf20b8a02ac0ab0016005400080d901be1b5c061806d00aa1bc436d87a50496247c29c806e818716141ef83d3068a0224063804f0406027c0a580c3044e15e4331840f00e5037e3d080dd8002263a018c41d0826027c027803080df02ac2a8811300521fb442e88050aca01ba06cc0010135001e271800681af0ac400340d593fa001a069c283000d03461318006819f0abc003402d805a001a066c1ed000d032e6a18006819303dc00340c78cf6001a060c353000d02ee17480068173187c00340738192001a02bc05700e502d60c78006815b3d3c00340a19c62001a04fcf97000d027619e8006811f015c75a40899bb2001a042cddb000d020e598800680ff0214003407d92e6001a03dc2eb000d01be02b806e80f30e4c0034071872a001a034c38b000d013e0e38006809307140034035864e001a00bc32d000d0006006800b002e) (ReplayFast.packedGroup 1 0x632003400081ab0005000600080050092000c337891f0f4a0d8403d80ef0cc1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h63 h64 h110 h123 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u1 Z1644 1),(R Z2429 u127 127)⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,(R u71 Z1150 71),(R (R Z1825 u44 44) u164 164),(R u51 Z2656 51)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,(R u27 Z1377 27),(R u71 Z2002 71),Z2781⟩,⟨(R Z787 u72 72),Z1500,Z2254,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3489,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1028 u5 5),Z1701,Z2471⟩,⟨⟨Z507,(R (R Z4031 u63 63) u127 127),Z507,Z507⟩,(R Z1187 u8 8),Z1869,Z2688⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,Z2042,Z2801⟩,⟨Z847,Z1520,(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z368,Z3610,Z368,Z368⟩,(R u6 Z1069 6),Z1733,(R u57 Z2506 57)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,(R u57 Z1223 57),(R u6 Z1912 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),Z4148,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),(R u57 Z2078 57),(R (R Z2853 u115 115) u127 127)⟩,⟨Z882,(R Z1558 u63 63),(R u110 Z2365 110),Z3308⟩⟩,⟨⟨⟨Z425,Z3690,Z425,Z425⟩,Z1105,Z1773,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z579,Z4083,Z579,Z579⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1962 7),Z2758⟩,⟨Z751,Z1481,Z2170,Z2895⟩,⟨(R u51 (R u27 Z916 27) 51),Z1619,Z2384,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3420,(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,(R u1 Z1655 1),Z2435⟩,⟨⟨(R Z469 u66 66),Z4016,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),Z1837,Z2660⟩,⟨⟨(R Z631 u69 69),Z4109,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1381 27),Z2011,Z2785⟩,⟨Z792,Z1507,Z2260,Z3052⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3519,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1037,Z1710,(R u110 Z2476 110)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4036,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1194,Z1881,Z2692⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4128,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1413,Z2049,Z2805⟩,⟨Z856,Z1526,(R u110 Z2306 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),(R Z1743 u66 66),Z2560⟩,⟨⟨Z560,Z4055,Z560,Z560⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1924 6),Z2736⟩,⟨⟨(R u71 Z723 71),(R (R Z4152 u63 63) u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1442,Z2086,Z2859⟩,⟨(R Z892 u66 66),(R (R Z1583 u91 91) u127 127),(R u110 Z2369 110),(R Z3312 u127 127)⟩⟩,⟨⟨⟨Z434,Z3706,Z434,Z434⟩,(R u7 Z1118 7),(R (R Z1795 u67 67) u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z590,(R (R Z4089 u63 63) u127 127),Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1971 7),Z2762⟩,⟨(R Z760 u8 8),Z1485,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2902⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1624,Z2393,Z3372⟩⟩⟩,⟨⟨⟨⟨Z141,Z3441,Z141,Z141⟩,Z1001,(R u65 Z1673 65),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u27 Z477 27),Z4021,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1170,Z1847,Z2664⟩,⟨⟨(R u6 Z647 6),Z4113,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),Z2022,Z2790⟩,⟨(R u1 Z806 1),Z1511,Z2265,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3546,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1045,Z1720,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z532,Z4040,Z532,Z532⟩,Z1202,Z1889,(R Z2697 u115 115)⟩,⟨⟨(R u7 Z695 7),Z4133,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R Z2060 u72 72),Z2810⟩,⟨(R Z866 u2 2),Z1534,(R u110 Z2356 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1091 70),Z1748,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1269,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),(R (R Z4161 u63 63) u127 127),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨Z898,Z1587,(R u110 Z2376 110),Z3317⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3757,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1127 7),Z1799,(R u51 Z2648 51)⟩,⟨⟨(R Z602 u5 5),Z4095,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),(R u7 Z1978 7),Z2767⟩,⟨Z769,Z1490,(R u123 Z2204 123),Z2906⟩,⟨Z957,Z1630,(R Z2408 u63 63),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3470,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1017,Z1695,(R u110 Z2464 110)⟩,⟨⟨(R u27 Z493 27),Z4027,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1178,Z1851,Z2684⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R Z2033 u8 8),Z2794⟩,⟨(R u65 Z830 65),Z1516,Z2269,Z3097⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1056 u69 69),Z1725,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4045,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1212 u72 72),(R Z1900 u69 69),Z2706⟩,⟨⟨(R u7 Z703 7),Z4140,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R u57 Z2070 57),(R u51 Z2819 51)⟩,⟨Z875,(R u27 Z1539 27),(R u110 Z2360 110),Z3304⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R u51 Z1758 51),Z2586⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,Z1286,(R u110 (R u70 Z1949 70) 110),Z2754⟩,⟨⟨Z743,Z4165,Z743,Z743⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2154 110),Z2886⟩,⟨(R u51 Z905 51),(R (R Z1610 u64 64) u160 160),(R u110 Z2380 110),Z3321⟩⟩,⟨⟨⟨Z451,Z3817,Z451,Z451⟩,(R u71 Z1142 71),Z1812,(R u51 Z2652 51)⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1994 71),Z2776⟩,⟨Z778,Z1494,(R Z2218 u105 105),Z2910⟩,⟨(R Z976 u148 148),Z1637,Z2413,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,(R u1 Z1647 1),(R Z2431 u127 127)⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,(R u71 Z1152 71),Z1828,(R u51 Z2657 51)⟩,⟨⟨(R Z627 u69 69),Z4105,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),(R u71 Z2003 71),Z2782⟩,⟨(R Z789 u72 72),Z1502,Z2255,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,Z1704,(R u110 Z2472 110)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4032,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1190,(R Z1874 u5 5),Z2689⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4124,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1394,Z2043,Z2802⟩,⟨Z849,Z1522,(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1071 6),Z1736,Z2541⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,(R u57 Z1225 57),(R u6 Z1915 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z4149,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u57 Z2080 57),(R (R Z2854 u115 115) u127 127)⟩,⟨Z884,Z1562,(R u110 Z2366 110),Z3309⟩⟩,⟨⟨⟨Z428,Z3691,Z428,Z428⟩,Z1110,Z1774,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z580,Z4086,Z580,Z580⟩,Z1309,(R u7 Z1965 7),Z2759⟩,⟨Z752,Z1482,Z2185,Z2896⟩,⟨Z925,Z1620,Z2386,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,(R u1 Z1656 1),Z2444⟩,⟨⟨(R Z472 u66 66),Z4018,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1158,Z1839,Z2661⟩,⟨⟨Z633,Z4110,Z633,Z633⟩,(R u27 Z1382 27),Z2013,Z2786⟩,⟨(R u1 Z795 1),Z1508,Z2261,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1039,(R Z1715 u2 2),Z2479⟩,⟨⟨Z527,Z4037,Z527,Z527⟩,Z1196,Z1883,Z2693⟩,⟨⟨Z686,Z4129,Z686,Z686⟩,Z1414,Z2051,Z2806⟩,⟨Z858,Z1528,(R u110 Z2311 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R Z1744 u66 66),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z561,Z4056,Z561,Z561⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1935 70),Z2742⟩,⟨⟨(R u71 Z726 71),Z4158,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1450 u61 61) u157 157),Z2117,Z2862⟩,⟨(R Z894 u66 66),(R Z1584 u127 127),(R u110 Z2371 110),(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z437,Z3750,Z437,Z437⟩,(R u7 Z1120 7),(R (R Z1796 u67 67) u115 115),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1973 7),Z2764⟩,⟨(R Z761 u8 8),Z1486,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2903⟩,⟨Z951,Z1627,Z2395,Z3373⟩⟩⟩,⟨⟨⟨⟨Z161,Z3445,Z161,Z161⟩,Z1002,(R u65 Z1679 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u27 Z480 27),Z4022,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1172,Z1848,Z2665⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1386,Z2023,Z2791⟩,⟨(R Z814 u145 145),Z1512,Z2266,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3547,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1048,Z1721,(R u57 Z2493 57)⟩,⟨⟨Z538,Z4041,Z538,Z538⟩,Z1204,Z1890,(R Z2698 u115 115)⟩,⟨⟨(R u7 Z697 7),Z4136,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R Z2061 u72 72),(R u51 Z2812 51)⟩,⟨(R Z868 u2 2),(R u27 Z1535 27),(R u110 Z2357 110),Z3301⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3645,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1093 70),(R u51 Z1749 51),Z2579⟩,⟨⟨Z569,Z4061,Z569,Z569⟩,Z1274,(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4162,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨Z899,Z1589,(R u110 Z2377 110),Z3318⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3810,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1129 7),Z1800,(R u51 Z2649 51)⟩,⟨⟨Z609,Z4097,Z609,Z609⟩,(R (R u27 Z1343 27) u155 155),(R u71 Z1988 71),Z2768⟩,⟨Z771,Z1491,(R u123 Z2206 123),Z2907⟩,⟨Z963,Z1634,Z2409,Z3380⟩⟩⟩,⟨⟨⟨⟨Z187,Z3471,Z187,Z187⟩,Z1022,Z1696,Z2466⟩,⟨⟨(R Z496 u3 3),Z4028,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1181,Z1860,Z2685⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R Z2034 u8 8),Z2796⟩,⟨(R (R Z840 u89 89) u113 113),Z1517,Z2271,Z3098⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1727,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4046,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1213 u72 72),(R Z1901 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z704 7),Z4143,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),(R u57 Z2072 57),(R Z2830 u63 63)⟩,⟨Z876,(R u27 Z1540 27),(R u110 Z2361 110),Z3305⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1100 70),(R u51 Z1760 51),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z576,Z4079,Z576,Z576⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),Z2755⟩,⟨⟨Z745,(R (R Z4166 u63 63) u127 127),Z745,Z745⟩,(R Z1478 u125 125),(R u110 Z2156 110),Z2890⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R Z1612 u64 64) u160 160),(R u110 Z2381 110),Z3323⟩⟩,⟨⟨⟨Z453,Z3823,Z453,Z453⟩,(R u71 Z1144 71),(R (R Z1820 u44 44) u164 164),(R u51 Z2653 51)⟩,⟨⟨Z618,(R (R Z4101 u63 63) u127 127),Z618,Z618⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1997 71),Z2777⟩,⟨Z781,Z1496,Z2250,Z2911⟩,⟨(R Z977 u148 148),Z1638,Z2415,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,Z994,(R u1 Z1649 1),(R Z2432 u127 127)⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,(R u71 Z1153 71),Z1829,Z2658⟩,⟨⟨(R Z628 u69 69),Z4106,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),(R u71 Z2004 71),Z2783⟩,⟨(R Z790 u72 72),Z1505,Z2256,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1034,Z1705,(R u110 Z2473 110)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4034,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1191,(R Z1875 u5 5),Z2690⟩,⟨⟨(R u70 Z676 70),Z4125,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2045,Z2803⟩,⟨Z850,Z1523,(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1073 6),(R Z1741 u66 66),Z2547⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,(R u57 Z1226 57),(R u6 Z1918 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R u57 Z2081 57),(R (R Z2857 u115 115) u127 127)⟩,⟨Z886,Z1563,(R u110 Z2367 110),Z3310⟩⟩,⟨⟨⟨Z431,Z3696,Z431,Z431⟩,(R u7 Z1113 7),Z1777,(R u51 Z2606 51)⟩,⟨⟨Z581,Z4087,Z581,Z581⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1967 7),Z2760⟩,⟨Z755,Z1483,Z2188,Z2898⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1622,Z2387,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3425,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R Z1661 u161 161),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z473 u66 66),Z4019,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1163,Z1841,Z2662⟩,⟨⟨(R u6 Z638 6),Z4111,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1383 27),Z2016,Z2787⟩,⟨(R u1 Z798 1),Z1509,Z2263,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,(R Z1716 u2 2),Z2481⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1198,Z1884,(R Z2694 u115 115)⟩,⟨⟨(R u7 Z691 7),Z4130,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2054,(R u51 Z2807 51)⟩,⟨Z860,Z1531,Z2317,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1086 70),(R Z1745 u66 66),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4159,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1451 u61 61) u157 157),Z2126,Z2863⟩,⟨(R Z895 u66 66),(R (R Z1585 u91 91) u127 127),(R u110 Z2372 110),(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z440,Z3754,Z440,Z440⟩,(R u7 Z1122 7),(R (R Z1797 u67 67) u115 115),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2765⟩,⟨(R Z763 u8 8),Z1487,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2904⟩,⟨Z952,Z1628,(R Z2406 u63 63),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3446,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1003,(R (R Z1687 u105 105) u113 113),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u27 Z484 27),Z4024,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1174,Z1849,Z2666⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4116,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1387,Z2025,Z2792⟩,⟨(R u65 Z821 65),Z1513,Z2267,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1051 u69 69),Z1722,(R u57 Z2496 57)⟩,⟨⟨Z539,Z4043,Z539,Z539⟩,Z1207,Z1892,Z2700⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1419,(R Z2063 u72 72),(R u51 Z2813 51)⟩,⟨Z872,Z1536,(R u110 Z2358 110),Z3302⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),(R u51 Z1752 51),Z2580⟩,⟨⟨Z570,(R (R Z4062 u63 63) u127 127),Z570,Z570⟩,Z1275,(R u110 (R u70 Z1946 70) 110),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z735,Z4163,Z735,Z735⟩,Z1468,(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u27 Z900 27),Z1601,(R u110 Z2378 110),Z3319⟩⟩,⟨⟨⟨Z448,Z3811,Z448,Z448⟩,(R u7 Z1130 7),Z1803,(R u51 Z2650 51)⟩,⟨⟨Z612,Z4098,Z612,Z612⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1991 71),Z2770⟩,⟨Z775,Z1492,(R u123 Z2213 123),Z2908⟩,⟨(R Z973 u148 148),Z1635,Z2410,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3472,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),Z1698,Z2468⟩,⟨⟨Z501,Z4029,Z501,Z501⟩,(R Z1184 u8 8),Z1863,Z2686⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4121,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1391,(R Z2035 u8 8),Z2797⟩,⟨Z845,Z1518,Z2275,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3606,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),Z1730,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4047 u63 63) u127 127),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1214 u72 72),(R Z1902 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z706 7),Z4145,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),(R u57 Z2074 57),Z2835⟩,⟨Z878,(R u27 Z1545 27),(R u110 Z2362 110),Z3306⟩⟩,⟨⟨⟨Z421,Z3670,Z421,Z421⟩,(R u70 Z1102 70),(R u51 Z1763 51),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,(R (R Z1292 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),Z2756⟩,⟨⟨Z746,(R (R Z4167 u63 63) u127 127),Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2161 110),Z2891⟩,⟨(R u51 Z911 51),(R (R Z1613 u64 64) u160 160),Z2382,Z3325⟩⟩,⟨⟨⟨Z457,Z3824,Z457,Z457⟩,(R u71 Z1146 71),(R (R Z1823 u44 44) u164 164),(R u51 Z2654 51)⟩,⟨⟨Z619,Z4102,Z619,Z619⟩,Z1375,(R u71 Z1999 71),Z2778⟩,⟨Z784,Z1497,Z2251,(R u57 Z2926 57)⟩,⟨Z978,Z1639,Z2419,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3417,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z995,(R u1 Z1650 1),(R Z2433 u127 127)⟩,⟨⟨(R Z468 u66 66),Z4015,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),Z1836,Z2659⟩,⟨⟨(R Z630 u69 69),Z4108,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1380 27),Z2005,Z2784⟩,⟨(R Z791 u72 72),Z1506,Z2258,(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3517,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1035,Z1707,(R u110 Z2475 110)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4035,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1193,Z1879,Z2691⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4127,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1412,Z2048,Z2804⟩,⟨Z854,Z1525,(R u110 Z2304 110),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1074 6),(R Z1742 u66 66),Z2551⟩,⟨⟨Z559,Z4053,Z559,Z559⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1921 6),Z2729⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,(R u57 Z2083 57),(R (R Z2858 u115 115) u127 127)⟩,⟨Z889,(R (R Z1582 u91 91) u127 127),(R u110 Z2368 110),(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z433,Z3701,Z433,Z433⟩,(R u7 Z1116 7),Z1783,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z583,Z4088,Z583,Z583⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1968 7),Z2761⟩,⟨Z758,Z1484,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2899⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1623,Z2389,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3427,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1000,(R u65 Z1670 65),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,Z1168,Z1846,Z2663⟩,⟨⟨(R u6 Z644 6),(R (R Z4112 u63 63) u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),Z2019,Z2788⟩,⟨(R u1 Z804 1),Z1510,Z2264,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1043,(R Z1718 u2 2),Z2486⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1200,Z1886,(R Z2695 u115 115)⟩,⟨⟨(R u7 Z694 7),(R (R Z4131 u63 63) u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R Z2059 u72 72),Z2809⟩,⟨Z863,Z1533,(R (R Z2328 u105 105) u125 125),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1089 70),Z1746,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,(R u57 Z1235 57),(R u110 (R u70 Z1940 70) 110),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4160,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2871⟩,⟨(R Z896 u66 66),(R (R Z1586 u91 91) u127 127),(R u110 Z2374 110),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3756,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1124 7),(R (R Z1798 u67 67) u115 115),Z2647⟩,⟨⟨(R Z601 u5 5),Z4092,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),(R u7 Z1977 7),Z2766⟩,⟨Z768,Z1488,(R (R Z2196 u59 59) u171 171),Z2905⟩,⟨Z954,Z1629,(R Z2407 u63 63),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3469,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1004,Z1693,(R u110 Z2463 110)⟩,⟨⟨(R u27 Z490 27),Z4025,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1176,Z1850,Z2667⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,Z2028,Z2793⟩,⟨(R u65 Z824 65),Z1514,Z2268,Z3096⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3601,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1053 u69 69),Z1724,(R u57 Z2497 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4044,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1210 u72 72),Z1895,Z2704⟩,⟨⟨(R u7 Z701 7),(R (R Z4139 u63 63) u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R u57 Z2067 57),(R u51 Z2818 51)⟩,⟨Z873,Z1537,(R u110 Z2359 110),Z3303⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),(R u51 Z1754 51),Z2583⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,Z1277,(R u70 Z1947 70),Z2753⟩,⟨⟨Z739,(R (R Z4164 u63 63) u127 127),Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u51 Z902 51),(R (R Z1609 u64 64) u160 160),(R u110 Z2379 110),Z3320⟩⟩,⟨⟨⟨Z450,Z3816,Z450,Z450⟩,(R u71 Z1139 71),Z1806,(R u51 Z2651 51)⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1993 71),Z2771⟩,⟨Z777,Z1493,(R u123 Z2216 123),Z2909⟩,⟨(R Z975 u148 148),Z1636,Z2412,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3488,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),Z1699,Z2470⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,(R Z1186 u8 8),Z1866,Z2687⟩,⟨⟨(R u70 Z670 70),(R (R Z4122 u63 63) u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,Z2038,Z2800⟩,⟨Z846,Z1519,Z2276,Z3158⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3608,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1063 6),Z1731,(R u57 Z2505 57)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,(R u57 (R u27 Z1220 27) 57),Z1905,(R Z2723 u181 181)⟩,⟨⟨(R Z709 u143 143),(R (R Z4146 u63 63) u127 127),(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1425 u91 91),(R u57 Z2076 57),Z2836⟩,⟨Z880,(R u27 Z1546 27),(R u110 Z2363 110),Z3307⟩⟩,⟨⟨⟨Z424,Z3689,Z424,Z424⟩,(R u70 Z1103 70),(R Z1768 u3 3),(R Z2590 u113 113)⟩,⟨⟨Z578,Z4082,Z578,Z578⟩,(R (R Z1293 u58 58) u154 154),Z1958,Z2757⟩,⟨Z749,(R (R Z1480 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),Z2892⟩,⟨(R u51 (R u27 Z913 27) 51),Z1614,Z2383,Z3327⟩⟩,⟨⟨⟨Z459,Z3825,Z459,Z459⟩,(R u71 Z1148 71),(R (R Z1824 u44 44) u164 164),(R u51 Z2655 51)⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,(R u27 Z1376 27),(R u71 Z2000 71),Z2780⟩,⟨(R Z786 u72 72),Z1499,Z2253,(R u57 Z2927 57)⟩,⟨Z981,Z1640,Z2421,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
