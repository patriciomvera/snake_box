import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 95669055742114) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 1433735) (lf 868359) (lf 1433735) (lf 1433735)) (lf 1387137825643986964) (lf 122610110881943) (lf 17249050817)) (node (node (lf 14429708439) (lf 138550545711156) (lf 14429708439) (lf 14429708439)) (lf 1441187618913386528) (lf 14967070927) (lf 3195173)) (node (lf 2617548835) (lf 1477220814650114056) (lf 1117024664621449384) (lf 3490133))) (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 15906250925) (lf 5704933443) (lf 974931)) (node (node (lf 1543675923) (lf 13422960712) (lf 1543675923) (lf 1543675923)) (lf 2039961) (lf 136903762026649) (lf 3326211)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 13624729795) (lf 6778806307) (lf 3391789)) (node (lf 55528357437477) (lf 8560262142083443753096) (lf 62129722712109) (lf 3408225))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 8043744303020015894674) (lf 25233924214)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 121510733373595) (lf 3293453)) (node (node (lf 10537361557) (lf 14630600794) (lf 10537361557) (lf 10537361557)) (lf 97926681079912863791333380) (lf 1603340847750348836) (lf 3440961)) (node (lf 25841275035683) (lf 5436448837) (lf 132507057823949) (lf 3506535))) (node (node (node (lf 1286277) (lf 11274616839) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 990910679573217476) (lf 1711436586065690684)) (node (node (lf 117110136348821) (lf 117659019165736) (lf 117110136348821) (lf 117110136348821)) (lf 12685058205) (lf 1135028616763703500) (lf 3375385)) (node (lf 6375858207) (lf 5302198343) (lf 1612353545167454278) (lf 3408201)) (node (lf 1333088032240467976) (lf 5436465223) (lf 7584210991) (lf 3506545)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 5436448841) (lf 141303419363537)) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 999917878962176150) (lf 141304224751857)) (node (node (lf 18143619768329) (lf 119859653066816) (lf 18143619768329) (lf 18143619768329)) (lf 1153027620096835744) (lf 1004422578034032798) (lf 3162407)) (node (lf 87650737709102135901454371) (lf 119310502125765) (lf 61030211084363) (lf 3424599))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 5839151123) (lf 1007667)) (node (node (lf 1812127763) (lf 14362484822) (lf 1812127763) (lf 1812127763)) (lf 16711590057) (lf 1117012018962530456) (lf 3482023)) (node (node (lf 14698127515) (lf 125358553464916) (lf 14698127515) (lf 14698127515)) (lf 15235375299) (lf 7181459523) (lf 3391797)) (node (lf 88255274378863047984037892) (lf 58829979607107) (lf 68726792478797) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 1089642) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1071953480082866342) (lf 186922681647124) (lf 17249018089)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 999920078253867210) (lf 3244303)) (node (node (lf 12684861589) (lf 15301689444) (lf 12684861589) (lf 12684861589)) (lf 125908377182403) (lf 130307497681093) (lf 3547567)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 139104127590605) (lf 3441003))) (node (node (node (lf 1679517) (lf 12885426183) (lf 1679517) (lf 1679517)) (lf 7084346957107568115856) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 139101174472885) (lf 1135028616360984732) (lf 3490073)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 1612353545167224870) (lf 3162443)) (node (lf 11879653543) (lf 6375989319) (lf 16175194287) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 270353) (lf 10200743953) (lf 270353) (lf 270353)) (lf 1482921) (lf 119311441764553) (lf 3162371)) (node (node (lf 1261025489527685128) (lf 136352327729216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6644342851) (lf 23623090208) (lf 3424553)) (node (lf 15235080355) (lf 119311039013061) (lf 109411845445267746617638954) (lf 3359067))) (node (node (node (lf 1105927) (lf 12885991488) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 14698586323) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 868369) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711491737) (lf 52232909840411) (lf 3178761)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 55530236715075) (lf 125359560868002) (lf 3522869)) (node (lf 125906229436579) (lf 120410416455883) (lf 62129722662957) (lf 3424613))) (node (node (node (lf 237573) (lf 16644087928) (lf 237573) (lf 237573)) (lf 62126769446959) (lf 119311307530437) (lf 8389615723)) (node (node (lf 46732801187861) (lf 10201415704) (lf 46732801187861) (lf 46732801187861)) (lf 11658630518499183001628) (lf 999919527894007962) (lf 3522835)) (node (node (lf 2214846487) (lf 16107044970) (lf 2214846487) (lf 2214846487)) (lf 125908377247941) (lf 130307497435301) (lf 3227973)) (node (lf 11745419427) (lf 14027432133) (lf 1080994217999302828) (lf 3195245))) (node (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 3557187603) (lf 12618104422856248672326) (lf 139104060407996)) (node (node (lf 10256524826167014998022) (lf 109963242962996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 139100905971869) (lf 6376087583) (lf 3244315)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 136904835899593) (lf 3440973)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 62129856946225) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 1089543) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 1080978823360086160) (lf 9445818464106941382832)) (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 1581209) (lf 119311441666201) (lf 3227907)) (node (node (lf 14563877015) (lf 119860189937736) (lf 14563877015) (lf 14563877015)) (lf 13356277955) (lf 1859683) (lf 3195179)) (node (lf 29139809902627) (lf 7969930299079227113608) (lf 1941613) (lf 3539291))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 7449468967) (lf 14430134467) (lf 8121147479)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 1540250) (lf 122610379350227) (lf 3178765)) (node (node (lf 2214830101) (lf 131955757547606) (lf 2214830101) (lf 2214830101)) (lf 55530505183301) (lf 1603340847750594628) (lf 3309887)) (node (lf 6641602578041397330052) (lf 119860593516738) (lf 68726792429613) (lf 3359079))) (node (node (node (lf 9887797121271134814212) (lf 1105937) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 121510599237829) (lf 2072701)) (node (node (lf 117108525670547) (lf 98967321215016) (lf 117108525670547) (lf 117108525670547)) (lf 12953559213) (lf 139103053766861) (lf 3162391)) (node (node (lf 4228112411) (lf 138554572243056) (lf 4228112411) (lf 4228112411)) (lf 8412670172895966150788) (lf 1062975421309026468) (lf 3211591)) (node (lf 22542605918217) (lf 15906480325) (lf 7584211051) (lf 3408241))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 29140480991253) (lf 103367511432038389123694614) (lf 2097374)) (node (node (lf 10671562903) (lf 125356405981236) (lf 10671562903) (lf 10671562903)) (lf 1441187619047702576) (lf 52232909938719) (lf 3277089)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 136905372803241) (lf 3375445)) (node (lf 1342097980676988962) (lf 16040714443) (lf 1657386792662171696) (lf 3473785))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 1417261) (lf 1712209) (lf 141303419363565)) (node (node (lf 1695879) (lf 1106026) (lf 1695879) (lf 1695879)) (lf 1387141674136010772) (lf 122609976631447) (lf 17249018097)) (node (node (lf 7895918115861830975622) (lf 109964048269376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953559217) (lf 14967070879) (lf 3227941)) (node (lf 2885984291) (lf 1477224663142154248) (lf 1080992018976014504) (lf 3539285))) (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 12684992677) (lf 5704933395) (lf 974899)) (node (node (lf 1812111379) (lf 14227767313) (lf 1812111379) (lf 1812111379)) (lf 12953493657) (lf 136903761928345) (lf 3350935)) (node (node (lf 1270031589472165906) (lf 138551887888456) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 14161600707) (lf 876643) (lf 3211569)) (node (lf 55528894308389) (lf 1663051) (lf 68726792478821) (lf 3440993))) (node (node (node (lf 1122313) (lf 15301640197) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 1744981) (lf 25233924214)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 35738221977645) (lf 122610245066955) (lf 3326221)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 117111478853827) (lf 130307766132963) (lf 3473729)) (node (lf 2751782947) (lf 7315529805) (lf 132507057823917) (lf 3539303))) (node (node (node (lf 1417349) (lf 11275395112) (lf 1417349) (lf 1417349)) (lf 132503030849705) (lf 8117540287063797563540) (lf 208915598770236)) (node (node (lf 6641530511650192507012) (lf 119858042454056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16980091061) (lf 995415378645057692) (lf 3408153)) (node (lf 14966595743) (lf 5839069255) (lf 1612353545167454246) (lf 3424585)) (node (lf 1333091880732508168) (lf 6376005711) (lf 7449960527) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 62127843418185) (lf 141303419347177)) (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 1368215) (lf 972895731106496662) (lf 141304224686273)) (node (node (lf 10330320810210796666888) (lf 125357211287616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1597507) (lf 6376005665) (lf 3211559)) (node (lf 11208532131) (lf 128106595147973) (lf 59930565173323) (lf 3473751))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 6107586627) (lf 811091)) (node (node (lf 3422740499) (lf 14630920282) (lf 3422740499) (lf 3422740499)) (lf 16711590041) (lf 1117012018962432152) (lf 3514795)) (node (node (lf 10671579283) (lf 14227947604) (lf 10671579283) (lf 10671579283)) (lf 8338874188302428700867) (lf 7181459491) (lf 3424565)) (node (lf 125905424130211) (lf 12175256455500821782594) (lf 68726792478765) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 16107044869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 1531270608053633044) (lf 17249018073)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311901) (lf 999920078253867162) (lf 3260687)) (node (node (lf 14832345237) (lf 131956697071716) (lf 14832345237) (lf 14832345237)) (lf 117111747322053) (lf 125909316706469) (lf 3490115)) (node (lf 96218610196643) (lf 13758980293) (lf 139104127590573) (lf 3457387))) (node (node (node (lf 1679533) (lf 12886007872) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 990910679573102740) (lf 140754468831452)) (node (node (lf 47830433718291) (lf 136350717116456) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472877) (lf 1826911) (lf 3522841)) (node (lf 1318945) (lf 113812943986883) (lf 136905372803301) (lf 3195211)) (node (lf 15637749927) (lf 7449862223) (lf 131957436039342) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 132505178579145) (lf 9445818464107210014896)) (node (node (lf 401425) (lf 10201735192) (lf 401425) (lf 401425)) (lf 1482905) (lf 136903762043093) (lf 3187075)) (node (node (lf 1261025489527668744) (lf 138551351017536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 5033746499) (lf 193520355377184) (lf 3457321)) (node (lf 15235113123) (lf 128107132035269) (lf 109412288176133265261412394) (lf 3391835))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 3154468903) (lf 14295916739) (lf 1859795)) (node (node (lf 10134659219) (lf 1187946) (lf 10134659219) (lf 10134659219)) (lf 1116998272785121432) (lf 12765696389844703002698) (lf 3211529)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 46734412128323) (lf 1876069) (lf 3277117)) (node (lf 125905692598437) (lf 120410282221763) (lf 68727060930637) (lf 3457381))) (node (node (node (lf 368645) (lf 16912449541) (lf 368645) (lf 368645)) (lf 35737416605737) (lf 121510330785989) (lf 8389615707)) (node (node (lf 83417800140907063963435012) (lf 131951596797976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11658900736126696652828) (lf 121510733455565) (lf 3227925)) (node (node (lf 4228128799) (lf 16643981418) (lf 4228128799) (lf 4228128799)) (lf 7822338331541218279556) (lf 1062977070778040516) (lf 3293509)) (node (lf 783718705347707014) (lf 14832771277) (lf 1135039063399170220) (lf 3342701))) (node (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 1482805) (lf 12618104422856248672278) (lf 17248936159)) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9298023808193998979228) (lf 6376054863) (lf 3277083)) (node (lf 2214830105) (lf 927851487757353094) (lf 136904835899561) (lf 3178833)) (node (lf 1400875) (lf 16040730831) (lf 62129856716849) (lf 3408249)))) (node (node (node (node (lf 1597603) (lf 1106053) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 1450129) (lf 12885426193) (lf 1450129) (lf 1450129)) (lf 2040001) (lf 136903762043033) (lf 3252619)) (node (node (lf 10268876937) (lf 125357748158536) (lf 10268876937) (lf 10268876937)) (lf 13624713411) (lf 827491) (lf 3244331)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 62129722712165) (lf 3318163))) (node (node (node (lf 1122439) (lf 14362001413) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 14430134419) (lf 974935)) (node (node (lf 14161207443) (lf 16644186232) (lf 14161207443) (lf 14161207443)) (lf 12617859226) (lf 122610379350219) (lf 3195149)) (node (node (lf 4093911069) (lf 136353804124246) (lf 4093911069) (lf 4093911069)) (lf 55531042054213) (lf 1603340847750594596) (lf 3350935)) (node (lf 8412490009117514285188) (lf 1679437) (lf 110016382146554406048989228) (lf 3408231))) (node (node (node (lf 1286289) (lf 1187975) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 121510599237781) (lf 208915598884972)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (lf 12953559197) (lf 139103053766813) (lf 3211543)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 8412670172896167501956) (lf 1062977070777794724) (lf 3227975)) (node (lf 26940786663433) (lf 15906611405) (lf 62129856929871) (lf 3441009))) (node (node (node (lf 1433745) (lf 14630838362) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 122610110882003) (lf 1949918)) (node (node (lf 118208171548823) (lf 12080463924) (lf 118208171548823) (lf 118208171548823)) (lf 1441187619047702560) (lf 12913148743045081579550) (lf 3391779)) (node (lf 725166411895472272) (lf 40136939708425) (lf 132506789159081) (lf 3391829)) (node (lf 11745468587) (lf 14966972615) (lf 13577312605488510795824) (lf 3506553))))) (node (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (lf 3288703019) (lf 5436465225) (lf 141303419363561)) (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 12685058213) (lf 122609976533143) (lf 17249018049)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 17248559293) (lf 14967038159) (lf 3309861)) (node (lf 2886000675) (lf 1477224663142137864) (lf 1117020815994978472) (lf 3359063))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 15906218149) (lf 6107619411) (lf 1007715)) (node (node (lf 3422724115) (lf 14228267092) (lf 3422724115) (lf 3422724115)) (lf 16711688373) (lf 1117012018962530504) (lf 3416479)) (node (node (lf 1270064574955225115) (lf 117661971955796) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 15235342531) (lf 811075) (lf 3309873)) (node (lf 55528894341157) (lf 58829979623499) (lf 59930565189709) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 15301910628) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 46734814781461) (lf 25233924214)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 35738221977629) (lf 122610245066907) (lf 3162383)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 125907571876035) (lf 128108474425541) (lf 3506497)) (node (lf 3154452519) (lf 7315497029) (lf 139104396091597) (lf 3359083))) (node (node (node (lf 1679493) (lf 12080021511) (lf 1679493) (lf 1679493)) (lf 132504104607919) (lf 990910679573217428) (lf 141304224653533)) (node (node (lf 7822122132367603810436) (lf 125355600674856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16980091053) (lf 1135028616763703452) (lf 3424537)) (node (lf 10671579287) (lf 5839052867) (lf 1612349146315407398) (lf 3457353)) (node (lf 1333091880732491784) (lf 5302214727) (lf 7449960495) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 7583965261) (lf 141303419314385)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 1360022) (lf 999917878962077846) (lf 141303956250817)) (node (node (lf 1261025489527685140) (lf 12885770304) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4765294659) (lf 23623090256) (lf 3227943)) (node (lf 11476967587) (lf 128107668906183) (lf 109412288176133265261609034) (lf 3490135))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 6107586579) (lf 811059)) (node (node (lf 5570224147) (lf 15301640209) (lf 5570224147) (lf 5570224147)) (lf 16711688361) (lf 1117012018828214424) (lf 3547567)) (node (node (lf 14698143899) (lf 131955623329876) (lf 14698143899) (lf 14698143899)) (lf 1613893) (lf 15369789635) (lf 3473717)) (node (lf 99517413499043) (lf 12175328513094859710530) (lf 68727060930661) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 16107217008) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 46731190542357) (lf 119856968712216) (lf 46731190542357) (lf 46731190542357)) (lf 68723570810925) (lf 999920078253801626) (lf 3293455)) (node (node (lf 14832607389) (lf 136354743648356) (lf 14832607389) (lf 14832607389)) (lf 125907840344261) (lf 130307766132933) (lf 3178821)) (node (lf 11342766243) (lf 14832738507) (lf 1135039063399366860) (lf 3506539))) (node (node (node (lf 918828892453732484) (lf 13422362631) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827363070096) (lf 1761367) (lf 140754468831420)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472861) (lf 6376087639) (lf 3162395)) (node (lf 2214846489) (lf 118210990497987) (lf 132506789388489) (lf 3244363)) (node (lf 11879653541) (lf 14027448523) (lf 1974385) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 57349) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651620) (lf 941365585509941392) (lf 8892402629997261095088)) (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 2039989) (lf 119311441764505) (lf 3195139)) (node (node (lf 10268893333) (lf 116561655005256) (lf 10268893333) (lf 10268893333)) (lf 6644359235) (lf 193520355377184) (lf 3522857)) (node (lf 1017906985415508131) (lf 128107668906181) (lf 109412288167125515646877738) (lf 3440987))) (node (node (node (lf 188423) (lf 13422862408) (lf 188423) (lf 188423)) (lf 4228243499) (lf 14295916691) (lf 1851602)) (node (node (lf 10403094675) (lf 16107044881) (lf 10403094675) (lf 10403094675)) (lf 12684976283) (lf 12765696389844703002650) (lf 3227913)) (node (node (lf 1946378261) (lf 125358687682646) (lf 1946378261) (lf 1946378261)) (lf 55531042021443) (lf 59930162520133) (lf 3309885)) (node (lf 125906229469349) (lf 120410416439491) (lf 68727060930605) (lf 3506533))) (node (node (node (lf 368669) (lf 16912523388) (lf 368669) (lf 368669)) (lf 62125695672361) (lf 121510330785941) (lf 8255266907)) (node (node (lf 83418980732527781374738436) (lf 136349643374616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11658900734476825231388) (lf 139103053766869) (lf 3277077)) (node (node (lf 6375612447) (lf 16912449642) (lf 6375612447) (lf 6375612447)) (lf 8412634141899923931268) (lf 1062977070778040484) (lf 3342661)) (node (lf 1384489) (lf 15906513101) (lf 1135037413527748780) (lf 3285391))) (node (node (node (lf 647215) (lf 14362001415) (lf 647215) (lf 647215)) (lf 33538661834789) (lf 12618104419007622332438) (lf 17181819102)) (node (node (lf 10268893331) (lf 117659824472116) (lf 10268893331) (lf 10268893331)) (lf 174826577051678) (lf 6376054815) (lf 3440925)) (node (lf 4362346525) (lf 963883583311200390) (lf 128108474212521) (lf 3211601)) (node (lf 58827026571307) (lf 13893198023) (lf 62129722499121) (lf 3424633)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 5839167571) (lf 1007735)) (node (node (lf 1712273) (lf 12886089792) (lf 1712273) (lf 1712273)) (lf 1384601) (lf 136903762026697) (lf 3260675)) (node (node (lf 14563877013) (lf 13422641224) (lf 14563877013) (lf 14563877013)) (lf 14161584323) (lf 7181475939) (lf 3309867)) (node (lf 55528894275619) (lf 8560262138234951729288) (lf 68727060930667) (lf 3342687))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 14698569923) (lf 2039929)) (node (node (lf 14161240211) (lf 16912449553) (lf 14161240211) (lf 14161240211)) (lf 12617859226) (lf 122610379350171) (lf 3244301)) (node (node (lf 4093878293) (lf 138552827412566) (lf 4093878293) (lf 4093878293)) (lf 55531042086981) (lf 1603336999258325028) (lf 3375425)) (node (lf 8412526040113757855876) (lf 5167996997) (lf 110016824881924623630434348) (lf 3424615))) (node (node (node (lf 1417361) (lf 10200743943) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 119311307415701) (lf 1711436586065690684)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (lf 16980123837) (lf 139103053717709) (lf 3227927)) (node (lf 4228112407) (lf 1630279) (lf 7986864199) (lf 3342663)) (node (lf 10920688686960707141640) (lf 8707854109071898132676) (lf 62129856929839) (lf 3457393))) (node (node (node (lf 1695889) (lf 15301640199) (lf 1695889) (lf 1695889)) (lf 1387141674136125476) (lf 119311441748119) (lf 17249050873)) (node (node (lf 14429659287) (lf 131953475846196) (lf 14429659287) (lf 14429659287)) (lf 11806208975238779502624) (lf 122610245099727) (lf 3522851)) (node (lf 864779649745649808) (lf 44535120453641) (lf 136904835670185) (lf 3424597)) (node (lf 11611234467) (lf 16040714439) (lf 1657386792661942320) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (lf 3020251173) (lf 7583965263) (lf 132507192074449)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 12685058197) (lf 999917878962176198) (lf 17248952513)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 17248559265) (lf 14967038111) (lf 3326245)) (node (lf 3422871587) (lf 114912455614661) (lf 1117024664621220008) (lf 3408215))) (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 15906349229) (lf 5839151171) (lf 1007699)) (node (node (lf 5570207763) (lf 14362001425) (lf 5570207763) (lf 5570207763)) (lf 12148088985) (lf 977398781112287384) (lf 3449251)) (node (node (lf 10671595675) (lf 119860995244116) (lf 10671595675) (lf 10671595675)) (lf 14161633475) (lf 811043) (lf 3375413)) (node (lf 88253503491431971867082756) (lf 58829979639883) (lf 59930565189677) (lf 3490145))) (node (node (node (lf 79790579942186610048679940) (lf 868357) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 186922681647172) (lf 3080313)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311925) (lf 122610245001371) (lf 3211535)) (node (node (lf 14832378013) (lf 138553095848026) (lf 14832378013) (lf 14832378013)) (lf 117111747289283) (lf 128108474425509) (lf 3522881)) (node (lf 3154436131) (lf 12249124497688531386436) (lf 139104396091565) (lf 3391851))) (node (node (node (lf 1417373) (lf 12080701492) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 972894631594852500) (lf 141304224653501)) (node (node (lf 7822230220957683957892) (lf 11275157544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980091037) (lf 1135028616763637916) (lf 3473689)) (node (lf 14966579355) (lf 5839118407) (lf 1612353544361918502) (lf 3490121)) (node (lf 11342766245) (lf 6375989323) (lf 16175194319) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 7583965257) (lf 141303419314353)) (node (node (lf 139273) (lf 16912539772) (lf 139273) (lf 139273)) (lf 1581237) (lf 999917328870719638) (lf 1157563659344281792)) (node (node (lf 1261021641035644936) (lf 131954281152576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 5033730115) (lf 193520355377184) (lf 3408169)) (node (lf 11476983971) (lf 119310502125705) (lf 109412288176133265261609002) (lf 3539287))) (node (node (node (lf 1613957) (lf 12885426181) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 14430150867) (lf 679987)) (node (node (lf 3422773267) (lf 15302008932) (lf 3422773267) (lf 3422773267)) (lf 16711688345) (lf 1794139) (lf 3383707)) (node (node (lf 14698111123) (lf 136353669906516) (lf 14698111123) (lf 14698111123)) (lf 46734143692867) (lf 15369789603) (lf 3506485)) (node (lf 125905692565667) (lf 12175328519692063703115) (lf 62129722662989) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 16643981317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 186922681532436) (lf 140754200363224)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810909) (lf 990912328639266970) (lf 3326223)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 128108474179749) (lf 3195205)) (node (lf 11745435815) (lf 15906480331) (lf 1135039063399366828) (lf 3539307))) (node (node (node (lf 253969) (lf 13422878792) (lf 253969) (lf 253969)) (lf 3557187619) (lf 52232641372183) (lf 140754468700348)) (node (node (lf 47830836371475) (lf 105565196386356) (lf 47830836371475) (lf 47830836371475)) (lf 139100905971885) (lf 6376087631) (lf 3195163)) (node (lf 4362346527) (lf 118211393167559) (lf 132506789388457) (lf 3342667)) (node (lf 15637749925) (lf 14027448519) (lf 62129856946257) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 1105925) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 1080978823360118928) (lf 9445818464107209818288)) (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 1581225) (lf 136903762043081) (lf 3219847)) (node (node (lf 10268893321) (lf 117661166649416) (lf 10268893321) (lf 10268893321)) (lf 97322144410151951708749891) (lf 23622975520) (lf 3162411)) (node (lf 1351717) (lf 8560262142083443769540) (lf 109412288176132714901618730) (lf 3490139))) (node (node (node (lf 319495) (lf 14227767301) (lf 319495) (lf 319495)) (lf 4228243495) (lf 14698602707) (lf 991351)) (node (node (lf 14161191059) (lf 16107315312) (lf 14161191059) (lf 14161191059)) (lf 1540266) (lf 12765696388194831515674) (lf 3326217)) (node (node (lf 4093878299) (lf 14362165334) (lf 4093878299) (lf 4093878299)) (lf 46734412161093) (lf 55531981545509) (lf 3277119)) (node (lf 125906229502117) (lf 113263389532354) (lf 68726792429645) (lf 3539301))) (node (node (node (lf 630829) (lf 1187847) (lf 630829) (lf 630829)) (lf 62126769446957) (lf 117112149942421) (lf 1702428837122228314)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 12953559221) (lf 121510733455517) (lf 3326229)) (node (node (lf 2080595991) (lf 136355548954736) (lf 2080595991) (lf 2080595991)) (lf 8412670170696942895236) (lf 1044961022799544484) (lf 3162439)) (node (lf 26940786663461) (lf 14832738501) (lf 1957999) (lf 3375473))) (node (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661834773) (lf 12618104422856248573974) (lf 2097390)) (node (node (lf 118207768879251) (lf 119858847760436) (lf 118207768879251) (lf 118207768879251)) (lf 1581121) (lf 52232909938767) (lf 3522845)) (node (lf 4362346521) (lf 1646665) (lf 136905372803273) (lf 3342673)) (node (lf 58827026554915) (lf 14966972619) (lf 1657386792662171728) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 6107603027) (lf 974947)) (node (node (lf 1204243) (lf 13422362641) (lf 1204243) (lf 1204243)) (lf 2039977) (lf 119311307448473) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 131954818023496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 15235326147) (lf 6778806339) (lf 3326251)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 62129722712141) (lf 3375457))) (node (node (node (lf 1368199) (lf 14630469637) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 14698569875) (lf 25233924214)) (node (node (lf 945840594210685075) (lf 16912621692) (lf 945840594210685075) (lf 945840594210685075)) (lf 1392794) (lf 121510733439131) (lf 3260685)) (node (node (lf 10478020867438799962132) (lf 125358956118106) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 97926090784102505085681668) (lf 13134568224772871192612) (lf 3408193)) (node (lf 1368103) (lf 7315497035) (lf 139104396091621) (lf 3457383))) (node (node (node (lf 1679505) (lf 10201653272) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 121510330671253) (lf 208915598884924)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 12685058221) (lf 139103053717661) (lf 3277079)) (node (lf 6375596055) (lf 4899528771) (lf 7449665575) (lf 3375433)) (node (lf 1333091880732508196) (lf 1695823) (lf 7584211023) (lf 3482023))) (node (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 1387141674136125460) (lf 122610110881991) (lf 17249050865)) (node (node (lf 14429642899) (lf 136351522422836) (lf 14429642899) (lf 14429642899)) (lf 1441187619047604256) (lf 14967070935) (lf 3178789)) (node (lf 1335331) (lf 1477224663142154308) (lf 1117024664621449416) (lf 3473749)) (node (lf 11745452195) (lf 16040845519) (lf 1657386792527724592) (lf 3162491))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ec54b4a9f8ac62a763dc8a9b8d5e2a663f8863e952f22ec31b88a10a3a07ac4af87f10d5e1ee42b083631152120614684810cf12a463d788b30a3a2a4429c4a9382ee1452548c8b30a3a065c1968a9111420cec452829f1176257c3fd86ab0dd21fd435387a30fe21abc3dc8a93152b175c33b4a938c6e15841ae836306f20dec454842f092a224c14b889d02ee145408884eb01d2123a548c09d0136025c2bd861903e20e6c2eb81bf06ba15943dc86af0fe2257c14f88ba951f19fc30d4a8d8d720162545c51d0ac12a2620e8a87819e1122542c33b0a712a0e4f8853893071a4c4c14a8186c611c253eca7d0ff529fe30d88b694fb27cc2244a7b858e197a53cc0cf04fd29de19d853913de111a3b4c8010ed129d618d83cb06b129ce21884ca940717145014a718cde19b426f8a1c93eb0bb44fa4a6f87aa0f442a94a6d87ae0d62535c05d00be02742ea861a85d70bac2e485cb131a01b4176866e85d719ac33682eb131929a60228112931b136c4c649f7892a27da533c6390c8a29645044a6583ba0a0a531c4eb0cf12986509863e8ecb1f7c3b24a5f8b32154a52ec4ed0a21296e42385a3108529664f287f294af1abc3c284709497151431a47898fee1e22522c8130f0928fe4e087ac946f28f442147378d961f5439b4a2b8c72289e291882786c61582000c001109e03a45158a27105e009401188270c460a04394c72914531a944e7c7f30c8d209e14b828d104e06fc4e74a279452009401180210c46289a514c023004228a45274a2b905628fc000884f0046008451b8a4e94531ba435587fb0c8527ee013802114891b3e0138023089d1a8e03b86a30d9d00060008295105618a4012802300420a0439486a50dc627ec0894a2785021ca435286e3149d27e620785148dc31ee4409875e800328a40008a2b13f205dc01380230042044c37086e30d5e1a943c8877b052a20ac5138a4b0582214c337844f106e135441f842509da12d2525c2c7144d28ae52581771455292e51582951056289c1638a4a944b28942274a538ef620243d04a299076009c01180211452124c41b829b14a620ba52ac62f0895292616e866e945327e4524883b01d2009c0118021145220dc529c17702261b8c528c6a50ef6113a514c023004228a435486e7149f05dc0894a29885e122c1ae802700421d941c08a28949b0c641b94a4b8cfa214a524ca2b107603a40138023004205dc08986e30dca1a94353877b0f46291c4dd844f106d291e2758510948b103c1c24a4389d61452520c12f057d28e62e0806c85d30ba433747158d5a1c52388c7f70e2128a65148832945b27c44df4001800228b451c884e947f0a3c4174a3d804e00944e84a3b869e154a50ec5c5143928e60118021022628de37486ab146b1fec3234a2d80020a544158121145928ce4b1877c9463146c2b04a2f8a36159a516c1dd144d28ae342882e9453009c01280210c9e0a7c14d85770ae2209c417884b1086096428d81e50a7a287c3874a27804a008c0108113050628843714a258efa145c511c6a70f4528864048728943f20243d74a1d8b8e01b250dc7a90dd128664e0879e942f15dc3274a15869e155a39ec8130e79284e35387f48ddb200437647138fea1fdc3a041dd85820ae2000c9cd000205dc0b5882f03ba0a6c42741dd905e009401180210c72190c3f987f90d4a1aa4394871314260a3c415828305820c2414b824b03b9284e4178121060a0ae2508c2dd0571283e34986ed024507760ee8826941b0b8c15c4a0b8c72190a504c027004610742254a078d521c4a502c5cb00d9280e26e866a94031fcc4ffc809100d27f635288070cbd27ee0bb89f9853620ba4e2c027004627124fbc42f0915273e012802103c219144e787128e631ab439849f585d601b24f9c6ab0f0127c622589ef8f661f7c3bf49ed850227ae3c089e98f521cba4f3c76113cb20243bd49e393221cb24eec51b13b927862b089df93821fc24eec027004a276e29e89d9933619124ebc7f50fee1f6a4eac4ff091d274e1b0856093a3146c29e49cf8fbe1fe2386c7ef0e1927360df881581d20a32377c1bf05190146340866a8003055c0288001102a03cc36d86970dde048a4e5c34f07411d9e355876693930d9c23883eb0ac11d6e3f7875a89ef18ec21284f7138f0d9c23849c5883e112a4ccc9990e51270e34082e90cd9270640987b8937f0cec29e49bd8a3614ea4d2c3cd134926ee2178493091126e611681f8936f0c3c1de83ab068226d63b488010e9926ce2ab855507b2170c03649b18a3a166c2c749af8a3a168c2c649ad900a1f1640987c493571a0c33a49a9879e087403649a783fe0afa4d2c3cf0cd5268e0fd82ba934314bc31a499f8bce267633f867493371ebc4ccc8090fe5265e3ef87be92d725ac00449958a0e19ea4c9c12f0995264635487b2931f1e14357877892fb00240d2897c931b1364036498b8cfa19e2363c6c7131301644c3c6970d7526162ec856293071a44004498181a225fe004897d80b21a444bdc8010d7125e60fe82b68ee71dcc36249778cfa19da3b9c8010ee525d610e82b692e707f417282b692e316b44b7c2c70cb925b631d856086d70dac1da832a92d701dc34a88030d8d25a6363807692cf030405f49658cb6258e353880a92c303f4245495f8c6e19024aec0df08cd) (ReplayFast.packedGroup 6 0x2bd258cc6390132025c58b889315eb047c0608af4962f05dc32185111447288c3fa4b1584b2078a588c8a909d62af44528b1116270a844494b11819e2bcc3bd86a50f420a6c44e8b0d82ee1442585c8a9114a13ac0748b0b11762c3444c82a11126033c14d8af3113a1dec0bb86a50dc60432587c41d0c7211cc54dca9b0f092c36585829511752c2e07488a9083a18e423987850d5e1fc4584ca0b11512c1e52287f0960b01e402d80bd02612c0e10082be960312e402f805b09c52b2e459851d0d2e1934565853b0f5a1abc3dc8533013a026c04b805f104218ec34186190bae15841ae8363114212741cd8359063a2bea565c59b159622da57fc2590bf12bf620e8af98676111a578c6510cb52bae2bb8aeb114129fe20e84468f7f103c3d9c4ed0a191aa634b88b30a3a1efc24e88a50f6615dc45b859b0d511ece45987b30cfa22fc2d18af08f671efc24e88a50d2e22cc28e8a7f0d5314ec3d986a90efe2bca545c6830cf128b655c88be8f7f22843df84251156188420d88b30d2e28b44528af9151622da57cc4a11126228405b86970a6622cc02f805d10421a0c57c85d509aa11a41aa8afb863e18d257cc51d013a026c30d86170af2175c44a804506c615843dc86af0ebe1eb41c0853b065a168c23484d5117d2a2e4598697145a229428e853300be01742f68a8a8f7f22cc34b8a2d114a1474299805f00ba1efc45b8a8b8ba2166c207853b0f5e1a943ec8a8a95530a6c44e4a8b9166166c236807d00f22bc42fb867d0bae2aa23dfc63b0d2e22cc04e809b0d060d8c57c86af0f5a26f42cc85a30c2e22fc2eb8ae3151613543df88ab0d5213b43c5847095f30d8c341863b116614743c287b908e2158427585d70ce92b2e2d18a7f0d1222fa516c51d145902de34b88b30a3a030405b88931596229457c849b094622a44508a2d883a0cec5164af9917622cc34b80b711262b2c45280c10a3a2be4454849911420cec4df87af0f661a9435487f30efe112c310863e95f322ec4598697016e224c56580c1114a2bde31c8af58c7e1fcc352877b15e52b2e0608acb117e1474250849508b622ec45486390c7e1fcc35287af0a7616642cd8ae795c622da565c51d0ca2168c56588a50942125445d88a90c722ba2565c65b10161a9c3be87b115e62b2c45440b795ce02dc5784af3883a1122578c8b30a3a1a5c45f86510a7625964b287b095df1a0c45b4aed82da1452575c05f00ba14cc2ea88b30a3a027404d86170c76175c4134ae993b214ea56ac05907561da435c40b795ce2b5408286971166147429980b7145222ea05bc05b104219f405b866e95cf2b5445985990b46166c45f8ae1116d2b961db84d095c319fc3364ad591662b842d188bf05c62b52571c67f0cd52b5656a88bb0582030434b88990e531ca41414ae195aa22ec56ec69711661474514c53b14521eba56ac2c1020a14cc459805b10422b5456e85990b3622dc56180b788b6039400b8019016e1d1e29886348d5b1ab43a34adf8ba219aa56ec6971166147429d87b30d521cb456cc2c101820a1c141889895ab1a5c459851d117e168c568880b0d4e1ec429d4661883a1124519866095a705dc0864ac183462afe14f889492c7258c3d84aa3881e17da34dc40f0bfd1a5e08488bb053e2afa084ca291166201c34b88950212068c44c82c115a22b52084c697112a068c44c81090526224a084c697112a068c44c819705122b0445d869b0c721a5c44a86450ff61aac37481a311320304147889d0212293a34fc3390a71042634b88950346226434d88b3158222ec56986390c8a1fec35586e901822b6422d87f50d4e1e8c403853302121a7c5514adb884e260a34fcadb0a210b5602c86bf0d3e1ccc16a4adb80be017427586790ce219fc2e84ad9821a05dc5664ad785c62262568c65115a12b4e560869b0d2e22540d18ad311312b5617188be95a711b414984a88d371a5c44a81a311320a4c40388b31546065c34b889503462b04454869b114a1dec03e805f00b6208456980c101ca006405b80b5076e112420f88ab09fe1342569c697112a068c44c8197159d1a6e44988a9112a22ec24888a10c8e1fd43fd86a70d561d043d186e90d352b462d1865c8d37011444c8857011a0a3c44e81770226044406080a105120b0417d830102ba093407986dd0d361b2403b84050a2d2b3e1718288959b0a3c44e4acb893212544508a8511492b2628e85a5067a14e253fc09d013616642cd8a7e958f215c40e808d018a03344bf4ac585c619ba561c6890cd52b0634b8abf912a068c55ec29511312aee0bb889c957319f43354ab7892e124c450833b11492ad628e8ab38b3614e2558c17101960432557c0090e161a564018694955b05d4363c6c700ed25ee02c897b0e112a46107820b06011a5e459851d152222dc2cd85d90d2d2aae16e866c955319d43358aa589aa142235dc6e106fd1a5e3d78539053e22ec31b863f0fe21fd435786a70f721f6c2b185f90302082c0ea877b10ae207404686370c7e1fc43fa86af0d4e1ee43ed85630ac217dc2fc830d07820de455286970d2a1aec3a7800900b20cfc063842308912a9611788570e160722548caa515212a9e2cb858f077e0eaa552c8b3100e19fc551c8bf154319442d1865a952f13fc33d4a919166027404d8a910b32185c30d85d70af2)) (q (ReplayFast.packedGroup 6 0x2e7c01e803f05192e7e0458b9d8a0e19e25ccc1a317322c7a5cdc88b01150c9e26584cd064e0eda362c8010d892e664f1827c972f0c6c1db4b958ac22e4e51f8538972300ac0a48a1c962318c45888470971f01dc07886cb0faa1b7a4f7c44713de14f25b6c63b16d9279e19d837f13ce111a5c6c809100e2a844594b8b84b217fa5c4c5f904b22aa25a1c09d012e0d741b18b4296530d8c31d8b2896cb12745b24b878cb628cc223477d8fee1df25c2c9ef0a711ec63fb87b08dcb1fdc3724b838fee1d8a5c0c67f0cf12dfe296863496fb10dc31a4b7b8dde159a5bcc51b0b5a2a125bbcb4711652dd605c82b896e72b642b04b718ac22dbe2eb867a96db11c42b08b6b932e1e2a5b4c5a311652d9e500864696cb15c44e5c09d012e272a5b1c67d0ce91f763ef87dc96c30d8c207837e96bf18fc52c844696bb10bc31a4b5b8b7e027404d868916b315ac30d49e9885e121a3c0c78113d209fa5abc59b16a9110600b801b08810426459859b02122d5628e853a8d931b2403b4b538bae2cc44134b3b96762d1a5a8c12105711a463488678969f16fc5704b4d82ee1444511ca230c8d2d2e340867893fb1a444fe86789693145c3d3c7a90f4d2d1e3288b458b3a196a5a1c39911412cde218863493fb27f402f805b166e19fc27384e908620adc03d805d0402064c31a4b418b3614ea59fc9ad0b1d2cde3488b33963a19ea572c019025e2b924fec669117e0b04348867b13fa22ec45986370ca22a9659d865e93fb01f403d86830bd51a4634888bb052a27f4552807900ba016c17982b9097a04c400b807b00ba2c2610082b695d72ce428849fd8d221a9e14d88ba8d4b0b0432f46918d22201c35287f30d4e2c22348caa5117e1a4445b89fd0cb628662ce88b293fb2a94357cb35117d1a462758aa50d221a0c45d8687113a1a9c4548639162e224c03c807d0a1212f402e805b05260bcc15c4691954a22fc35388a90d2213ac4fe889d166622ec50c856b115e2cfc59b88050d5e1ee45754b3f954a22fc1638abc9433027404d864f0c32128424e85d71662224c450817706c618ec2888a190ac12cce45f809d013618e433b85d7166222cc3288b330c36166459ec65b1677201c35287f30c7d2cce328863914161fc43f986af0d4a1ee440385610cb60d8c5994b39948a1e7a59bc65f166b194445949fd917e026c04c830905360b0445d8a0b11661fcc32889fc9667168c450856d115d2cc629188b2954b1a9c348807d00f22a92597c9c110091f5e40987d69647144432f86ab93fe1e82353c05f00b613fc27386ab0d4e2c8c596c63711751fd62f586768d4f1a4427586ab116e016c02f84ff09ce2c8c45d87af1142124404e80970d4e19043f886af0f721fd45958399069e1602595c8b706ba2ca64598b278bb2148c2b047f5852e0a7444e8b1711251ebe5818a230c7d1a9e35588b70d22016c02f84ff09ce2c8c45d84eb013a025c24883a1073e0cb41a7835d115e190428d87f10fe61fd435786a50d4e1ee43d787a30ac214e4592c5ef0a192c8e33e8677163b01f403d85ea961703045924af58b3622ca56ecaf50f4d2b662ec88b28dd30b8c15b46ab80b6017c27f84e70d2213ac04e809b0cfe1aac570861b0c2e2b642eb8b0b0dd11c9e07e89f68dd322cc291889d085e01ec03c805d00b61ba445d84930ad615dc2bc88af0e4e2252374c42f162e224c24a8b171126148c31f87f10d5e1ee42b0835d12c11aae59388bb0c6e016c02f84ff09ce16642df88af164e22ec56e805b00be13fc27385bf115e2c9c45d867f116614742cc8691085e027404b8b23163a175c32087f10fe61fec35786a50d561ee43d786e90ac214e41ae832d073e122c23388a101d20454060837b021e224a593c05b00be13fc273867f0d22124c3278b238c0219da56cc67f09fe10bc04e809b00f601e402e805b0c3618dc45d856b0c6a2c6456c4727964622640d187270d5e1ee42b0835d091603fc31a8ad982620afc0c982008e4f1c9c3d6853d15b22c9619684669647017c41082870c6a119c18f835496432c6431a4b1f834626f2585c4ff00b6017c273867f01360264585469180be016c34884ff09c52c7604e809b0c32199430a4b1b819e0a02581c40f0a191ef63fb87bc9603033c53eca7d0c892bd634d86ab0fc11a46580863500f201f428484bd15ea13ac42d88210d222c0c296852f003a0a6c254811d023202fa581c8a511522bd427588af131e22845818b1b0c9a22ea58dcaf50c7a0a642544b19802e00642984b118f0e20243f346918c6a227434888bb114a22a420e807d10b6208431d8b110a5a14bc1ba801d16322284253836308e21e14357877915e6030407a80be9633027404b84a30ae2224c1cd8177065a111c3bdc77b0d4a1e842884b11914a22a4457898f11421934581498f8c7610741b1833b08e2263c2234b03813a025c34986b9864a0c7c1cd4693813a025c03e885b00be20841ba835907351a4645288a90c7218fc44e8639083a01ec02e87f10fe61fd435786a50d4e1e143bd87af0f4611cc2388af3088e143428880a1061a0f040ba8b031166215c40e808d02fe14bc00488af0d22042434989bd0d72169c02c4b0b85ba0c2257ac8a511522c4445d8b0b09d62c6444e8af51126282c3f986a50ef62bcc067828f11312bd631c8099012e) (ReplayFast.packedGroup 6 0x1b5c3aa4c0b829a138a604c523180f0d8c5b64c058b422a32601c43306920caa369c6d30d79300604a80910a292f1e3908bc7096922ae45580150022004c3c84bb9868200243aa4315862a112422380c906f20f045dc4bc788e6146c0ab8749024609bc34c86f097730d043a6852713052b0e19e8446911f23dc27688f49117249c2768924910f1df43ca4883884a11ca43fc5050a0e005243dc40d080e1b1a43bc937127219442ec858e87230e441ca861490e7059c098417b82c605ea437c5cf00da21ae1a8855890cf0914123819488330fc420c486391a62e2c460485f8ca619444a0485b8bb2163242cc0b7115d215628d85a30a7121063ea87971053147429c4817902e25442d1894a9043103c0228382903705a408148178b3a16b44a4481388ce052c2304809886a18d2400c18d1001200e0bb8300900308640dc47ff834226f23fbc63717711fbe4fe8ac2803b213400e47ed907a1fb23f5c8390fd51fa641887e88fcf21543f347e590a21f923eac8490fa91f4641a87d08f5320b43d4479b904a1e6a3cbc8450f2d1e4e41487928f2321043c8408b9042022a3c6c8210f191dc640f8770807700a401d4031903200c239dc01f0e75013e014804e8093023c0244047811e011a025c08f009501260198048808f00cc023404b8066012a045c81b0115005600a808a8027004c04540118022022a00ec88700391fb643b801c8fd721cc00e47e990d600723f3c88f00391f96445801c8fab220c00e47d190de00723d4c86700391e6e42f801c8f2f21fc00e479390c600723c8c87b00391e3642d801c8ee3216400e40818102007203fc07f00390106020801c807f00fc00e403b80760072018c03100391cee40b801c8107020c00e403d807a007202cc73b00b1002639d80088e3f1cec38f47078e761c1a35bc73b0d6d1b5e39d86d680ef1e6c03b46bf8faa1afa350c7d50d411a763ea869c8d331fbc34c47038fde1c0a36ec7ef0db91b4e3f786d28d6b1fbc35a476b90061f423a5c8030ed51c6640187188e03200c38046579002195a38bc8010e2d1c2640087088db3200436c46f58fee1bd23a4c8090fcd08564048214831320240c4472190121e4a368c8130da11bf640987908d971d24365413f8e9204fa058c74901611bae3a486ea862f1ea418b46fb8f521e5a37bc7a90f19195e3ff86568c631fb431846f58fd218c2368c7e50c611b363f58630878f1dc41e343178e960c5a10ac7210429062637d81888d971bf40c4413f8dee04fa361c6f5027d02c636880b080ef1b3403b46bf8d9601da02cc6c300b11af635e80588d431afc02c40098d42002234ec69d00111a6634c8008974f18ec5e34b958a362e524e4c63b13912b9621f8ae49747146c5d34a6b813629aa515c5d91455277631b89dc84bb024c12e4179812205e206ac02301a9096e049825a834f00940d341a9804a06a2079c03501e503c601a80f0839300dc0e4436980720da21a0c027068126de01389b6867f009c19f404980420122023c021008d104604a84108097008402540d38046034a4d7c651135d29b604e8ba2949b010452649b9805e29b220cc09d08310dd6020837486e301041b8437380820dca1abc02f06ad105604e8414882f027420b40e38056038a072c02b01c9039e01580e684d7026c1354269813609a2136c09b04d9013e01d804e840b08144dc417b813205ea081c03d02050d4e0178352837b00b40de417d813205f20e9c03f03a50d66017835886ab00bc1aa435b805e0d6a0ddc02d037506e601681b897b700ac5ed4b9787962e5a53ac02f14e92ffe0bb82fa97fb05342748bfb80d60bca3efc61307e6186a3e5c7df0f95201e40386428e571fdc3954bf98fe61f1e40487c6900f201c3f94bf782ce0ae2362c6c500ed2fd610e820097e7100c28a4bf182d6145a5f7c2cf0cbd1b0602c879b0d812fb6212847097d718ac29c4be98ca22f9e2ce865c97cb27fc3c347638fee1d8c1c147378e6e01da34ac69500111d4e3cd8752930f096c02c89870e452f8e02c833f0d7a1d463f7875097c30b0415b4bdf8eea1d3e401874e97bb166c4954bdb816a05040734bd9831e0ada5ebc52f16112f56329865a900f2024403865c97a7086415b4bd188221dce3b98076979f065c13e4bcd86ba2f325e3cbc70ac12f3620183988faf17dc3dcc7d70f712f2e291892a979310944934bc78c5611d25e2c5f90cba2f0e4ff87d897830d342a94a3980ee1b1435845cf8b8628e22e6c5cd00d6173a5dfc0bd16412ef632889b097771944495475790021d5a4d2c06900ce17423c2c4c9044e050c4d2806c8e7b1cf43c24bb986c618fc5838476976f202c3d1865f176b04ec2884bb3848a08025d8c61d0c52190c4cc827c975f137c26e806c975b13cc28a83e108e12eae341864e9753103c2ec859d0bed2e9e31b864113be159a5d1c3d5082929de28d8a768fcf1f9c3184b9f83561552240cba30d0612045cf8ba58bd219da5d1c505133d2e86015802f08cd2be620f8af8942f125c50b4b938ad6156a29fc42f09261192240c68313fa19bc1608ae30b322d6c45788b30a3a0b8c44c8b930c02193c249849b092e2adc34b88a51126228429f80cf09021edc398827e97271a0c33b44818c4618b42eb85e70bd22e7c4fe8ac316b612042cc88af037e0cec5c98562973f))) (q (q (ReplayFast.packedGroup 6 0x1e00588490a4614cc40f881900c2007c2b08d531aa2001c0c3818503020a046a68c2d0b2e2a341f287690d8a0eac0a784af02620ae26a6c00f001a002c32a8d4c9aa307546a8870b0391354e031800d04562c226a8c00b001e00340ea881f003e1c0438c89890352339461686290caa0a046a6c7911a4a20e414e80cf0f35352e32187fd0d5a1fe44cb87f31442003c005800d03aa14cc40c802f003e00b46a585990ab2156c69385190aea007442488351a8216842ec87e70ac2158c1af8d450f52353c11b81c90e161c0434a81a904e209f211bc2371a99353e0c3818104f925ee4bd81c89a9b08bc17c4d4b8c861fe44cb87dd0fe61f1c007800b001a07546a5801d1a9a1f9c4248d4f0bb2148c2fc858f0ac6094412b818503921c3438d8ce49a9f003c006800b0c5219543c88d451a4a1ea441c8cb9053a20926a6c00f001a002c40386510fa9352e007800d0016349c2df88490fce19444034d4986c610426a0c00f001a002c6a04d478bea0c026a2c02b005a2b3a6a1cad10fa935062ce87d49a7f19446544d3d8ca6197a69dc41f089134e612c8d37881e17f269ac2c3033e09f2058c0c90161058e08f8163091134ce64b80469a6327fc53d4c61833e3182618c2c5186134be16380cf04fe1cbc39589f3101611243138a7a98cf13cc6334d2d848a0afa695c4931a3d33062d68662988f033c623406580c200bc015806508ce330421884e69967068c65947358e9a1ac402480cf067d0b4e09e800b001a003c3f382f7103e007c2cc821305a61cd436085af109a1a2c3364d298146048a64fc2cd193d349e017802d0ade156a692c02f0056348e26a8d21886211a2399c2d30d421cca68fc42f1741347618783aa85a31a8439982d09a371b443f84d1985ba0ada68bc81f1032007c0ba816f10f509ae120826a9a2b0bfc09d82f89a270f0453f4d11827a2bca687c1a5058609f229ac9ff0cb627943a48535088d34360b985169a17068c574408b8bd2179c0454d098a3e14844c14c478346311c1404cb3867626fc140862b1965341e12c81de9a0b0d8c681c52312d931f61ce8c7d074134060bb877b151133fe34287e899fb1a1433c46ab8d562c0a67dc5ad003933e619e833512fd33de368880487ef0fdc267416382c605f2540c63b150125b62ec896c99eb16e4164866296ab06945aa4cf380d2019c2ea4b6b8c7611d45b5856699e31b841c1432386460fbc1ba4cef86ca0d9c4b54ced85de0bc40364ceb85ca0b9c5d7806d07b219aa674c2b904360afa673c5f713ae1902672c233030a07e2671c2590bf9338616381a319b1337e57f8cdd943e1f6266dc2cb02e20c0266cc7b10e56335e29d862d04f933561de833e995f32bc29c497d833a25f2669c2cd0b721972668c52104de1d22666c03913123332667c27f13d61122666c3e9199705844b44cc9818609c413f4cc78aea3316026839c930b148c4c24cc38026005401e4cc1805600bc2354cbf87f62932613c599184d32f620f84b4997702cc0714cb9819e2666321899904fd1e3e375878e996f27cc3184cb587160c641aa4b5783462d5a659c9eb089532c619680c1089532be4c886cc83c300cc01b887d03460782656c095012617f2502c5c9140932ae01c803508e932a62918748994f01643bb4ca586c6328e2b0862b08e132863d18bb708122a3264fc5b50cb931be3be87890f4e2bcc6378c368d571aac32d4c9d82ee0bfa64dc5270386158a64cc31b07960d5264bc6b50d79325635687aa990332041bf4c938a1a055428b4c91881a0f142fb4c8f8a521a62646c1750a21322e217849108c132262aa85590ae20d4a643c34f08cd321621384709907025443d4c81948a1d7a63fc41d08e11e7e37e879e98fb0fbc20b4c7b893a318a37cc6f9099131e621f86348817102c2cf85f698ef01141c046f982ce133a0bcc1790d7e1be263ac141016a038a639c5b90ffd31c644c8011002a004c3d44c6f820e1442636c045022131ae00987e48da71b4c06a4c69901e1e9c28840ad88ee11c405680f081430284214847298cf101428a400180460084000810e98cb0d3c2ad4c63869e1182630c19912fd02a621480a908e5317e1a4846098bb10dc24d8c1898b7108c0648448989f1b14627896898b30cf43634c57819a044a62ac66f0cda172c4c64c5382ee230a628c1a10d8a25a46288c4b14f9314606680c5189f2a3461f8694989b2a1c625c42108461a52623c72f13e61cb44c88c46989303440648a8d0d7a260c35a81c3009207823c0c78115e5311e19d84470c5626fa621c6430fe627946214c458d8a2a3419e844e98871b143648a8d187e1a64620c423019229f261fc4210666111a61ec5710c9d30ee24b83a0987317e42fb824f10f530de20e8472986b05bc17d4c33883a1bd2618c0d104fd30be00a8011007d30b62c783bf0b2d30ae0228384985316bc20685f68f0b19bc33587850995309e5aa892a984b0fdc5cb4445850218ac222853c93db033c4f68a86984710842118982885b10b434c45bd8b7a01643e94c218926193a60fc177022130761bc850c9617287c510853d16160a0260dc42f092a306607e8488982f07140e1896a982b12542304409881214320b5c16b0611304e12c82f8982309644014c0f92a2103c48e4c0d804600941404a5794ae1fc236bc34101a6) (ReplayFast.packedGroup 6 0x1e4c28d895f0ff2265c3f88a4513921fcc50f87fb0c76207c40c801f08ea2e8c2b080ed01d6071460b8969066a0c5c3a58539077e16241d7473586c60cec63b447d80c60f1419a87351ac2356a045c6ef0ac5018e00388450346287c5108b1f13a20a0c1408213058a33ea030c061001e0034005879305a620c403184ff1ad619e433d85d70116349c00e828d01fa1e6c3a1847d058220b65d982b68e87001c422800f001a002c3a0874314261f743238aff10a216b433e87e688fb003c006800b0f26200c12c884d1ad6022c33d40618016003c006879100c235ac0988a6508fa20b414a8d450fca1f9c31b865303ba201a23ec00f001a002c3c98007108a11f44f18b1e94cb002c0308d6b0262003c006879114ca1ea423e872f144227cc3f9864710a20a84695879b107235960678d3a94cb002c007800d000e21146a28d6488fb003c006800b0f26001c4228273034611f41508d2b0f3620e40678a6499f7001c422881f003e0f1419a8d61151911f6169800d08fa074c12182be85a7001c422851b001e0034005829b051e0a5c3f287a90f2618dc68582d319f61fb26b5c00d010a04046a64d1f8922347a67dc007108a003c006800b1ad613fc67d4d6b800e2114007800d001635ac6b2cd650fcd35ae030800b169621cc50842d3800e2114007800d00160a6c3f286370a360a3c3d482970f26342c0d1895f0fe61fc452287f9132e281c51082990f3611b46b687911ad618a45d8865305020b041694d6d800e2114007800d001635b42818cfb969619e43f3868719f535b6007800d00161e4c00388450a36040c14681bf1a4e158c0ef86770be21a1c4264d6b800e211428d842519a21d2413884ed08e603b440f8819001a007c239847101d233bc146822b03a535a616780cb0505359e31c8d549acb168c3ea4d63819e113a659c1a3196618b44df4d619032007c138826f1305357e201839a9abb17a433d4c498c3a189c5af4735800e211419a833d0346207c40c801f019e1cd4624820d03c9356e00388450346207c40c801f050234d40678c489a8734bc3178a8680cb001c422800f001a002c32c82c700ca127441a8d4302ee203c3d385110a2e103c5318683109935660748007108a0034005800f0f5220c431c8a0b0fe61fc44ff8a451aaa1e446abcd250fce0b1c6a14d55884a13b42394d518ca629ea6a5ca630a21349e0068d269a830fe41db496d8cf6181433c4849851a0a640814007805e00b400388511a82212442685bf172521266a588311a8221240038851005e00b42ec896d0ab6155c2cc86331aaa0a7c0068d5103a53556006800b001e0a543d4828d05420a7c074879b0f2609642fc87db0dca355c5d08d549aaf003c006800b183e01143e8849d1aab20e46a9c177019e04324b6cd411092003c005800d0bb2148c6a58831000e214414a87a90ae615c43c9883504b235540e9828d05421e6c0228d53020220f41b1840f19e225b26a9c00f001600343cd80e91aa6040a6aac831001a002c00782950f52096441a85d9010a354414682a101d21e6c08180451aa734ac41c80cf021e1b9c3ee8d369aa3091c4bb4d4b800e0a6c4284d41800e21446a0884d0d060a7c6a84d41801e002c006800710a20a7c3c987e71a820a543d488490bb2194468b829b0fd1349e12381d29a2f09641638bc48c7b27fc39f40c38c8e1fe43ee8aa2800f003c006800b000e1e4c31e802f005600a40168637018620c46a5801d04b219043fc87fd0fba265c3568d270b3215642ad85190b0e21242ec85a10bfa15842b1840306ba06fc0e283991a2e0b04144828d02320aca68bcd170601349e007800d0016001c3c986370c821fe43ee80c31062352c00e82591a4e17e26a5c849000e00ac01686470fe627fc6a9882d05120b046a58d509aa7001c32387f313fe21240618831001e00340058d510cfe352c16387e69aa3003433b8679011617a40b48d4d83a60a326a5c00f001a002c33f87e715e3194432f447d851a03f415940c38c6e003c006800b000e1e4c017802d08fa190442687f30ff21fec4cb8a1b1a96353428c85610ac62124578855b0ada20d41af8361037e0034005800f051e1ea440f8819003e0a3414c80e90f3601140878111018605b460b4af193fe003c006800b0b3216fc5784d4d801e003400586370c8211f442687f313fe00bc01685590b3216fc4248af195e21f9a6a5c47d109a175c38dc6870ced11f631b800f001a002c32087f9132e11f43128d4b0ac606fc14682991092194432a87e70f222d2c27f881a88fb003c006800b1a4e3544201800f001a002c00387930c6e0a3c3d486410ff2265c64d87fb14361f743f987c70bda18f4017802d1a9a17e412a824f0e36155c31a858708fa148c3ea447d8836207c40c802f0052007c00585610ac61d241ae81bf04e20e64146829908fa20f4081814f19dd1c6e64d8819001e003400f800b0a3215842b18849037e076c2c7858d051a3394189829901d21c6c34c879b0186043a6a6c00f001a002c6a64d518c6e003c006800b19ce35362cc8d410fce2aae3408aaa800f003c006800b000e0a5c3f44d4b801e00340058d278bb21f52003c637001e002c006802b005a190c3f987f914421f1c4cb8d4b05820a243d482c705860b143f388490a46349c00e85d9000e158a693c5bf1a4d)) (q (ReplayFast.packedGroup 6 0x1a9c44e41c1849e07040f14c4981be1192538c65113fe2794313844718b603445388662985f0b7c170806c97e727045228ca297e3166c5424baf885e2eba5e6c52f0ab12ebe2498460885b0f6c0a6806c885710ac2164ba385ca19b25d0c66f0cd60b9c3c8413b88121434288840502761b1a2a0c027004a1502539ca2113fe279453d82c7062e316c3148651176231246188a7184220b4c1e280590fa616ea532c64113362ad252cc0db01c204c21fbc43107ee29ca527c0d1191a294c57940bb8176206a50ec89300260054008879a86470e84191839c940b052407149f58bb223ea4f8c67910360a324f1c2570d8d274619680b788d202dc23049b3861a32124d4c07b00f201f420d843108e213b4455497d865a01ec03c807d12fa03042348431115626362768b4c92fb191c3fd8a1b02ee04342378b4c90df0cb421784690182044c645837b114121462cc85f1109b19c41608300800f001c6754845800e33b241ec007198520e60038a048f0b001c3c24835800e3152418c007185d2096003886e8103001c040407f800e01fa01ec0070079020e0038082807f001c01f4041800e010240fc007175d173e00385ce9033001c5384791800e2872175c00705d51d8600389f48e87001c4c64737800e26a239ac007136501b6003806c8da7033c0bb806302263134359804a87b30f641aa4607893e038a2c4c5ad137911f61f18cca877f0a2415481ba862f0b1c33142d3867a0cd44be41a18342066c4bf424d800e00fc01e828c80c70674137828080572964225400b819e002a014c67f0ced007e32e86250a75003e0b28102801b0594098400b867627c465940078016003c006802b05221ea41698831053e1f9414e879b005220e4003884503aa257c3f989e50ff6286c51080cf005e018c6188a51000e211440f801f067a0cec4c486b30096293a031c0cf000e211440f801f0c5e112c19e833b066a35843588a8d009605c4089402f85860694141402d884a13b42384029805220d4005800f001a018c3c8802b053a1e6c169883102ee0a7c3f2895f0ff61e9c3f989ff0c6e0a443d48b170a2e13ac207884d170200b2014c00f001a002c0148d1f0fd900a6005800f001a018c3c8802b053a1e6c169883102ee0a7c3f2895f0ff61e9c3f88a450c6e0a4401780291ab2109427684710a2a0d74201839b00cb07ac1464063800e2114007800d001600ac14f87e512be1fcc4ff82910f520b4c6ab883080c30dcc247402d9aa21f9a015c00b001e0034032802d0fd610c43c88007108a1e4c01582950f52068c150879b0836018441e863b05a620c440f8819005e00a400f817709da018c27b8d5508e22a0407580ed06ba0d943e88c170da612743d1839d0e2215dc0ef82590039018e005800f001a019401687eb08621e44030883d09da00ac150879b05a620c40bb8aea805b003c005800d00560a843cd82950f52019420d8061107a18ec00388450f260b4c418851b019e018c37187610f0e1e843dd873502ee1f4408686d308de13ac5b8402b80ca106c0038845001e003400587930a36018441e87e512be1fe44cb87f1148a27243fe86ad0ff6286c50387f313ca287c1698831005600b412684ed09ea1e44218883908fa1e6c1598177062e0a2423782c1021a200c06683be849b019420d800f001a002c030883d0fca257c3f88a450ff61e9c31d82d3005e00ac0148471150211cc1ae87d101d209343f58589104a127c1cc811f08062fc22c4c00f001a002c3f2863b162e20c2126c00f001600343f2895f0fe22914030883d00ca106c54087d10c7611c41ae87fb0f4e1fe450387f3143e0b4c418802f0052110c23e879b095205dc5f9839880cb018441e863b001e0034005879305a620c40038845005e00a40328443083a162412687e512be1fcc3fc87f10ff6287c3b28a450f4e11f43cd84a902ee1cd43e8860708e22f3428a4607801e002c0068007108a1e4c030883d00ca09343f2895f0ff21d942c487f3143e11f43cd87350fa2110c254802f005213ac276831706ba0e641ce85810c1a181c33a46d3805e00a4238851506ba100c1cc864d07350936030883d001e002c00682a10f36019414a87a9019e0b4c41881770f26018c371810d01d603b420e8007108a146c3dd87871392068c31d881f1032007c68089ef08de0cd460b856680cb018441e863b001e003400582d310621fac12682a10f362e840bb849d106a0d8c03287e71a4a1e4421284ed15d611c2032c00f00160034150879b052a01943d4424d8016003c00687eb00c220f431d879305a620c40038845103e007c3f2895f0fe61fc43fd87fd143e27fc5108a450f4e1ab43a187911a4a1f9c126810505261ea40d18b1f058e16dc2dc8283176209f45f782710da50936007800d00161f943c98831103e2064015802d0f360acc0bb851705122c5c1f182c109ea200c17d824d0e6e0bd23a1c00f001a002c3f2863b106210942768a810fa22e8424f8b170f3516261698831001e0034005870f140e1fe43238851052a0a843d4879b019e018a23ec007108a018441e863b001e0034005879305a620c428d82a105261f943d4895f1a16068c3f989d1137e288423e425384a606840ef43bf800e211440f8819003e094c1268c5914fd0ebe275867a862f018441e841d000e2114007800d0016) (ReplayFast.packedGroup 6 0x121c1c6875882172e2445f854313fa14642ea88bb115e18dc57485990ce219ac05b88a513b60cd41bb81f10c7e1ff435687fb14361fe44cb84eb15fa11b43198857011a2074573856106ba0fa41b484870eba1d6c24c86b71126055436481c7038a00240258305018a22740bb810a82ab2e2445f89fd0ce20b04335816102aa1a0417d889c8be317c417e4ae78bae0eba1c6cb89117e27f42cc849911262b9c2a188af011a20742f785b11a1a26220f8c543115e175445d86370c7e1fe44cb87f313ca287c2758afd0c66146404e809b00fa03a40af8489091e0d741928373071a15842b384990bae0fac11c889303e22ba42cc86151a3d07c60df80b7114a175445d8543115e215c04d8097011a20740cb818103e2314444a4afd8a8622bc2ea88bb0c6e02dc45288a90c7e1fcc4f28d2515fa2282692c07d165a150c45785d5117618dc05b863f0fe6287c02f8aef013a025c1cc8acb9596347e08488b69597150c45785d5117618dc31f87f3143e2e2445f89fd0cfe19ac2cc8aca96672dbc2b14b2d864a0dd2565c697137902de05b85d5165919063fc8640951f166457140b7916602dc19685d51176150c4578b89117e27f428c8a8f15c616643004a8f8a8622bc2ea88bb14ca22da05bc54313fa22bc31980b69397322c1ba46a9813a025c1a7839a8d4f18dc54e8a2a8a8714bc03d805d04022e2445f86a715962e2445f8543151e22dc68f88a90f46175445d8637013a025c03d807900fa2ccc27584ff16062c5c45588a1112612644e583a1114a0cb43544b33971222fc2a18a8f1665347e296807d08da0dd45c488bf0a862a3c45b85d5117618dc459809d012e18fc3f987f913ca265c68288a107360cb41a78a7f11492a3e04e809b0b7e2a3a2a1c5431a3e22dc4fe8b8915c622fa68fc9fd0a32175445d8637159618fc3fc8997116617642b0835d0f4614bc296878d0c66347c44a857511420d8c45480ff091e13ac5814d1f971222fc2a18671058219ac28c85d5117618dc565863f0ff2265c45985d90ac606fc2b087410a5e14b43c6809f10ae023440e8c9b038a0c1444e825906020be40a98cef051a03fc4544cfb92be22ea5c6c95f171a1fca653c5a30a75328e19d88a0859f27fc1678c779762197a636cb670cb52e262ea88bb00f6017445986510c6e18fc3f989ff0cb6197c2d182c117ae22ba5bccb7908c12e1e653841096831dd42084b1d8fb62ea44594acb8baa22ec4b2ca1312bd1ebe31b87ae8d53107c5af46938b5a259429c460193b214e22eac63300f201f402f89fd0c021754457852d0a5e0edc3c686a91142125c3498ced0a111a4e2ea88af11661aa44508571013a025c296807d0c02125c1ba839b0a921a4c45b8b1d065a22a44fe863318f6229420e805f076e01ec03c84c91156195442c8b63117d21662ce8b868d5322cc35488b7163a21642758b63199622fa42cc6a9116e22cc58e8ca312ee22fa354c5d5115e15ac349859911662d6c45f86510a5a01f41bb83730c0218cc35488a90926126c45288930cb6202c407877d0dca1e9c14d889d02ee350c288889909d60aa4247889501d231b2354c5d5115e15ac04e809b0d521a0c30c46a98baa22bc1b1863b08da15ac34985490b3222cc5ad88bf0ca20ddc297852d0f1a18044fe851900f601e403e85d7053622743548c7112de202c3de85608d5318cc15584a701b611a2349c09d01361a0c30d45d58c0227f402f85330baa216468f45d58d5222dc2998601013a025c02f88a515de175445084970aee1a4a2eac6a9116e180428c88b3159622a42ea87ef117e168c63b45d58d5222dc299805d00be12042ea4a2d883a301a354c5330c0227f4319805f0d522d046598a2d114a2de642c8468945b1aa451688bf0b5a2d04450851918ed2d062998601013a025c02f849d15de2d04349c693064a0e6a5a0c64d0c012ade0bb8aa8945b17b429989fd00ba017c69346a98c02125c450840f0926229424d88930d5222644fe8519156e1ed43d38a2d171231dc62a88bf0bae0ba444e867502ee290a516c9fd0b3216b45164ab78c02124c452849711422adc4fe85190a722de42cc8a2c8d53180428c86a911661a5c5a046a98a6618044fe805f19f6347c4528d251142125c25188a91126033c3544d2580be27f4300853319f6347c45287b513e60cec6928893093629fc4544d278ba22ae2692c05f13fa18042998cfb1a3e229419d87b513e6358a68fc633093a32cc2344cfb8a6621643004ceb8c7a0bea5c4c51918ee33aa577c31f06b118063008b8915dd33b609784ce971322cc67688bf0b3a17645a3880d0fba2e2455f4ced8cfa1802675c67d117d332e5d487d9198727fc5a34c55881e0cec2fb8cdd0a71180632789fd0c66146402f8c55116e15ac2bb88af114232cc23088a50676330c45f866b0902166430088a90a7219d420e87ad09d629145404cc38a322da463bc33b14ee14e4313896498ab193c2f68c55117e31dc58e85710cea22cc45084eb19472ea43f087a7160531de55e88af18ee315445f8ca3157d32ce18f8354994716b428c81a30a761edc4c88731101a321444e82c712de18a413e4c85813602641844c7798aa017402d829518b30a6c1794c558bda193c4fe805d00be19ac2a185d0989b12044548b5b159622ba1ecc31f07b11a9e68c889c849f)))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc45442af821222bc25082af10a322dc2b58baa855f01f403d8079055631c408488af16ca22842078851055e2272428cb8b0fdf19043ec4697883a29da084c69702122c4a34bc109112622ec3f78639115203f434b88510d02227433f88b700f601e403e8293053a191c63888950ff2068c12c8a070dde077a0ddc18d03751fbe45d869710a218fc3f98a1f0cfe22dc084889300f601e403e8293053a31c43f78894939728e4023485190a222fa34bc8bb0d2e2e3445f497d886e2752320c9ff062d007e16381a319c2202c00f896f1322187432047ef96ae22ca357c9e5143e2faa34bc53313fa22ec02e869700be2b7a34bc8b30a3a27f40848893013a025c4af87f3143e1abc450866b0b3214e429d832d0d2e0e842bd8895163e0a4c44c46af92be1fc452287f3143e18dc459851d0a6627f433585990a722a1419688a516f2352421783631151042e21784848213042c45f8b6902122644406865b0d5e042e4fe810b0cde0b8c085810913221fe44af88bb0f6e27f433782c10e6201ec03c807d18e22b0405b8283019e18d4452842f1a19042e08489910ff2042c33e8cfa821704244c8880d0ff222fc4af88bb0d062ddc45b41098a36042408588bf16d214ea174c2c11991097616b8c8484630bec180823104b9042e34b89fd021222fc45985a30216146c299809d012e01f43f788a11ab60ba429c486f86ea0e623f7c109117e22cc2d185330216146c29c832d16f210bc454863b06c635243c3870993fe2a82084c10b021222dc28d853300f601e403e89fd0cfe19ac2cc8709114214e41968b79083610bc21888a91156142427686750bae301a384c53313fa356c33f866b0b32146c04e809700fa26f429c869705d30cb44e58398821727f44528109116e042c28d8709117618dc32287fb14361fe44cb88b31592027404b87ef11422a3c4de85390d2e0cb419a83a1073215ec1ae88950ace2c7c3ff819b03b22264563811305d22aea3f7c8a5021222dc085851b151e2a12384c7ef189a16643848baa8217229408488b70a3622fc428868316d2042c384c577194614e2085c53314d5042608488bf0b5a1c242f6886f02161a3a437c709021222fc3428851971a22ea384c109117e1c2445d86370c7e1fcc4ff886f113a16b4428486f8e1222ec31b8a63162d214633182c119091c2608488bf0b5a042e03d807900fa0a54384410993fa042445d867d0cd6042c2cc807b00f201f4384cc71163e2afa085c9fd0cfa2b12084c95f0ff6286c3fc89970c6e27f428d810902160ba444e87090ac221442cc8af490a3146c437853885d31a0417447098212257c3fe86ad0ff6286c3f88a450c6e27f428d817710a214e44378d4913a1042e4af87fd0d5a27f403d807900fa31c408587090b3219ac340889d02ee2142384c07d00f601e4638810b0212257c3fd8a1b0fe229143fc89970c6e27f428d85390e12159c5b9889d10df05dc4be886f11512dce4fe868114911c2631b80b70abe3542085c1090886257c3fc89970fba18dc28d8d1f0ac230a40858b1f0a7217dc2fc8521061a103c117833f0dbb1d341f4c7090391042e4af87f90fba30a44cb86370a36158468f87fd0d5a1fec3d38a1b0fe628844fe8857011a20742cc85b10ce219ac16086811992353c44e8177021608dc5ff83e902c233343648cef15621b740794af585c619c2084c8a50a36027404b8b7317e22bd429c832d02112fc628d88a117e222ca5b9c95f0ff2265c31b851b06ba2dca084c1090731358621d84390f192fae5f584469ab710cc1a18b789ab31fe43234d578fe229146a8c6351a9310bc4d488a88a4314840c0853a955f2abc0e44d478b3617e26a2c51d0b362ba23a9c7530e4934ae00c80e2815b215c04686c90d461b743bb8d490159349e1068213060134961e185169a3f146c2b14d0d80f210c421a8433160a1e3415f818f051a0a840814cb98b622a32628c635087e10f43c6432186420dca5d3c363174d2e2640a8472967b10745af4afd8596197a19bc337088d278e12889e295df16d412b85f895af154c2ac81ef0b0d2b2e0c782be932710fc4c94a5f887e10f4072878d14ab06c414446b78b5a2cf22eac65b0a870cb452f4485816e18d21f5ca19116d0f8e1f183eb0bed0e3612c830082ab0c7431a40b7816e175445d8543115e18dc31f87f3143e2b2a085cd470a2902de57e8543115e175445d8637016e22945c488bf13fa18cc28c807d0c7e1fcc50f810b114207c4542833b0916166433880fd0582175445d8637016e229431f87f313ca2e2445f889315ae32e40678a548217175445d8637016e150c31f87f9132e042c57e805f15de146404e809707320d742428b7a82172bf42a185d5117618dc02f80b715de18cc28c809d012e01f4243835d03e218fc1d087f9132e15840aa810b0bae150c02e805f0ba2182c33a415595fa18cc60c410b91262e2445f89fd0ce219ac08585d5117618dc1828b171139042e2758afd0a8622bc2ea88bb0c6e02dc45286330a3201f431f87f3143e042c45089bf02aa07c619283728217042c2a188af0baa22ec31b863f0ff2265c2758afd0c661464573856106ba055634b848682170ddc2a188af0baa22ec31b80b7114a18fc3fd87a70ff2265c2758afd08da18cc28c89db15d20cf419a810b0ace158c1ae83e906d2) (ReplayFast.packedGroup 6 0x2dc51d41db913a0424457805f114215b445b8a61021222bc02f88a10ada01ec03e86810fe905561a78468813b017c4508109115e027404b807d069e042c24f886e815b2b3408488af00be228405b8295015a0d3c0ed88bf055e16640aa855283b70424457805f11420d3c45d80b713fa076c2a985590aea15b45358647112a22dc44987fd04b205dc356884c83b70424457805f11420d3c05b8965116e18d440484330f1a06c42ab85750c8e22543fc82590fba0a920aac56d143222da056c2951176229408488af00be228405b80ad0aea15b43238895116e1fcc3fc87fd04b227943ee86ad054a29dc0ed825d02aa32c42ac42a58b322b642fc425d852a22ec32387f1148a0424457805f114215d403d854f0362074c14988a9117618dc2548b43102a11d20edca77052a22ec31b8109115e29f406084a102ab0a2414982c11006224a056c2951176229404dc109115e017c45080b7013a025c53b86370c861fcc3fc89e5132e111c196855307362594595405f82aa259402f88bb0d060ba202fc09b1152017c1bb82a5063a121204dc6390c7e1fe44cb836301362cc42b3409b8c72114445f825d113a18fc3fc89970fe229143fe86ad021222bc0aa809b12ca02745a986150ade22543b282a5065a0d8c1bf86910702011420282af078617b411c81db075e1fdc056816f02ba0bfa348c40508a222fc15783c306c6097444e81550bda042442b808d174e32942b0856902be142c29181c51a4e16ec3b5896888a305544b28690863b0c74217835282ab055445943eb93fa19c20aac8b708a20fac45f87d702aa22ea51cc16f1559055620782a5065a02dc51588a916ba05523ebc9fd1571114645b84510fad28ae51583630d752266207876288a3017402f85d30cfa042445782a50a9a02dc327845102ab0a941bb80b700be05541a943eb8b3a0aba174c109115e027404d8b5884bb0a6c51c88bf055e0fac174825d113128e651c88ba85d322ec17488bf147327f4028896514722b6445b4a398b32259406188b693a317dc455c9d70c8d0ba645d8109115e215c04e809b0132023440e82af0b32286445b86870c2e186c32385d7166215bc3f987f91166225431b89ff1442265c2d586510b52326c2b08bef06be2a344c1829906120ba4449447b858e2ec453d42a5816e042445782a50aa6259445b847b0faf22ec20788b30b321d8e31b85d919cd11ee05b8109115e0a942a9896500ba017c2e98763115201ec03e85eb016e19f45b1864f08f618d23b1c2a5021222bc05b85530b32259445b88b30ebf103c2ec87d71a090a9608488af016e1d8c45489d1117615ac2b988b7112a18ec1b1875f054a15640d888ab147221442384a398f16265c59448ab80f601e403e8a38854b22dc20785991166341415287bd113a1f6c5c5475f93a222ec3b188a9021222bc2b580b700f6017403e805f0ebe15642e985eb12ed1d7e08488af0ad622dc52f8109115e0d8c2b588b70ae6225403e807b00f229dc02e81b9002e18ec20780b70132025c02d875f070601144498b290f821bdc238847509da03a445586350862039c326811e94ef02dc4284a6b821222bc0d880df08d210d4219878c947313b451c88aa94d32dcc44e4a61917e286650c82ae94bf270459449d18ec622a44e888b70d4e22ca4e8c965021222bc2b78763115218e405b807b00f201f44e88c710c8a1fcc4ff8559032e200452f88bf0d2319fc3488ae294bf0adc1608c7693a31d8c4548109115e259431c80b700f601e403e8559036228e445584ed13a22a6251cc0b718a1274652280b710a22a023b1c763116e274444c8109115e02dc4b284a10ab127463b188b712ca0424457856b0ade09cc4e888a5117618dc08488af016e01742ac81b90316121420d8b011126275607e828c93a327f408488af016e017402d842f0ab2118423481b9092a26a600b80e292cb042445785990b7e26a23b1c9fd021222bc3b188bb0ae62ebc45289d10fb60a5444a840f1626259402286e7140e1d941c18aa904b217f42af81e293a31d8c45d8109115e15cc4fe8baf052a1b944528965912a01f403d807918e22c4c0678ab714d11d8e4b2876293530abc45f47638ec6166408488af016e156424284371ac22c140c682be8ec71f6c2078ad90bed0976343825c8c3b202c637880e894302dc0d8861c855f0abc4058a1319f60a54250461d9ac218d2157c4a1055e229402d8109115e02dc03d807900fa196c5ea86630c3a189c45582c10ec622ec1558a5f0c691d8e1608109115e02dc53e80c1051206c462844a1894222ec3b1807d00f601e4638877d10160c5c554476380fa01ec03c8c71055e229405b8763150e214620d86348ec7128458988ba89432cd463642af966a042445784a1117627f43b182af0a7e22a431d8b6511420d8c242807d00f601e41548c7113521e1c4ff82ad14f622723b1c4a111760abc15882a9016e016c40480e288a3114431a42af855e22ec250cb35090a10bc32d88a9101618e453042af912a128424988a9021222bc5b288a1055e224c022836310a222dc20787631639214624988a915520424457856b16ca22841b1863b013a026c34186190bae2cc445985610ca21eec4ff896f1579128608488af112a214408488af16ca22841578893008a27f42078b1d170630ac1c1832d1686)) (q (ReplayFast.packedGroup 6 0x1ff435687f90fba10d421987ed0862285468c8907156e062c0d581af11c2207c12c8abb0ce20b04173880311960afc14680f902612aee2cc85f90bb224da55bca1508a620e417382b688a718cc2ac835108a62ab63388aa985ce0b940364a998cde19ac1738838942b10bc21a84330fda06340fe8937103e21ac17386710cde166434089070bb210bc31985f70bf2103c12c891711c215d450a4a8f874a1b1a435c63300da20e443540cb885e2a3c49e80cb14ef19fc535ca7710320b9440f40cb885e24e406586c38b3624da065c42f127229ac547893d1a32241c32387f90fba284c2188875107610d415b82bf0dd20b0417382e5024223d403688730262207c33d814f0bae17dc2fc840f04ae094448b8c83069605d436180c1019611ac24f88ca951f29ac32387f313fe10bc49b8be115a129ae32387f313fe10bc2188933126e29ac49e85a317a929ae2178431126610d421987ed126e19540fe81f30c8e1fcc3e3881f14ee24e453589b094ef19fc52f4a718cf60a3414e881a94d710bc49b85d70cee19fc534c5d91271298628e8ad10b462cfa4b9c97300d910b633b8679048a0ffc008405b80b610b252fc05b1741001e02d8006908b016c422483d80b620f241cc05b10711e1602d8784906b016c41a482580b62092009c05b0025004602d8010802b016c00a487f80b621fa40fc05b103d173e02d85ce94a3016c5c8481980b620623c8c05b0f210bae02d82ea8ec3016c3b0474380b61d0a39bc05b0e6d1cd602d8734809f016c027406d80b601b250cc21305a127f620e8d1b141527d602d84d709a601b24f5c42509da2a024c6c42f092a119a4c0cd1b12bd259628e8ca6917f14b429787e49177016c422866d116f089414448b380b6005463548af80b614042818b9a91531a544c4826f1a69229602d8c2e914314346468b86913b05bc27a8c68912b016c21e806d0e860ecc26448938d1e21ee33b83f5051921be5e185f690b31a3c33c4857856e091433d4851990211d2426c4d3099d20c64c68934903b016c1a78c630aa6155c40983db044a01b2404c01902051fd61b784868fd3101c2fb47d784ae0be20adc4b70966056c69446758bce19d23c6c16f190508b6550880d0f962ef43ee880b0f62168c28e853b0bee17e40c18407045a25a438c82048ef7088c15b476b964e23ea397ccf70cb51aa602d801110791a4628d85388c8727d447e4639884206744c044e5879a0eda1f6c1ff056d0f261e484d1099205141e984e887930fb41e4841689c329d426884c9028a0f5c27444a182ee1dec543448582920bca23ec29f057e063c0e9447b80b6004c00a80110fcd11461ce839f07a20d621fac24700bb016c02e43eb80b6141c43f801300220932169c27b05a50c56315831487b3169c5aa432180b60504036431d89c201a427242e9884a2f1a169c02314e10abe2d68bc4854b194442c41a1804a0682127c02505a5076e01c8cee82f300dc60b410b8bb23022084c63b17e502de0488178815b025423e409d8c7230da04dc30f19a902662968c02812f0fd4190408d8a920f6203ec39d07de0e8203dc05b0026004400a87e8801f02e4007407985720a340b28b750205017e0f98be080bb004c418405b83b60424457805f114202342b888bb0ada22dc2ba889504b201f403d8079015a31c44af87f90fba0a943fe86ad00b6224c40182c1058e0fac45f405b83b60424457805f114202342b888bb0ada22dc2ba889504b202b44af87f90fba0a9405b805d00b622941a7809d0ab2006c0dc405b821222bc02f88a1011a15c445d81db0ada22dc2ba889504b202b44af87f90fba0a9405b805d00b60e542ac81b903160464146405b80b622a420e8109115e017c450808d0ae222ec4af87f1148a1fcc4f286370132025c04d80c1023e03a423a8b43065a111a04dc8a9021222bc02f88a10ae22bdc45d405b83b60424457805f114202342b888bb0ada22dc2ba889504b202b44af87f90fba0a943f980b70132025c02e805b021603f424c88a5023e03040738a51002e0cb40dc8558811b026c45d824f117e19f40ed8109115e093c45f809b11762d6c45b807d00f601e40568c7100be22845b288a50542224c06789fd011a19bc14f82c1112a0a0c12c8a210639026e02f88a1021222bc05b809b114a1aa4085835d115218e46ab8a0a811b01f403d8079015a31c402f88a1021222bc05b81970aaa155c4b2832d069e22dc45282e9011a188c13c827508a20abc45d445183b60a8414f8893112a0964528831d8e7e200a174c07d00f601e40568c71021222bc02f88a1016e155c1a788a5065a1cbc51089f30fe6257c45d82a11126033c428844a811b0424457805f114202dc0cb8557069e22942aa88b312ca22dc1968599011a22ec31b82ae811b01f403d8079015a31c40ed8c3110ae023440e82a1053e224c44a8177019e34d412c8a510dc61cfc3ec810d193a057461c8b8b0bba21ea157c109115e017c45080b7032e155c1a788a5065a0ba4321425d8dd61e0a127c2af0b32097445280b7021222bc2aa8197049e224c03e807b00f202b463881db054222ec5b3847a849f076c03e807b00f202b463882c7019e0a0c4f58d4283b7093c0ed8a69117e0abc2cc825d114a042445780b70aa60cb44af82e98fe62794428844684bb017c4508109115e) (ReplayFast.packedGroup 6 0xd641dd83571b0a15ec0d08baf189a10046c88beb17e6276c0cb860f089d276e2108cfb0a79113e00981d118551086686893483431f943f5879301021e5c01887710fce020c03f86370a3618fc6c787f313b6189c210842313ca27fc0d0844f027a197a6c2c2a715ea31345f58d8493b31f94040808300fe18dc4ec4d97851a0a4c6cd42a7852a0a9a5f0c2b503fe365c5f08db4985730ac0094db58a06004a153cca3054e32c62b68dab17e636442a28cd5065a18d420d8cb112da140426289a71b1d0a9e6518cd515ea36d42c3854f06a601a415382c1065a36ac5f988230c7e1fcc3fc89e513fe1d946d28af116c136d62a7834d114a0ae40948d5699470f2c53a88a50a9e0adc15c8cef025e0c840fe8ca29b37366c0814db3976224e26d8c1a3083a27ba6d7c7d90bf136b614482ab01c905ee14c817b0cf136ae5f58a9707fa0dca5b0c93d12b22d844914da992622cf449e4da782ba25a208ac1150519369649b8a7f1255368e1fd83729b4316742fc4d9f887e01726cec0b90079366e0b481650999097e12f8228978724746078bc306fd366626584cf0a022e5a02ec28d00ba363401f4d978cf6360c266420d8bfa08342fb4d959192237c60889049b27238449c838d120d1aee490893b12ae103c1b186bb0ad13646281896c981b30344154d8f9166004c5af87ea9b1b07441464d8b927a1fdc4914b07960e30da582cb05034d30be61788e49b1302cc01e49d993b2004423d80130f2e00742d68690990b20f40e7828d053a32126c3c67b1b0613226c2c32d0c4235c26c1c3f9172d2d961468b650079360649e8a81124535fe1468293017520f6008883d00ba0a326becc9906aa0f5c2644d7b834624026bcc2650c2d35de28085031a35183e2988193002606442f486770c1e09226bac1a3174135ce268814509d135c667d8d71125224b455a892a9ae333ec5cd8d0d167a254c55a89569adf254c49089571276301c4ad4b2f965e34125f5c4ff17d535b63a182e5106935ae328859d0bb2345a6b1c917126e332c49c4d6191fa356e5a388fa9aaf0a246a8c29301c935260a5814d0511300e60188fc9a672554491893d1a0a2562175c68105d534a64ed894e9a3711ec45780150c6e004c00887d50f2e168c4ec882899ef305c67b4d0d92522cf44a64cfb8f6a26444f987f90c7e24bc53f893a99ef287c4ff865b156533be452828899db0e542324ce79326328c2644cd5887e33b2411c9531046256a18dc3cb06360d4a411c9211996255a000c0011045333648389031a0a243a658c41b087a10fc653c7eb16be1f92310c6210c6e2e9c4ad4ca591fa23c466588fa99472e5c18d8082990b02e40814c819336215263bc43d087e020a637c92f12b624ec20e8ba698d710f421f80809567253c4aa8ab312b1315e40b865c98a31df46a14c4d87160c641ab447f92160b1c47c437188fe0dc261cc92312aa24f43538958985f09644854c17902e305c4a74c2b83fe065260bc9550b362562604c94f12b22ad44aa4a2b881e28aa603cd050f731ee45d44c0391ea23ec68288f0805700ac31f4bff8a46158a5f9c6370c7624ea5f8c92d083a24e25f5c437090d2f8628084cc978f14f442a88fb0346239a200c5010bce10025e1c363126d2ec61b1891e975f146c2918948974f255c4a982a5125d0a9e14482a701c92e8628e89da973724d449c8ab5126d2e464928939054a24da200c4c908620d641ab83d1071610025c6c00d18c52e2e0b282be953b18dc54e8d1e96f318cc245848907f607c25bbc1c515d317942b149bf8c6e16b457446398676287c4f28ac9137e316c2278639088d171e17785c70cd90fde21883f7172e133a5bac63708d203044cc48ab84b222aa2a1c7dd0eca17dc2a1837e96e7003424a8c4896d305d40bb8d3296cf1ce417a4139827202da4c6c0df13191e363c682fe915722ac34d45c58cfe1712361c6c312692d9607a82b296a32d4425a4b6396ae166c66f49d7922e103c32389d719c52d6e0b382bf17ee086e10d820096b300fc1464b5596ce29ea5a9c6870cf1283e5078a8c85db014433782ed10712d0e121828c966b17a401447f589221fd2599c4671026038a595cb170a0e2caa598c1cf05192cae58b850500212ca63ad86bc963b05ec184417182e2315a58bc0ff0876123a589c6190c2208841344b058e061af2580c0150022004c3f647138e2621ca57bc67b15bf17a42f3883c95b3246c4918ad112392b3643f8439091d1c4e3898646958f051415c4ac1974a19dc2f386a8957f0a8414f804e956f124c4f445c59032171455b4abd893a15dc5d54ab78cda19ac26e8844942b06ac2ab487384b23272435c66f0cd617162e28844904b06b4177828885e318dc29189808197032c17782f110d5032e439883908a5003650a842f019624d432387f30e4210d421987ed086224cc20d800d104a25e403682b7057207fc0908127126e004c32a85e70cf613ac25a487381c20a22412c2c1085e032c49a8a15001a191c3fc89970fe627fc21a8433086224cc319882505ce34f449e48258fda01b40d7821b126e065415f81bf10e618dc2918b32801b10bc21a84330fda10c4319806900d620940c5818d051a003415f4a15885e191c3f98a15127a24e44ff8ab695770b6c16c806c956f2d1c49b4a15885e24e406589350c8e))) (q (q (ReplayFast.packedGroup 6 0x2ae66b6866a95370b943a14a759826239a533c2bf049204b40094a4b93ea11a24dcc43d0996132409483b300d9268e097899319d20ae426889f5029a0f3427448b3886227d4234860708c10dae1b58082837b0b645ec81bc8a9f004445945458ef606e2030c0150d52018206fc46108d2037c2554395962e0e521dac3b5002912e6097844f8a5a14bc0408bd6872b0c6c247435b8a5a14bc227422997b208a21acc22305e50c6e296852f007901fe25c8359131626e418d807f07ae12e41ad8395196a0cb45f58bf312da35c21acc07f07ae26e418d8359087a12e4270435392220b1c47f42298452074a18dc54f0a8a26e425c807f07ae0d4c2b88c890cf20c6c21e867d1ae50d4e03f83530e86292c1c5c4bf19d10d5604085ea86a7268c4dc832d06a60e541c58beb06a90d4e4dc84b900fe0f5c18d8353087a35ca2b4cbff0ad20d8c48e49b9937212e4324867893b3146c41349b980fe13544fa84b907ae0cb44dc89a30afe0d0c674812f13b207f415b8abb10b126e603f84d513ea1164196834f069236ac5f989a30c0233a46b7812f0c7e1fcc3fc89ff0eca26e40fe82b705822bc45e149b9803a2cec3ea49a3897225b2433c5230acd210646f892b125224145b188f28f5323a4496894b1b6223f225cc07f0f521d0c25c84bd0a02140c31080148453090c114462185ca268a1aacc6f0c4236a41aa863f0fe627944ff8b471b491ea603f83d70f5213a40a684bd05711ea63c9807e8f3736a44ad44b980fe0f5c25c879314960d623c9c4bd19d227d237cc1fd057d160e2c1890084d709ac33b4583924624c4476894f188e235a200cccd1219097e55d825f00d9072e0e5891c872723ec495890d1aa6234203fc07f087a2bea114c23f04510d564968b3d1271097e0fd825e854f247454d81cb925624dc0d0c41d150101fe03f82a7072606844c984c919ce292c6be8a75072a119431a8a05032204520d0c1a11572072a156c59b1b65072e1c9807f184a133c09486f919aa0b040d082a7039614040098a4b0c6a064413182ad06b201ac62c42ad855a0e54232811514090ab61aa858300d60ab417942638d062e920e5cc2519aa0cb43ea87a901061f9c32884ff0fda072c00e826318ae16744b188408727068403f82a70ce20e4c673897909850e4e1968c2519aa1be428084ff07260fb61f6801287271f543d487e70fda19440e5801d04c61e5c28e869284c71f5400e859d0ca202042b985eb0f26176433b8d1719fd072e2b585770d061e5c3e886770b460d8c31d85d7172906863cd81a100fe36640968867072615ec64c8401002617a40ff81cb04c609221c9c86700fe3664096879b03420a9c2c28393137214045338b350025299e6cc8129065a35dc2f481ff056e276c179826103a209224edc5e90d0e35e24dcc07f1b0d219e03f81a10b0215fc1ca838b17d636640968d870a023212411c95312b621544a6479b80fe06846738c2519aa1e6c0418081007a1be41968d770cfe21ea3cdcce7184a33543f286370faa1e5c1968a650039130e26484cb079604a403641bd83fa06520d0ca4b00ff01fc21884c306ae15f42bb835900d60a9c1968ab9037a10c421f84370c6606844ed44c380fe130c2b5854f0c66068632481a08dc319442ce8b3f17cd18065b086e11a65068633c86770a02219c2f5407f83422b8c03f41ef8fca1ea43cb87931aea1f5203fc32d087e01fc21b8bf3034218042c08671086229d43198be10f3607bc0ca479b839a1602300c7e50f2e007453287d4834301fc0d086008d7735ec47641a188620d5c2bd8359077610fc196896d034213144d38d768c0301fc1968baf086e2fcc2188c6f182e180421044c3887e0932252cc8f0d911176533883680ff01fc1ca8431086e1292227c03f16c905f63e3858e823f0b1c5f3407f886e10c403f845d08360cb408f843108ba0c6c658411f97e6208c31f87f30ff227943b28da516c22e4459e892d0d4e2452073c633089d01fe33882dd08620a9c21f845d06a601a4073843717e6106c19684c30fca00ec3f587a9007a01fc01580cf02fa047c3cd44c388ba153c5718431063610dc3388bf30c660cb45f082bf032a13140df867b0bae1aec31f87f90eca265c5ff8bc288bb10c41a68aad069a15b421b8bf3087e106c1968ca708ba130c26282b917c20afa22ec6790cf61a3c6c184cd025201b416c8978871b2544486838d11cd0a9e153845d07ae117c4fa864d914a2f4c677445d852a0a9c326839508ba26e41488584970b242c2d1890c9373153c1a88cee8c9b0a9c218846501b62bd4196864d189a0a9c218832d15ea119407080db0c9a32041e586f9170a10044dc4c81914a01b415b81fd189b1f943cb87e70faa32044af4b8588620cb4525857f06962764452897900d926e600981ff050e0ada326c43114950a9e15383d7137222942a782b9051235240978d50854f0a9c1ca83570a8a2df432684a4889f004c0e58c2a854f328c66a8af5065a0a9c1ac8357189a01a422785770afa2e145f589da970b33dc16082d7175e305c5c285391322287c40687d90cc623b44ac8955122633ee2ec8afe99ef0adc0c68dac970b2ebc60b894f1296239448589490ca2176412c8cf71b5d276e3f58797003a1f9c3f6851b0b5a2e1453f485590aa258c568444f854e328c1968af519aa) (ReplayFast.packedGroup 6 0xa842534ca386ba100c1cb4c818936128c4f34c73816a05040724c5987b60f4c30d4c35926a23d448388e116c624da619c8f90b3623ea5e9c8d915fe23ba58eccb7088d1ee647e88f118061ee447d403f807e235a576c92b122a301c4924ac599e21582437c86f0cb5279e49e841d12b2248c1b1840f13cd0a9e00882a68f0b10c426a87849583172426c866a9573267c2a74a71881e176445c884f17e624ec51383630f821ef43b387a70fb60e0c205820d16d2145a4eec0d115891c1e38381a693472fcc619893a855f09442f082ae931f172c0d7855890b7237c46c88db1aa623023cdc17711a10d5621f843d18ee0d52397c92d121e23f46a988d28c7f23e43218d4711f9182e5e98cb08b0b146c47c457b8526040a195c3fd07f20cac0414359810e02142f542d18a46216a107c20f05a10b3e2f5867a807f24c449e8a891201007e00f896d0a02140c21082cf0972182c01f8358859f16fc16743cd887e268a167c67f1571066e1e684d0803f007c0cd896d166a22ba0cdc01f12da22bc2f4871b03350a8e16b82a31639066e00f896d115e254c11584ff17e6140c28084eb12b625342c2870903360b3c210419b8f421e1c2d186511276146c45c884f125e1074550898f186e11c4288872f1016248405581510f6215ec0ed8965033623aa2c2c91112b625344a985a30ca22fcc47f835312de208c40587b10f121ef467088eb1276222442781d50af624841b18331150228bc2148521155d007e00f86870b0a19e231cc6871749183e047889e8c1b2a8449e401f803e25b42c2c5010a061086560887a854f004c00a8796803f2ebc31b85ed0cfe349427584ff003e09cc167863f0fe61fe43f887fb0ffa287c4ff8997148a1e9c3568c01054e0ddc2bd85850842214c446894f122624c449e8c5911da323420e8c3716ee272430689891b4e30d2306c5a70ffd10863288aa1108621f447289291216108449a8b77083a2bf42868af10cb627241e082131901161631b863f0ff61e9c3f88a450ff2265c3f98a1f175e25244aa890d1256239c49b8c47083a2772153c6370c7e1fc452287f313fe0a9c3cd83299a1a246a167c4ff0a061404305807f0c1a10c431a860f065200543c980df07ba328c4528cb4803f349427f84eb0cfe2ebc31b85ed003e18fc3f987f90fe21fec50f8997148a1e9c60082cf06ee161431c8853129e244c4988901127a316420e83d919ed18e631b863f0fe627fc55086370c7e2bb43f9458592aa345c47d42cf8c6e18fc31c87f2803f349427f85030a0213ac33f8605175e110c4af87f30fe21fec50f89ff148a1e9c2c283770af6007c1bb8443059e253c48588f90d77194453d42cf89fe13ac31b8aa110a622f44898901127a23b435d83d91a1634a42d289b3067e1d546468058803f287c5d786371292255447d88b1108e24344738937178e31cc00f81a3136616dc16745858b0a10c4642806519d20ae415f86a913ea0bcc12184cf00d229c400c83b69a4b181433d479b954224c4491833b0f3518e65d78aed0c72255447d88b11a2f2204423890d14e624aa576c843115a21f44a78929121629cc47c463993fe287c5508853111a22f4498892315da24042d386389a1b24a40d0893499ff068449844bb80ce12ea651cca300d903de07b803c93bb30044ee8c7319ef27244504ced932e1f742f08d1f045e17e2649c5e10bde324c4b44ac58192093a543c4d515891abe50f89e514421abc4de8a8718b6093c669c62f18612f8e28d89bd049e14e24dfc5ad0c7e1adc4df87f30c4e27944ff844904f6198a167c2cf17c5312624f8c4899032a344c486c50eea05bc6404ccd82520ae265ac1fb056d294626a88190cd61e44528814307ee3482222ca1f144211143a44cb188621182653c0950122145a047c095011e229c1b18382870b0f644b18cd2808f011c1c24aed929e248c498833b0d21144e286898907c21dd4289477780b226243bb896908222bb2289c969082205bc2894ca393ea10c425d80e119d9323e422867099131fec3d387f3143e05dc692851707821a42640c4110a2d3166498833d0f35313601c80370acd30d64c482d5186a25a20ddc2190375311e19e85b70a712f9e0ba851687cf0f9c68e4be186260eaa5e9cd21093e31d25e1c1a312c92e46074811096c303fc1b6804095f7036c6904a4b83b615824efc951181e17da322c49f0c89257607a803c909b14942b046458862257225dc43101c2292a25cc54d00fd0d6e55d82b8807f25b42b684ff17e613ac1ad85470a5e14b431984bb01be213425c82c1007e191415f403f825e131c01f8d96897312e415c484d80ce33a416f812f1aad12ee4b684ff17e613ac57d84bd09760b0445282df057e2134322c20104860a34074864512b6254c497893b15e22f9461b4645854e18fc3f989ff15e2362a1adc52f0a5a15b42b7896d0a02140c27f8bf306b61a1c5d28677115e004458085d70c8a1f543e889df144d0d6e296835b025e33a415c82f300d2053458bc3b719a91dee09482f286b301fc2ac8359036206dc1428b17056d0d6603f85590ade20043bd82b716c21a1c1ac8129057d2d860dc880103160afc094812d06b22d8459f801296c317a41328248967f140433a4afb95f60ae259dc92306c624f258bc20118d618d257dc4bd12d91dee2b788010ef5)) (q (ReplayFast.packedGroup 6 0x17b41318683143a2cfc6a18a3e807f1fac3be803f11de2a24188c2a11189067e31d8365109903163588a8d0092067c0f2403f91521fac0b8803f0efa29fc579882b10ca1ef45c1863b0a660c4414f88d919360314367c2a1118503160bb80c50d9e0d8c41046cf93061d345dc8a91081a2d243f0403f82e2210436782a10efa00fa367c8a902e21fac3be8c5b083a18ec3c48cab14fe350c3678d450a660a7c3f782a10f7a0c44395863b1182224464d898317722a34413862d1a690c4631d836506221582525c95904c61a0c59f8a3f8f6e11ea50ec8d304c61a0c59f87b7143922a644e82a11151279e5138954915305c414f877d0fd6282442086e51152256446b82630d06354c59f80e908f604b423e48a98f7a1df431d8d4318b6234c44888c104c61a0c64d8b3f11a228742918b77029e292a44ec8fd04c61a0c59f87b718e11fae3f58d8502e21fac44e88f28c830b1c18086410e7d2276420889d120a24c4163829f11be2bfc3f186ad0542365244ec9310b3a24aa420c67d106b20d43ffcac115511fbe2d9840d0fde17da3f5c92d04c61a0c59f87eb0f6f140c33c478f82e6144234bcbe71311198650f89e51a8d0a966a9878f186d08b666f8b1e82e308b46c7867d0cc216645d78171129224d4485894b0bb218ec14f88e515fe1f6c3de86970ac505c6116867d0cc22ebc2cc86591b1e0a9447d8643112e20ac47a88f311de23f431d829f11b22f4c12c87db0fc61ec437287bd0d5a0a8429d8ac90ffe347c46181d9100605c416a42a5845a19f433085991b1e12bc1528907121e243431d85d9053e236c5ab87ad1382347c34bc1bf054227c4287cb1918f10a961528939126e29a414f8c34854b0a945d7889d0f461f243ed850f0cfa0a8434b47b58bb21ea612885f88eeb00e401a803716d51a5e6af863b0d2e1de43bf89c1132233b46268a3d1886210444888d10bb22a0c2fb469794122a2444888d110ba17642fc85f704ae0944541450f975e254420e8697053e23a458f87ad0f6a1edc4e08a4513e61cc46a28c5b11d218ec45a8885109610743d4833d066a27245bb88a912d21dd40b784f50822143a44ecbaf0f621df4372872b0f121074504863b0a7232ac19d8b1f053e1b4c429c2a111810a96152892c908305dc6a546618cd62a6c33642a59256176414f8840845b363c15288f511de23e448088fd10ca225c47d8d610c86227411642a59b1e12bc152893d1262244c429888d117a253c4ac841d0c76146c4f38955182e19842ec87c90fb630a42fc85f704ae09442038a8309ea293c5b686c100b20d9438e876f075616440fc8ce50006158c51f8be29507101c2ec851b0c7610744b48c830e321d2c0688a4f1a8a2a0c1de87790b22270467289848cc31ef439586e50efa1ec41bb894f12b2146c446885312aa2acc5ab8d03065a23b4369835d0afa235c6408cc4854b363c2578bbb198224d4485894b083a0b1c40b8949062e1944152880b0cc2252c4a48651023e203440787dd0f961e9c6af87890c7622b44218baf1b2e1bd403a84f304de367a660cd8f1776369c2d68cc11016196c3288317121933062d6851b0f621df42c485391982241c434889b13ba2bca660c5ad0f622c7c3be8d431982238415888ca99831e243be87b1083a18ec6a28c5b195633026d3c90f1b4e202c55089509b4f1df46a18d918542234a5ddc905125224b45dd8d908dbb146c31d85630dba366a6cfc63b08e202840ed4d9b8a3618ec413856118520d9419f4d918b5a36426cbc94b1292205c5d489b7936e0b42660c2c70b5a33045f188110d5a35c26c8c9711016338414f88de88fb11f41464d8f84c61a0c59f8a8b0a0620f22eac9e513fe175453f4d8b8d0e2d4c5d288ae8b8f19fc2e3874310d522861f088a094db186453686128fd7004400a87ea98ab176462a4d878022005400987d08fd7004c3f54d858bb224aa6bec57709462eaa6bdcc5b17c50f561ea8416884f109c1b28b109af32a344c180c904fd351e5618c43131235160688448988716c40d289bc96d318dc62148a180462282552c637154902460488b689333107c6a240b184e202c23bbcc010eed228660088a08277300409d42db85b6333218ac0390629182e26a860a8ad318ec2b4411f8ca2047a183c637133105ee183817a974318dc5d04b6980422da2015c63700552d6e0428b5a917701ac45d43eb8a0a0faa4fec63713f9201e31b880694fb18dc53e4c418c6e31025afc63716bd31de2938d46870b19441c24a278c76289a4ecc63b13b10dae63b836a8c9b01ac3264b3d8c6e2cf221ec43d1b3d2dde2918b76904f18ec4134a618ca229826a2c653096d342e31b8d4494cb18dc53246b78c6e1ada058c423016132c631b8d0a872b18cc1ca402d8c6e00b25b9c42f0fe9263e2368b7287f714bc4c743e789aa32c21dec3bd07cd0dc61fd83709a3b0ef468e40bb890602ea02dc22700b535d64c48a8d12d2351c4c14a9199220d0217fc50b05fd17fe10582111522142c2ff4d7381a22bca6b8c09101260c026b6c0d10f01357e27a8d5182de14426a3c5e1038e158a694c5e1046e158a692c5df12d1345e4ab88b9111225342cd8be29a1b0d746af4cf7879e17425b0c49709122d842434cf1921a240c62ac59b18a91f7e30d87df082932de1e7855295b710a456d44a79756) (ReplayFast.packedGroup 6 0x19444a44007966e2f4c5f3831f0a6207fc15b8191196601ac04683f709fe140c280800700a219cc5338c8504d92f9e10484ff08623484230811d09552f4e28185011782004c2984bc792a6255c4a6859b178b248449d89530ebe255a5d4c94f120232c447645918c4a16425ccc67f14a11aae60b8b991242255c355895a9733257c3f989ff0cb625643d78922967f166c4e84ab781b60af236dc8390ce21b6c3c049f1854e153c23d89af17f2257a455c953129a168c4ad42bb93ea134c25e81fb04c2105459f82ba8feb22ac47347eb92ae252c4a888fd11d2147465845c1834623fa227c17505f50af667782df04320af218bc081107908b621883e708c22ccc3c983cc84130a6c21885c10cfa1a0c10484ff18ba124c4dd80ff02020c5c3fa8b61053e1aa44d08a97052a09145d78c170bae2ccc15b822d065a0b04227866310161ec45e34317841213fc55b8493086218d41928daa841317043418209062e12742b8834f157e01f44f84317841210c41508317068618d4298819303221faa1e4c00f05190c5e2878209093a10c414a8b328413170433e82090d062564491829b1226255469985d90f7a1f6c69c829f11d9082610485c10cfa0a6c21883c9025e0f3415c85010f260c5c1fb8afa8f73119c06b83c884130a6c2e08683041219f414a87b9053e0b1c60b844f17522b444b788e70c522e625d4c80b101a33843ee88e911ba2ea44734bc18a02140c00a444f88fe113a5ddc7b10b1100ee008801500750826487890d0b3a08224f8c431093a31ec1a7881d09a62cb420b83968b83170428086788413243c104890c8b83170433b82a113e12e4650282ba93e302141fa8245148219e427f89f0841308244834b6b825a2bb25acc50110792d266ca892c967f016c30a4b1795662ff458b4b1984862902576c085011d2b960dd82bc958324e45f88470811f023c15f48919122253a0cdc12f0336264a193cbfd064e2ace0348bfa89b3133426c8743155207f415e419b83362b9254dc015002600f21e5c3cb025220e42a98671069a2aa21e5c4cd064e0f2c65b4a8b87f22684268812f10860caa3bdca67056e0afc10f877a951318f415b4a4b914a25d42e949958a46163a1d9c3b307b9039e042808918d606ac073422d929e25644898901045a23b2456c52d0a5e0202421c52d0a5e020a420cb9f068b0dac1a280828fdf07cc12447eb851a003c15f4557996a01b2270c99303fe07ec4dc8080862f18d41e4852d025e33541db8ce9062d0f264d086350a5a0c6c5ac42258aae08942a9431780d20bca01fc03f086e13fc18b849717d60db433c867d0d060f241e6803d134213843f5444f982e113c4a547eb85420a7c027864918750c5e01f84ff19fa2a2c18b44fd86b2265218bc03f09fe210c42084370cf618d427e85d70a320a7c14a8583115a0fe460b8317194a13243f78bfd0fd60b1c15b81f314c122b627f867903e2192c5f5484389fe262a420c03f086e268442084ff0c6a0f341ca852d00811b1e423888111621b1a30dc84310fa22b4363403d808200f424746118c36184412082688b0724c446b85831202253c47689230c5e002a51fc5a311f528761cf839d07a2105a4e3c6ff03512136426890c913b240c665890c89cb134427284ca91232554480891312b22d8c47641898b3631540c448539722123a426c79b181e14523f7c90519e2243a3f5c8fb12a208b447347818ce20f745544775986623f236dc3b315511ace26d8743107206cc2aa46b1886e121c04b84c88c7b089c17944fd893610dc62e80fd16fa13f40f8848a8be306ec15b45c18f6e20f201fc29b007d129e1d583bd138d11d631e8802871b24343cd838c889f242c472894f1292096432885d917890c5e18b894a866f264c4dc87d4862f253c48d8ccb12910b4e2e08bc0807f0a5401f4229925a2bb449842098ebe240a0c4caff11b905c603381b70e6903c64528ccd00d900fe0b8803f124a241c47a8841127a0b1c49b80f115e2202c150877d0d6103c649b8939023e0a844058c51119500fe01f818901e2070648785d9121906260b8803f1082175c3f581890382227433d84eb1a02113a0e0c5d911f610740e0877d1a86316c10482a11121082631d81c10f1232ac2ef85e10bae08241d7847284130b1c5c7816f1abe05743d087ab13fe1ab42f883168383175c3d1880b062e17bc1d7850c8313175c024895904c61a0c4d58b3f0a0611ea024c5d912a900fe0b8803f101601244208913121a03c45a3890e81e3098c3418b3f0f6e01ea047cce9040101260b88841007e202c426817110820a7c01f880b0fb61e8c3f5804906c618ec20e81c1058e0c5c32f8d5f0c4a18a43ba8a2d104e34bc27987bb0f8227943b386f71412351419b8a7f18b62bcc047847510420cbc07882d30db61b7c4c486950d7e08240e3818883830ddc4768d3903822562024c171053e00fc40587db0f461d043f58229058e197c6af86250c5234bc4298049089f0a8450e41c18ad6129a024cd2f058e1fbc5778cad083a1dd431d82591ada1e042fe8301004603242858c8313122a345b68d290d660d943e1804913061c540e04229908223b449182a10ae2235c525825915fe200c2cc82c105720adc097800f10020a342aa8229089d22a61638c10909b22746ad89009043103c4f185fc8d63))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90416d800687cf082413342db85b6097a120c6510a3a290466a812f03e60e8c15c859505821f2c4068ad081330824457800708620f9c691860b093e133c3108cf70ce2281452080b31685025e2818501000e0ddc1048443095e025c2eb8673013209045e0801100260a9c00e87d5167e27c46bb840706b7026c4da8d1c8483001c281850108620d6c1208343069630942618793099d130e5df82a3810222941f642418f260d6c27f8209000e025c33980990a0612ec32282410a022bec40d82a311250d6e3c98097048a290404b8baf000e19cc04c85030a02130c1968343069602041f682c11576273c60b8a1f13fe14e4604835b1292252c08f890a89af0f9468e44c3812e091423b800689830454231447788621184690849f18ea2e4204cc4d5150e19ac3378099044e174204bc793012d109e32886b688430f0428643f792aa14744a74397872e0e6402685808657146431a42d98b02013c1cd40978a06140441e82d9012e229415b81fb01e1025e10484ff0862001c62480970a0614041a58afb10360a3c44942d985b20cac55d837d999a155a0decd21037a097a195c32b000d0d6e47d88fd17d22402195c34b00d601a42188b2111650b66104809704cf1a3c33b425f886211843038d20812f097c0038af50ce22aa417282e7069622cc04b8d23002e29046c48b4284bf13fc00384310b9a269412f8c490dd228340078b4284bf140c2808007012e02641db8aa919aa0fb4040409988620d2c1e7860b099d025e00c83431166182c31040518a4a109a018c91b104e24d2003c209006224844a9805112b619440038d8b12ae103c2ec859d10dd01ee0db85c30ab5001e03d8051000e0b6404c84310992132c4c98097025a2bdc247407b806208240288d6f000e01ec04cc26d13e901ee018820900a235bc0038431099604b46ae854f0bce19ea028c031000e082421884d50f0a19fc265807b12220144358849500c310c426a84c9099604a4133867b0dd2360c63a8d2280a324844ab89530bb2103c26a8523117222242188bf312762f141b18d050b42167c56287c10f7a1d9c3d387db06fe34dc69c832d04a2024406f8d230a2a319c63a84f5020a272a01ec35d06fa214a018c051041200c426a809909a627d426b800708622d4c54b83cd09fa175c1ad85d70842268401e852d06920cac11280610b0e257c0d987f30ff2097c4ff87dd0b320fda1adc92312aa2564207895f167e1fe44a787dd134217dc01e85990a5a0d2456b42d98412216204cc007006227d4269805116a613541e682d9187219ec15b835b10ae175c2f581fd09820ff404180990843305c4af87f30ff227fc3ee83f78cb619444ef4051806227d4028800704db19ec67481af8bd2179c096883c81c724dc48e89d912910146104803109aa0142018c0070862132426580970062038c24780b902ca2b7c54b40e3841200c400f8431000e132c264812901c610c464c8ce70986173c29781af0aa9038e218800701c500c60188431000e132404b84cb04da123c0b283f70d5109b613680310862001c26484cb132604b41da860100260fde1fc867a856b20e4036867104461552136c007006210c426584c9132604a40968267076a0adc55483b11602361c009826c84cf0ad439b86708063001c0188267152e19e418bc24505770c1415b42678862001c2648089172e038e10480df09963484230811d18e901ee3408784806300c40038d5c8063082401880518d1e001c33c4031811210c400384c9172e132c69183e7028202d427086e9023a038a003c50100a2001c1048503003e00c415d854e8063001c104801f0a0201444fa84ff0a0613ac018868704ce0fdc18b8a6c8063001c104801f00a227d41018b990576140c28084ff09d62f0458080111b0e004c23d807b06c61f5439d80310ee219444af87f10ff6284c08487a71942178c2f28d5f0d890aee28085e905750d1e4af899b0d2101460038b9909fe13ac1048051068e140c104850100a2153c003801f09fe10c44d08421184a0d2466a8080884310c469084610956037406b85cf117e154a1a3c95b12a60d1c4a643f78bd21a1c1328a6c868f248449d83630a462fcc38487870f7611dc4e68566866324444a688ab06c6254c291895b0ca2222442788ff06a625bc411880b06621ec43c487bd19c225945408567030210a45574051800e13fc281850109d601443438ba50cee0c5e5808d870bae09861b181ef82121fc44af40518a0614042188be7184a0fdc66a80510692268418b405189fe10c40288635063e14c40c8828d0526206a028c129000e082400f8b9909fe2fcc28185010842321441e867303de1054028806c83df0cb41a38ab307da07ba028c26100a106f609481490571014630a863d12e9001e3c980070a06140427f805117ce12e4612834906a20fdc66a812900da18040d7801303fe14bc0de8555056e292c31e46018faa00743f687d1180e1f9a136c7d50d4e0072028c007083213fc1048431134201441968c25069233543ea801d0fda1f9451587d080a310c469084610956037406b88390db61e0404084c7011d001e10484ff09d6001c26a8bc70d56257c3fc87fb132e1e9c699850d0ca2303a003c209175e13fc59b8bd317ce0cb418f853103fe0adc1608007182e1804411895f0fe6287c4ff853918ae) (ReplayFast.packedGroup 6 0x257c3fd87a718021fc452287f9132e1f743f98a1f002601fc49a809d012f27344c2407f92be1fec3d387f9132e1fcc50f859b156a0f645648541066a01fc5348907164e2cfc6468407151a1d5c1b4407f9a1606744af87f3143e166c2a08ac907b22ad43f88a450f8e279420e8cab18fe02744ee8d73049e2a3407787170ed231140fc85db0075004e49289290b362c7c6858a650bb2067436e40118456140c28084ff09d6001c00885d70ce60fd4122801317e608a46b78c39051a358c4af80e9160d004e5f984af056e004c1608aa9178e2ebc4af83bb0fe61fe43fd8a1f14421f1c3b289970f4e183c2008c0301c6158c01885611a9e28f41ec8c8d151a1c5c3b481f9055a00ee0b684d71051004e3ff82b68023010400384ff0a0213ac33b868f00f600445f98013003204bc5208cd5076e366415c81f307460eec1e782c10c6a2c8428c855b00762002009c6770d1e01ec02080130c6901ee3a184bd0c41010626289a718d5004e27f8bf30a0219dc3478419000e140c27584af0a3222b45e3895f0fe61fe43f887fb143e1f1c3b28997148a1e9c30784011806072c1948015191a004c554866700821e041d984c7134e0202020c31f06ad004e51e83d915922a343b48717132e313433883ed0b32020429c853b150a2f8c185819d122e247c21184a70459004613380110afe161c07389a08023106400384ff09d631ac008807f00260eec1ee83a3098e0afc0f982b9058218d428c8bf30b0e00ee0ea803b1242254c4ab8a71122100ee4af87f30ff21fc43fd8a210f8e1f743b28997148a1e9c30784011806072c00a8c8d166203a461b883b10ea245c49c8a69130a2c9c20785971a9e0d7c10686291af10056492892d1a0a2452009caa906f9004633b8667199a20e42bf4007802227d4003826d002900462188007099600540d7867b000f004c0088007069e143a008c013002a001c01d856d00222bec06d89f5012e0a9a01dc50f002500463c985010a06004c0088019002a2e64003812f19aa0ae41db8413079e276c55940138a06140400a8b99000e0824009832d069e346c003801306960d0c0de85030a020a8a009c1bd0a06140400a8007041212ec0e88bc10026010401d801f0736104c036807b050d0a9e0db855a850f10c45e9863483a31e4c0de8d21000e191427f881b051a0a1c12182b6837b140c28080151732001c10481bd065a0d3c68d80150bd21c6c0de80070686020400a85e90a022e640ff81d10ef5097e63a82b8837b1e4c0de8006822b16b447e40999296233c61788031215025e02d88b6810715d450a401d86b219ea00ac097000e026400a834f097600741e4406183622f3200ec4d505b5005604c8097041210c4195801512a6255c4a68061065a0e1400e800680c3082400a8953129a255c2cd8099012e001c1bb8443095e118c4ad85d90e121f642fb840704bd005621880990656025c003801506860d2c0308c17010627d422f82bd19de04bc0cb81ad14521e5a041c00706960d0c21883370991018604c8007012e007621884d51892018200ac09905ae27d4269801d002a04bc55b401d85be25e200ac09905ae27d416f8cb5022a082423b8097000e191400a836b01060c9433d83f305220b6200ac01508f60a9c3ea842700390b5e23b8097013210c426484cb025a257c3f987c705ae01ac16f8321076a0cde6a0867a8643138415b42d78862132c09684c90746348457d8c1704120c841d8833707da0b5c42c433793721f9c19b801d0ca20b4223bc0970132118e003864500c108b62ec8ced03f205b204cc097000e02641a7822d09aa0f26003834f086219ec31a8a8b0bd60f34456425f8ca214745a38693101a1f2c1ad89ae845b10c426589930252097a08ac12d19d1026604c84d513ea025c0038209086204541a186350cf214c434781fd0575045604c84d509a627d404b80070412045433d850f0cf20d64116868f09222aec0818857056e0a3414b81fd03a50e5e0f9816c822b025c00382090862127c23381150cf617ac1fe83f3072d045604b867b048e045204cc097000e10c426484cb025a19ec1fc8d8307ea026463a846309220f2204cc431012e132c096867b09920fe41fa8d83000e127c26040978f26025c21880990a06001c1a78afb0a0220f41f3c8ad0c690b6e41c8af48483091433b4099812e001c1a78d210862318c24f8c751342023c0038097069e02641218d21048202cc1464241812e001c1a781bc82db16442c94099948211da04bc209012e254c4ab894d0a3a026419683e70482026604c8209012e22bc115894d12ae254c444884f09d6001c32288d505b627d426a820312b62a8440787a70a1a14440b9816d19050b6e04c80970412254c4ab85d909fe001c3228afb103612ec4a6859b115e0b6c4ad85cd0e121f642fb840309860afc15b84c707ba2292261c1fb03fe01b41d987e485b708244578b430dd10266104809712a625344ab851d01320cb416d83e789aa0e164ad86510d250b6e04c8241984a001c1a58343065a082404b8953129a140c2808cd50fca0fb41608aa910aa256a04cc7930412025c47f8953129a255c27f893b115e001c1bb84430132256c12085d7048a2fcc1c28709056e1eec3ec82c1033e347c614885514c20cfc672871f0ea90906104895712b60f9c104894d0b36)) (q (ReplayFast.packedGroup 6 0x24ac49889290277257c38487f281e3082445682d302e203c206ac647000e13ac00885ed09fe2fcc59a80d5083a01041bb822b0fe61fc43fd89e5148a1e9c63f809d1956300453f850d0a2210841f0841102a21dca08dc27104de357c0ed40d5906e228c438892b179624144798931058e282c32888070fe61fc43fe8a130b5616a45108a450d5a2edc35086c1151a1b5439280d50da211c4138826f06ca260a06ac62f08522b6c13e827f033203540bb82308083004408d85c709fe08ac27580410396213c444895312762444490895b034219443c3878913fe1e8c32f8d5f059204ea0e5c0110236171c27f822b09d6072c41d8875126e241c48b893d0ca2257c3f987fb13fe1e9c32f8511059205bc09d41cb8082046c00380110b8e09cc27f8bf30bda13ac505841d0fe61fc43fd8a1313ca27fc52287a71412072c63f8d81180229fc3288bb715e2196c2868af3084230742d588a114310106020811b000e00442e384ff09d624bc492892b122a24c43fb895f01d21fcc384811f1251046e00884ff09d6001c11e8b350236254c49d892112b60d4c0d08be515e1046e0038011166a13ac27f823d0bda046c4538287139d046e32385010022092c08d8007166a13ac27f823d003e1fcc3f88a4504da072a08dc11b11590a1e41d887511ea241c539893c84db13fc275841d1b0219442ea424b80222cd427f8bf3045613ac125893b06622482125c00700222cd427584ff0c8e1fcc3f889ff148a072c19487090c1a33fc491423d97e624bc4928bcb122a1fdc1b18a0b01d21fe44cb8b7a841317a40978a41057208f445284130c2a016c1e78cd482370064003812f166a2c5c15c4011800e00fc008407b99ba1a6a008c11b00820044281807b0c6a082445f407b89d6001c27f893b125e10744ab89530bb2148c5b6835d17e6039c4ff8a1f145a24844a6859b15421a4429d895b065a01ea08dc4ff002213ac08d890705262d34465411d968e24f208dc01109d6046c4af890d0ff61e9c149879b0a21046e27f8bf30022001c281850109d604745f8895f0fe2291423980e90235047627f8bf309d60474114c41d12be1fc4522847301d21fe44cb8286841304bc5208a0d0d1e10b208ec11d09fe2fcc00880070a0213ac2ec81ef06ba0d8c48a895f03a31fe43f887fd132e29143568985037e2e240df841b0c6a0a34148831b052602cc254804f1692287416085470511047627f8bf3000e13ac5d7895f0fe61fe43fd8a1f0fba265c3d38c01023a20ec4928937127229a44838935173631546468b27167e30a42cd8335080e17e41b482571651047600384eb09fe257c3f88a4517e60044139822b0a0204240de8c7f06ba0a4414985810952013c50e411b90f60a3434782430dd101ee0cb80410a02001c1718a0d00f62b3c59086710252039408e811b07aa0e620dec95f0ff2265c3ee87f3143e24ac482892d1252166c6858ab50bb226146cd8aff0bf214843aa82570e0d04264af87fb0f4e30043f88a450ff2265c3ee87f3143e100419481cb147a005463f8c8d15922ec42cd85d9130a2bfc2fc852101eb095c4bd40118022254c47f89110082255c2ec8523000e24bc27584ff1276293c20e8bf3045612bc5b680e70006082415288d5023e18d407a88ac81cf1e1c3dd8097186d000e4ab894d0b36176445c884f143e1f1c68b83d91592000c02c86c10ede1c740fc803a802313fc0088377000e13ac25780e7021224b449c8a0b0fe229141144109800e13fc5f984eb12be1fe43f88997148a042447988fb0c8623d45ff89cd0139042600384eb09fe257c3f88a45095e00441bb80e7021224ac1148936823f18d44568b190519042600384eb09fe257c3fd87a71802286c3fc89970fba1fcc3e38a2113fe279402084af00220ddc073853317e606f4125883b10ea29a44838523130a2c9c646811f127a01ec41a8673134204241368d531196074415184070a1907464af87f313ca0c2c0e880f501010a8e1b487590e9e2a44223426d92be1fcc51087c70ff21f7429187fb0f4e13ac646807b021201044d089e501d209b40e8c30b061a0742136c0e9037e148c1364109837e189c08485990b3e16843388a8d0582353c611424b800e13fc5f984af09d600441bb824b01cd0a1e37789848497092c0de426d84da18a4138826f0212260c2cf8c0484db010431a88ad025e0ae405f82c101820c1a125c95f0fe229142758229813a0104104c815048629041f341d18102112c0978966837b001c275895f0ff61e9c60087f1148a1fe44cb87f313fe13fc257883710e22494482811f130a2c9c1b38931037e01ec5c481af92be1fe44cb85d9033e1fec3d387dd0fe61f1c5108c8d0c4e17640d785f913a20b4412b840d15a906be2cc859f0b4219c454682c11a9e2b6a084c5f90b1e092c3f740e797e6038e4af87fb0f4e30043f88a450fe6279450f822b01c624b4442884b17e224e44a8890f11fa252c5608d7315860f6428940e392be1fec3d38c010fe229143fc89970fba1fcc50f8baf00fe23cc47d88651056190c61988ef11f223d431f85631852067c0848c8d06ce027412b89e30a422a34077898280ff257c3fd87a718021fc452287f313ca287c5d7807f1256211c4408937129226fc6b9841d18fe0274621836715860d9454686c70cae03bc668898280ff) (ReplayFast.packedGroup 6 0x32ac3fc89970fba14cc008822b139219ec2eb819f104e04ec083411b92be1fcc4ff89e51412107408d88b512b234fc3288af115e6196c68882770b52286208dc41d12be1fc452287f9132e148c4e485d90d4e067c08d41898082004417b8858823710744af87f1148a32ac3fc89970fba32b409d809708e503562368bf304562ebc60b895f0fe627944ff8a0910b20bdc06a88b11b4a25544a88949067a198c51489bf1a22083a06ac95f0fe627fc06a89591542252a06ac95f0fe6279450487f9132e27fc2ec8985168e03544a7407f8082004400389311aba01fa078c735036601b203fc92b01e224b2020c01102d601fc020841d08da2fcc1158b4b113621a4488890f121a046c4af85230bb21a9c29987f90fe21f744cb8a451392067c04b813b0139046e2368bf301ce2d2c48640e792be1fcc4f28a090ff2265c2ec898501aa2d2c48540d592be1fe43ee8cad0fe6279450f8d0b0b362b240c085f903ae082c12d89870e4635cc38081a6818b15ec146407f808208ac0428089002212bc03f895712a606bc47f80030cf60fd41228a41115a06bc4a985d9117222242368bf30456022406a84f509e601dc362873901ce23ac12c80c50e7e1f642fe82f505fd031647f82f711d609642ec88b9109e10744f28d4505ea0adc15982c11552041417c83bb0e821c443de8a270189039e4a981d5023629c449040d5948222b44a985230bb222e4444841d045602245b68a2d06ce248408d88eb04b2039c03b873905ea0adc14682c101d2035417c40e784b205bc15b828d058203a418080d58e7a30da001c9570bb222e4444884f083a25342cd800309ea13cc4b486610fb230a42fb85f904ae278c5418d4513e61f32001c52312ae176420e846d17e62db407389e51a8a000a03fc07f002219ec1228a41115a1ba42eb8041083a11b45f9822b011212bc4af87f30ff21fc43fe89e5132e29145048cab01aa067c0c488b512a223f427a84f30a462ffc5138d730d7e158448f86f308de046c09280b102f223a20c4c41d12be1fc45228cab0ffa1ab43fc87dd08da08ac0428089195a062427a84f300ee1ce415b82f5057e0b046428a748313257c3fc87dd195a265c0cf841d0fe2291465585330456148c51389c9027713d4351875515222cf208fcaff19c6168464141098816208206ac46d17e6010420e895f0fe2291403f847301d20214044843d023d01fe02082f7083a11b45f980070456021404484af175e257c3f987f90fe2287c4f287dd132e29145048cab01aa175c1fa82450dd2290403f89c90ac20d74084828d057e040c6428119022e160450e8bb1031200c2084c41d116225444a488fb09ea351c4b440e392be1ff435687f90fba1fcc4f28a1f1a16351c2ff81a681ab004433d407f88da08ac084837701c501062368bf3000e08ac4978041120a2cd4175892b01aa24b2020c22b000e21c4451804109e613d403b8739125e00440b5813b00fd06be17181a1864232d43a1413b800e24ac0b5892d045602244af86a70ffa2454356867b048a2904456811b11be0adc17a813a823715d435983ca80ff24ac49685d9125e0bdc2368bf31252257c0de8d0b0b361fe45b1819d068e1f744cb86dc8083001c497846d17e608ac008816b0082046c4824041800e11b4497801102d624b449585d903de01045f9822b095e0bdc03f883505ee0d9c1ae816b125a21c44518837125e11b4044895f0ff21fc40e88997148a23cc4c281bf10ae0a3433480e9035e11ca03fc92f08da2fcc03f416b8bd2267203fc46d021224b40de837700fd0046008850316b104ee1608c12816f00d45c7401f883a1fcc3f887fb1426279452287a7176e2bcc63f809d1956143428883e1016d0046003803f002213fc275800717e6007c09d8d8b0273254c4ad892f1276255c5a389ff01cd007e27f801109d604e449b81a1166a17a43438265003e24f430986190ca21664201816b12bd068627f8139126e004449c895f0fe627fc09d811c8273004431c813882d71fcc3fd89ff0f4e197428a82c102d504e627f8bf300220bdc11584eb02360684083888512a225643288523083a257c3f987f90fe21fec50989e5132e29143d38bb715e6272404e80b70a21041e17b82291102257c3f987f10ff6279452287a715e6027463f8511020e0d9c0a881388343004409dc68105ba090415b411b85ee001c495892d01aa0bac49880f192be330c3f940d58bb224a44af859b1a161fcc3fc8a1f0fba265c55a85f9130a366c10581d70ea6096a020c92b125a24542ec8260802300441318040816f054408380b6808301041bb84ff17e6004400f80070bda08ac2758b3501aa222445c895312762444497895b0a461074328811b11fe03c44a68aa11016203c3be87890f4e2b0c63f850d1abe0d9c5e8411b927622e44278bf314f6202c407878913461e9c08d8c7e81ab004459a8041003e13fc06a8937120e24f43288b5511ea03c409d893481ab001c0088b3500820ddc27f8bf3003e17b427580d501e2257c0b8841d175e08ac3f987f90fe21fec50f89e513fe281c52287a7141231fc04e8cab180206841b381cb121a25246468c4719ea144a0e5c9ff13ca1944384890b15fa29fc5788d5f08420b2430d41a181d208ac4aa8913129e32341b38ac916620a344768293037e094c3bb88d682e3))) (q (q (ReplayFast.packedGroup 6 0x4c0018437002219ec33c85e707f20ff41f9868f099213444be8487025203f427484ad07ae01fc14b82d88077004c0018011007601fe21b867b07f2049201dc01116962ebc0098003133e001c1ef843708da007c257867b0cf2175c1fc83fd099225f42438b2b0e86136c33480e901fa12b410180e5056e2df4326895f06ee07cc0fe87f30ff21fec2988a1f13ca1f1c3ee8a1b06160e4c3978cad00fe01d41b487590e9e1d2c5538627088e2a442cd803a80ff1fec50d87f9132e18dc41b89051252232403f88f319120da45588b2880ff28c449440758c6e27844af4013800610dc00f801103362a6c0968b6b00361392001c0d50026000c00384af17e6362c4ad89531276255c637807f0b3a2d1c03a880d0f9633b406240d58026000c00886790d0e035400980110cf21a1c33d835900060f3442481bf0bae00c44af8011079a007c33d85eb108606fc2eb86370fe61fe44ff8997016215a42b183450c4a1a945ec40b18c6e2ffc4aa40318c6e2ebc54f40138006007c0088007006219ec33c868f0bce153c058812d064e004a062c651199616744db40b192b6254c328801f0022153c5b5812d00260afc16082e103e606340c98af1101a1edc33d87cb0d1e18142eb89950e6a22aa018c0070006007c008867b0bae19e434786050bce20f45b5812d0026006c15f84e505820c9c1708375031a064c20d82930e6a12a45d781710522257c02787f30ff211444f289ff132e2b64223833b0061004e09682b8800700445a58013000e007c008867b17020d6406288ff059e0fcc1fc85d712ae24bc49d841d12222fcc2578003024a18cc1aa84d9025212fc41c87810ce20cb425c8aa90aaa0d340c58921051a0d8c20780e910a1000e4ab8953127622244278bf3178e253400183770b362d8c67688eb0efe1b9c39686d3053a2352009c0110026038c0588b811271038e5c089508163004c0088bf30162267c0438007003e19ec2eb83fd07e6031450587f90ff6265c50d8007144e2ffc48f81bf051a03a4397829d022e04641cf839909721602058c011003e025e33d8b810bd5005668a878c802717b45f9801f0022001c33d85d706b217ac1fe83f3018a004c47a8925120e24dc4af87f90ff6265c50d8bff037e0a340748d5311960a7408b8119186a238409789d68027001c00f85ed002219ec2f583df0bae2fcc4af87f30ff21fc44f287dd132e2914656819f00262414434890d08021a9c04b809d002a14cc083813b16ee236a00ac95f0ff2039c0d7890a8027001c5f9801f0bda004433d8359018a175c4af87f9132e067c3ee8cad0fe627942f583df07e60fe432c84af002624ac423888111f635cc0b5811b0b320054092835509b212fc338878115520eec1a68821123900564af87f313ca35cc20e8881108e1fe44cb8a1f175e25246218ac31aea2a34138865713f9004e0038bf3003e17b4008867b06b203142eb895f0ff2265c0cf87dd195a1fc452287f313ca17ac1ef83f307fa0fe425785230d4e261462681bf051a03a422e8013083a05ac04e8015180602c4299810702762ddc46c40b192be1fe44cb8523189a26143ee8cad0fe6287c61988f915fe33b429080e312d100564af87f9132e148c62687dd023a067c65687f313ca1ff46b9811b0b3e35d454686ed0161004e003895f0ff2265c3f98a1f0bda004400a88f30026049421f81a10205049631a812509a1004e4cb87dd002624a40d7c59b19d9068608b8119025f0e7c25c8398818b0b8c3748a0d025204bc0628d57031e062610c8200820f15d4083416b94161fec3d38d5e82731edc55c4125825e210a08fc2c305f102c66b98125016102061b38080823b095c2d085f881c71c0407141078cf60fe4083874314fe0e2c1968a8a820f264c2668843020d046e6568a090bf217dc68989e2820f2104094883881eb168412a85f8810313cc63f404182ee231a00fc007007e004400f8679062e19ea00fc01f002219e433d85e90d1d007e020801102d6255c00f893b086e001c49788b911120214044819b035e2d2c4a9867b11fe24441fa828d01d203f45be88d5117e354c4a686e30b361aba020c0111aba010400f801101aa2a5c040867881ab24dc49c895f14020472040c24505761a3a020c0110c6e007c11580850112001c0d78b4b02d6010433d86790bae0fd412281a1057e0a3452082c10cd20b9c17280e9112a02040bf895f0fe61fe43fd87fd143e27943e387dd132e286c35680d5086e2df407e84c91342146400083930e5e0acc1d18c4d0ac632b40ea81c90e16312c07a890b0cc223ba07ac71901ea354c6a388ce81eb1f7447c8c330c7e095c11640d584560214044883b10ea24dc4838939190a364c470817502de047a020c007002206bc0b58b4b0c6e007c1158837114624944958bcb11e624144968a9712be176412287f30ff21fec3fe8a21132e286c356856117fe0d744be80e901fa0adc46482b305822aa40bb8ab103aa353c1dd80f50601007e1158011000e12bc236804117e6007c6ae807f92b6254c32888b9111211b44ab813918de2d1c2ce84f309ea203435187cb0ede3474168401f802235740038011008201fc06a853308da2fcc115895f0fe627944ff8189023625544a8890d020e189432d865f003e16cc2da8d1109ea13cc363410792be22c420e87f1148a) (ReplayFast.packedGroup 6 0x36a1dfcb3913d50ede2768aeb13d50ed6276861d01c90e9e0ce83a719a10ece1a08bdf08210ec64af899b1051032e06581b1026106962d882c3034a335a069c9e501a634ea1d3c6270c5618bc22243a382da16542ee85db09490e7e1bc8446872704c431a41a18342112219ecc4d1ae904be011833c80af015c09740b9800602e200ec1670039014631d805086d710e41b543558c6e0d52094c523025104ae0958aec87170bac5b0424d8866317a098c4330261036e06d824c825704ac12640ff81fe093206bc0d7049902f605e824c826310d412640b5816a093204fc09f0499006600c8130802f005c0984103802e040a1b7c36f093212321c2c22d12a10df620f83c116bd0dd64a384ed12790a1e150828686d721fc243435f922605dc46b435790161c4458a4287850e243a1aac41d14ae282a0b5c6710ab60b040b5434d8c5e11221a2c4ed0006250a19ec4b5096604d4187897e8027004c3a6431b82ea1452181c069134a323a170c00305c207b203dc2590b3601ec5ab41ed90be07b44aa42e1801619f405c42d39532207c2e58ba2817319e433b83ff06b217ac43d8245056e0afc17380b902610176150805c85170b4c53d42698caa2542132c5050ce907b632a894683a3194c13240e391a6332c468405d887610e407185070a0a02ec02e40e3853610bc21b86330cf219ec33e86830bae074414680e90c920a7c13489591226235c48089310b06248c06780e283a319e433d81d107fa07b2134cca510be09a444e890e84d329ec40586e507261cbc6b5885a83db192c145848c83a310e41b983f50202192c246405b80b624aa071c177081e0b6451287a30f4a1b942a1837b0225016e46889411aca23ea017c3a7151d002e14d84810016038c181805b0aee15e40f6868903a2297c17088f31252245449388df124a13b44f581a30a360d8c5b687870bae287c613831b00d60f4c30b826304d1002e14d82a1005e120422180e300b615dc2bc81ed0d12074419e800b0cf213ac33b85d714590cf60f68bae805f0a8402d857703da246c28d83031232240c44f857911ba20cc43680e3118e074447881a31aca033c4f787830e6200ba071c30305c21204071433791ba2a0447043038d12294401f42e18d120b8440c400b801623d202dc68900b6297a05fc0bf0499087e41e81170bd226aa02dc21f0f22051402d82b8843f1a24335866d15521a240358c5907a60c0c14f861083db1a242b585bf066e19ac336814d043e0c0c03683d707a62e4c0f68610866f16fc344856b0c9e19ac62c80030fbe127418d43318d0a19da197c6f714690ca656e82d8864f1bec3e6432596860802083c66f020e19b2190c003111d01060208902863719ac605866c837314bc0dc4219843219c218bc49718790bfe33c867706b20a0e1ff811680c7152c234402f805e0a04031828304e20b1467c42f5884a107c49e8c2112610bae21d843904990b865548689140504be62185b1025d0b7e48f8af912950b6e50f89e51af50b66207825481b3036412642d797b6066a169ca331a750af631b8980857710d4219824d0c660ab61a78082854f24fc152c9411a16250a151c0031265002e46588e1122e24940058934850f250c49c88fd11a6256427681770ca631a453d427f80062422136c2c10df6203c69e4265881e21ba130cd851259097640f84551049004633e80108297294c224401180220b8c336866f07b6096c00b814b00da0ae405a88ba8297019c0a583be80230b8c336866f07b6096c15b821d103e01b4008814b031a0efa12dc2e30cda19bc563883884ab05dc28b42539236166c48e424b97ba24a2120c28104fa04f41098732847b1084223422d8caa32a2114c41f13d9089e2df8ae2841729b41058b1284330f5c1448d4908be138a096c00d08c904a61d385e30b19034e4ff89e50ca6107c69e865b088e084c09e83c5151a1a8402c86d50eaa1f4c10c822701a609dc094812d0e91089e00280a50a6a0d0210cc9e5083e111c1e286530e420cec19785bb0252034c05280a30e92162c4cc412993ca111c1e28c5b0252260a09bc175026e0c02107c259081e01140bb85170f461e943888b830fba2c541c1855f1a6d082e20a806b04d1082600181ca840b019c27341ef8f3624320e8c68914be0b8c33687911a92051457241bd8006038e0de80e31249072e49f89470b4625020dec0e3179106be4658b0d120d068612e8112833733a424282b8816710bc2338b33016600644dd8da3091505c62d78cb882d7065c141413b834616b466c413986be0d844b5412f937a17e4290820b03ae2c12096cd090a5216ea094ccd104de16ec2958748824b05a408b411b8a3628a208bc0030a11041e1ed84e281cf255c4c2895281cb194c2d6865a81c7107c20e893281ab250c6aa8938818b13b43f987f10ff6279452287a714fe00b4286832d1a19025e048851680ff08841138308807726b44ca401f8e3a07e2009c7170409001e2d485ab0d79000e003803f000500466a48dac800700ec001801f002219ec33c85d700fe256c4a986510026179c4ab868f168e1674291880d0f96163c0f982ba80ff19ec003892f1172222421b8b4b018a254c4888957012e0fe41fe84c909a225f43a180e901fa01fc46a8c73129a19342cd88ff1aa61abc37140c58cfe04e201dc0070076)) (q (ReplayFast.packedGroup 6 0x1a8a18bc03301261afa03bc033012601da174c0930d4109fe04986c080b3024c02c422981261af20f0c093131105e60498a8c821f00cc17440b3812605e201cc27f120d00de4a6896512a500d620f8a7c806712041ab847710ea00dc18b886d054221740018879006600d401c8295053621944348c1f0dc61b9c4f287651aca0e04438832d0166308201bc48108ee21d401b82a110ba000c43c86230c3e21f42468861052a21940d181e104521c3c4388493085e2c2a01bc463189a1f0c38a8037021e11bc246c29f0901043e0878480806f120401b810f852a219201bc7c30f82286c01b8871090200cc01a82a110ba033c08740378e2a12041ab847710ea00dc0198c210ad615cc4428861162a0a6c434448587d619e204ac09516290d5e1ab8481911218dc4af87f9132e118c626447b809215921abc03700660a7c430829510ca000c33e86830d0a21e4446888510d2194c1ab8a7a88f331940d9881e88ef000c43c84250c7600dc01a803909da11e43c5899708c6159a237c1e110c1118e2918880809714bc29684268043024c0108c9700951176248834f0576204a228c63305d6062c2aa444581c211a41a88845051110fe15d8c62887b0fac1414093812622e45118ca6812b281c6ac4093887a22f400588b50126025465387a50fba01242fe443d887a0a6c44d443d887a0a5444b443d91620b1c6b8873f13fe1aea1a1c34308c110ee444884f12d510de14d8908886b09dc1a64433880e13bc28640eb8f1e03ac19e4419826212444c68c8b08ce204c02780db00da0db420c443189e23542216c4070bb62cfa187c6a10d7a1bcc34c830f02b5109e06b8466884729fc196850d194631fa209c41301c910661e9839888272eec40544118f4e0b62198c90d123a0b6446841c185b2233a024c5d7038225dc02441c1882617642eb82e10662070420c82a111a1070620985d903820aac46841c18bae0cc40e0842302ee175c20844238bae0cc43d089ff03820b8453d82950c85106647d890d14f6203c40887a70d5a175c1638177060217cc521867a8827175c1708d9112ee256414a88fd0662243c0bb8a7b101e1e9c208ca470cf510164a485d912950fd62ec891c809301244ac43e7865e2a021e7c637045a273a1e2c121096d0ede63a819a8167124c2b880b284ff13b413f41b9869e15c424e83a1073a0fbc0dc439f852a2444489890d0ca20b04552406380c6038640f82ef01c106de29783c481c3207c0db8289103e06dc26f883908be038210cc2d300c6207c26a8665036e086414480e18ab20fec1e2406381962bd441c85c901c233bc0318634842716c429d4151928636446b288fc81db178469240d3817a1d1a039c59d19f501be46680cf124d017632c806f115610b402e83f5102e196403788ab00e62af420840738cb201bc4558443007e072c1708213170a0a2c32c806f086222aa037c3b700dd01c621284f901da11ca037c39f00de2ebc31b865912be1fe44cb8c4d0fe6000c0e58a5b102e17b41e780d302a21042037c42700de01c4039841882a319641098b8512be1fcc4ff8003039607b45d78a5b084e054453d8aa508260f9c160898f131a0ae41eb814509cd0ede32c80030396084c5c28b4d09e2196400181cb073e084c5c2805d14b6109c40b85ed02ee2d344af84ef0ff61ff420c87a70d5a01c428b8d27170d0e7e32c8213170a000c0f682cb1549017632c8003039607b41bb805d1156084c5c28637175e296c21388170bda257c5aa87f30ff21fec0a883e713fe265c3d384130cbe313465382cb073e0f3c0698411131e26345ae83d719650e7e1098b850cb20174455895f0ff61e9c50d87f9132e1fcc4f283b70c6e2ebc213817704aa2d3420284eb09e2106411c803d073e10bc20843b78cb201744558213170a18dc5d784270c4e106c21183b712be1fcc3fc87fb13fe265c50d87a70006072c20f8411092a0f3c12a8b4d09de05dc32f84eb09e20b2c01e84190473159c11c8560884719642118412876f106c313865900ba22ac1098b850c6e2ebc4af8aa50ff20b1c4cb83e705260f3c1db84eb090e0d745b843b78cb201744558213169a2e12104cceb0cbd0176104841306ee10cc14a83b700ba10d460c8cbf12c110d61e78433052a0f9c1708213170a205c0bb8a7b101e1e9c28884eb12da2eaa219c6590006072c104841305c2084c5c28493093610441e7828b08630a541f343b785420a541f386590006072c104841305c20ddc1098b85079e02cc145841084130a841e78213170a19640bb83b7041110b615083ce8427196410988ab102e1a3419882630cf2179c10fc265043e04940b3847c8427205c3438a6312be205c34387fb0f4e143420182130cf105462768150842713ac32c8003039607b440b8baf14b6109c2cc89db07d6104c4af81518fe61fc43fd89ff148a1e9c32f82130e4218dc2128473176a14446538749096a05440558a0e84cb098c1328b9d1079109e2db85a91291108e2128208883310644a485b90d8d10662d585a30c35104e49b85a31269104649585a312510fd648e85a312350f9e51f88f8879f23442d188ce879b0f340b28016879b36740b28018835b06b414443c38a1a14441e18a388797177c2f7869719250a2e067828a879328cc53d41b9869e0f5420b8a3b0ab601ac0dc43c58a5a) (ReplayFast.packedGroup 6 0x23e40bb82590b5a2b0c28b80ad0bf1038e3298bd50cbe29ec08a847e817f0a841ed8003002202fc14d8295121e23144778d65121a1df44058b46817f0a5417b83db00060044329841f0886196416b829f009e038c2b88497017e18cc112832d088e1df44058a7b1ac102fe00180110ca6268431a838b0a5a13ac1f580ff017e0a340908243197a09b415b40e387b6000c0088653194a0a2c07188c68373028c09a812280930124105800300220a8414d88d712260d7c10f895904c60a7c55f829511da24040dc8931083e12846b280cf09d61e0c1c586eb0d5a043460880e905822f64146426384160124150826304ca127414f804f0645099615088d7127a000c008842506ea0a6c48982651261087e131829b1226082c15088d7000600443418abd142e0a5417a893106ea128448040498416000c02488d7043e125c24e8375126206f414d891304cb128414a8900843f0a7c131864f0d0a2eac10f404984c6082c2518d7d0562193c024868505562242131c29b041615dc2b8857d043f0a54024889084170a7c14d821f1246099449e8003002210941ba84391b021e2c4cb82630416175c4f3421f84ca24f40018011084a0dd421c86830ad6253c28d8b3b16da175c10f89aa88eb011460f426584ca10e61508438882310443f04455800607b221cc29f11da235c14d89131246083c4ac42fd92b6254c4ab85230bb21b82165c17b0cf50aa629684390c69039607284eb19f90a1e285830083a31c6423740e594c61a0c1a284750072039422a825914c61a0c0248b47101a1f746d040e58006004427680e48353050c1e640e581ca000c00884ef09e2298c34189391076194c01c84750b3a2f54405880d0e561f2c16883a50562232c0d482a9064106a60bb86411ad212e2072ca630d0624e423a859d0006039423a8a630d06012400884ef09e224e432980390cb620ec0ea8653101a20443e586ad05a226540c183a5040e06a415886ff0e0a232c1c0827f02ee094411a82cb05f903960ea80030022194c53186830072196428d80e5050e0c842d68971058e202c4068805055e1ec43de87dd0d22162451e83e3033a13e4278846308de1d6c21581d10a1211ea0e8c653061a12341b4827103a2157436844f98f7a109427c863b0dea142413881db0acd0396001801109da09cc28d853303aa000c0088a630d0600e432c84eb127213c427780e50b5a104c40687dd0f96132c23187030a52069c0c188768a532dbc57745138192034421d445588aa238223ac93708ab13b4001801081df257c3fd87a70ff20d1c6768421067e03bc3a6430986a22dd2170c3fb018218cc22a85590ce2065c16087288593053456342a389ba25ca025c633009509ae319846481cb24f449a893901ca0a8a11dc6550bb20b444ca85f90026026a02fc0ed19c5004602f894712820f6c4a182e1127e0a7c471826b121201245b1801111ed02b6586830919b6327416481e1047602b2184c4750cb9017e18483db009225044a182e1127e0a7c4718b570f5a26443e2880d177a017c5f442658d0609921edc683043e19e21e4c44f09350b861ed82e10d0a2422170c2e1061108961128553074229bc2e942e185c20f6c33e89470542233428989270792350a289c2a1119a09cc1ed8683128619f44a3829f11c6013c45481b90e8a104448c450f9002151221bc17716450f6e33c894104d6242414f88e3043e250c05c89471ad60c2614a88f6843f19dc1ff8263043d09ae17b843682f702240428116828f1774017407f8d0219bc336868107b601fc4a688390b96051c184829704d501fe29989a50ba205ec03f450988c61c340e4450797fe15a449b415782ae00ba02cc0590ea90efe1df87be87df0afc121808e86470d3c1ce83a107de2cb4191881c84171a0c4d5820b07e22c4a282c76902f1140e2cd890a8a0301c407544ff8cfe0b4a084c17502de042225ec22f097911e62ba84df08f111762ba84e508ba11e641c847884bb097409844fd8e422d4227ac50516e50816035820489e7036c2324345868a24e21fdc46b08ce207c1fd813089d3161c2ad41b5836a15d463244e5869e322a271c56d18c913863ed87a313f2136434d44db961a233a007c2b70572003c1468bd904862fd226cc16f097103be1c080ef08ed135e1a58c8a89a715d423c815585760552268c05d0cb5133e4ad8ad1129913364d0812a899717843d444c9927613b40018944823f12e408f449389261bca227c2c5089d131e26e881f0ec2172c336443b88ee05e2187c38102f1024e049843a81d7024c07540338066024c18743cb812600cc1e543c38066024c1e140ed8066024c07643a3812600cc1d1402f812600cc017412f8066024c09740578126015a0b8c09302e10b6e019809305b51316049803318c104e601980930271130e019809319f109060498240802b00cc00a40078126001a084c0330126042205bc093016d1306019809310410cf6049833c897f00cc5dc44bd8126261a25dc0930b7912e6019809313c50b5604982d4885700cc215424f8066024c12740ad806602b20edc09303b512b60198c22894f00cc0498b68894b00cc0498c4e893700cc641400980660022249c0330d3912360198694890300cc34c44778066260a237c033012625a2231c03301261b221c0c09300661b121abc0330126)))) (q (q (q (ReplayFast.packedGroup 6 0x217c05341d58bbe1fa20e5c50d08e20f841e141b783b609c417a4107858a2ac466480f2814f029c47b8107127e072c4a382c90fe627fc0088945003e24240ea88cd036e197c5a682c109d60adc15c867b18e6193452a8bb2836f075446680a711ee041c49f81cb128e0b243f989ff0022251400f8909032a18d40db864d0cbe2d3416084eb10ae2f5a01ec177169a145c275803c854b1244643425b81ee27da0e5c0a711ee041c49f8011128a007c48482e304b6086433f894305720a4c639895f0522295456787f911c6065c5038d0702bf06fc146807902370aa46ce4107820e00444a2895f0fe627fc29984d1128d041e05388f705c6041c2cc8ae11286166c4a041078396249c0088945003e24240ea88cd12be1fec50d87f90fba05dc05388f7020e250c08d8197051203040868a7d083a2d341f1815f09f61e742658356805718ac29b802a823700441528944820f00444a2867f10d6041c6a4819702350756053829311ed02760b7809d05f5072e29981d50396251c0088c6d128906560ca813083ab14cc05388f7030b171417182b705720a440dd8acf003a296208ac421067d029e0ea89470022251431b89410a46029c157894312be17642cd859f0fe61fe449f87c7132e2c9c4c281bf022a0bc420d828d134218d4158852d1b3a03fc674808f17660b2a08ac83f04de09c414682b103e6165c1f28313022a0eaa053c011128a20fc0538271030a250c157c67f170202fc0928676814f148c00f89090022251441f82af1286257c17885d90ec606143f987f9081a101c00280a70f8e1f7418382d1023a0b1416b42af8022251433f80bf126629dc15741858a4618dc4af85d90ec61fcc3fc840d080e1f1c4cb82d10b1e2c9c4c283130756061408a42a784e212020eac2c9003e242469887f2803f007c4a381d50d0219dc33c83eb048a34620eac01f128e075434582dd170219dc5fb828283ab007c4a3868105fd070e34084c70d020bb200fc01f038506be24f81ae8387250c0f686870e36049433c401f803e07540088945051e23dc4af87f9132e1f743f989ff05ee18dc41f894110be26142ec82a71b42327c5f784bc803f00444a2828f11ee257c3fc87dd0fe61f1c4ff883f11c60c540e181c51282217c2ec82a70b3a03d44ca8bef04fe007a18ac011128a257c3fc89970c6e26144a042a78b5231b20f6c68716a606c65d283ea832b0a9c4848011128a06544a3895f0fe627fc0f686331282134432d8af114f6166416088f714aa06c422b8558854f25040ca8947054e13ac008894512be1fcc4ff86790d0e2d1c4a142a780222514217895f0fe229143fc8997001a106c4a0863708e603a414788f7051a0ab40df8985128506560ca89090d020a8c524419594ee250c008894505921fcc50f800d0c6625042218637032a0b2453b82a708a606340c58314854f250c00889450ff2265c3ee800d12820a9c2cc8d0519f6246414588e2854f00444a289430fe6287c00686331282110c31b8195927e0a9c2cd842d156a065c3fc89970fe61f1c2ec8bff1a0a06fc1ad839703290a8e26f82a28647050c00b431585620a32188c1bf153902760ae81610139099601582790a7906be098834304c9036e2ba81ae81af035c06d82b284c704c41a1826285fb0a4c5068c73159d0be615b81a983520afa17ac4290e910b5e28283aa859300444af8944856b19fc2df8ae114be0f5c55442b1856e0afc17383cc855f27f449342ad855e00444a2812505590abe38d89090022251433b867f128e07b45aa42ad8cf22e04343894703da2d5448442ab84a201da145c52f055909b61a982fc84cb04c42308465069603640364263826213ca11cc51b145e08e428440dd849a119423080d701ba0d4429782b4814712d425980a307520e9426242258cee2e04092c5e7050604940b38b5b15960a3210fc2e3020e0514506415385f2054c180407780ee2d9a0b5c469018205aa105c83901ba0fea0d9c491171905461db846502a2119a0d7c1b318c905461eb82c909cd04ee47d80cf11a10456240876c81cb0eb40ad40e38dfa32f205fcba5090902b6056864b017e0f6c17f40ad817e039400180110536038c69e80ad101e1e9c08a81050c7606ba08ac63b02a1038e05f82c10536039400180110ca6107c08a87a101c61de437e8b50822b0b0400180110ca613f2071c0e5000600440718d65058e0c42071c0e3161a0a5447740e3852a1b3a056c3db017e0a6c07280030022194c20f8d3d10162014407877d0f121bf43d384b501c62c0c056813b0da202bc10582950229082e29980e5000600446b2826f02a2282453f89b3084212fa09dc0ad0a660f6c05f829b0006004469e880f0f4e03940718b0310161e243be8295022a359409d81518542232a09dcc7f14120c543d9411591ea23c42b88422815b02fc07283db0536000c0088d3d101e1e9c0718baf0159038e6c88b0d121d02b600180110ca602fc072841f053634f440286fd096a1b4405780ad052a34f440787a710161e2432988f511de23e461b83b51abe0abc04080b6815b0f6c14d827305420a7c05640bf87b60a6c15080bf053e0a54056c003002202b4487890b11de236c0d18412815b000c0088653083e038c405880d101e20443be87dd0f4e1ab40a880ad058e350c04c813b118102b646188d91056) (ReplayFast.packedGroup 6 0x2d1c16080d50572179c0b2883c815f002c0018011109e254c49d84c9084a220c3c387890e4200fc25a84b30b56162c3a48bb7015e005205ac00b000603a4008845509d605a41f5810305320a4c5f980b51276244447f8a7b10161e2444140b58006004422a895f0fe22914441890716aa23d2058c00b000600444ad8637024e02c433d80b503f207fc0c783eb051a24f4074814d865e355205ac14d051a0fbc0a6828d016219dc33d812712aa000c09081d104860adc0a18305003202f405a800b12b60a3404481bf09d618dc0bd81fb06ba0dcc43382a50f761c840ed41fb8016244c4ad86470fe61c840ed8727043d076e001801108aa32f449841d1829a02c433b867b024e20f41f881db056e050c18281a90b9e07420edc0b10cf6049c41e83f1029a19dc5fa81d0829b000c040800b01d202c433d84eb024e256c001814d057236741e68145055224f44048b0f02320934498414d80060be40fd80b10cee19ec182814d05e60a4c05d86350a5a03fc0bd414d801602c433b8305122603a433d84eb12b60534129895d01fa046412681da84a7002c275895b043f2d3446b41db927a2c3c49840b183b602c410f8d2d011d087e00183cd00ce050c41640b18016175c4ad828d037e02c4102c9971ab1076e093800303f2063c0ed828c83f30adc19182be83b7002c0938245107a179c1ff867903b6040c14c868e83b7002c4ad80030a5e004407e88d703b60a3c480895f0fe627946b28b5d1261076e005868e825709c400a41278016000c042812702d2059417c867b0cf2023c15c80a703260c1434786030c0a1552093c28d024e19ec5ad81671595049e1468085010e076c09581910316063c2f582bf02ce049c4b6873483bb0c1434741db810e006c5ad8679051a02142f581d30c061a1c4b6829d03ce06542ad83191599075600585d712b60c4414641d180160a340e9829700ca07a430a868e8353002c13341958016256c46b891300060dd45a6418986c61094588418584a6247a0b6c003002105860ba84d882bf23944678475123502b64838039121a243c48184250215029e0c68188813b07440fc40418a1a144420780408017000c0054081811e0f3400fc06702862c22005c01f0016020404e89771316207c1ff8b5b05ca32d441e409d8102002c14d8205013a0a54037409d856e0ae40a283cd0649020600583db0536007c1518205052a01bc15c801d028a005a037c14d05e5002e037801f072604c4005829b052a0a841db81510a7e11a4325831f0cf219dc095828280df0f6c037828d1b1a2f6423e8143003a005a037c00b07b60a6c00f829505420edc037853f020501be1ac81690cf501260c781a917b100fe4ff8bd4803f0a7c0058049015a237c14d8905003e0f6c496401f807e02b449580110ca616745a2880d0fba33ea005c00b0cfa02e200ac3a9074a10ea008c15f11ee00444a181db128e19fc05f82ac8023005449f815f11ee0b243fc87dd0fe61f1c5108a1f0022251400f8909014e189441f81a5128229942cd853b033a1ed4037809d02c205e421685d9010105861648011128a29943fd87a70841027616487fb0f4e007c646890881031c5c3b481f91a3a05b2037c01f121200444a2815f11ee0b243fc87dd002a24fc4a0859b0f6a029c31287f3143e14ec0ce8a65144206943e38081075e01bc2eb87170ed207e41de816c8103005449f8011128a007c484815f11ee0b243fc87dd1282166c1f184eb0f6a029c31287f3143e14ec0ce8a65144206943e3846f0e321d2c0fc83bd16de05b2037c015127e007c484815f11ee0b243f98a1f144206943fe86ad0ff21f7441f8161075e113c2eb8c2902f1017e12c86371a520c040a981750936017a00ac1db128e057c47b82c90ffa1ab43f88a450ff2265c3f98a2113ca007c4848011128a029c31486270c6e20fc4a0818503aa01bc4718d3516ee00544a18a770cfe2d3c49380bf05823514499827d18b6020404e81990949005600889450c6e057c47b82c90ff2265c5bb87f31442007c48480a70c5234d43fe86ad0fba20fc2ec898504b2338c0df8015080e01dc1468153079a0772037c941030a076c4a3815f11ee0b243f98a21014e18a40ca806f128506565a782b50ade0b045e7855a80df25040af88f705921fe44cb87dd0fe627940088945003e242405386270c6e20fc59385d9130a04740ca892700de087c2cf840d0ec5087e6a28c4102f211dc186844680df057c47b82c90fe62884053862903020a0414e806e832b06140ed8947002225140af88f7014e18a40ca821f0ce20b041848aa8843f17640ed894705921fe44cb8011128a18dc59387fb0f4e1f7400f8909107e11e448c840f06c20866084851683ab076c4a382e7158e19c20c2c1db128e0b243fc89970fba1fcc3e38011128a007c4848637107e166441c85bf0266250c59385d903aa1d8c4c2811d081a05e438b876919ca2f840b6415f8522238c00f8909030a250c12c8011128a191c3fc8a070432076c4a382ed127e0b8c5678293057229540cb815f03bd06160c281db128e19fc10f886a85db0a4c4668533003e242400889450522238c32387fd0d5a08640ed894718220b042f88ace843303040088945030a249c053862714f906160ed894705c608640c242d788d211141a88551191d0ac60f08b4083b7)) (q (ReplayFast.packedGroup 6 0x14bc041414589ba135a0a1c7f1148a05064f5816c825b196400140d78a5a14bc07f400b8016035a095c00b099101fe005807e824b002c27440938016024a073c00b01cd046600588aa822f002c4d140df8016037a081c00b16c904060058bf281e3002c15940e3801623aa06ac00b109d034e0058910817b002c25440bb8016254a05ac00b12ad02c6005895a815f002c49040a9801624ea043c00b125d020600588fe80e7002c46a406f8016161a024c00b129900fe00585808077220c21280ab015218c437d84b4806f0cec5af401f80161ef4509895f01cd000e0038003003e021401b828d1b1a090c15b82bf01a6050c00c4037803e00c4003800308aa0be4122867b09d600dc07e8baf007600fc024805d80ba31b2024c00711ae2d344898687052e305c5d4403f88aa0a3c4af87f313fe134410f89128077002c003801f00060be401b8baf048a19ec07e84eb03e6004422a895b12a622ac46a8bd5007e20343d087cb0b1e17644ab871b161a244201bc01f00060be412282ca8063021404480030cee21ec12282f8803f007c01886770cf205a421e4031801601cc15c82c1003e000c04080af032618d401881f30092001c22a803b12b6253445588eb016219742eb880b0cf61ec41f580371afe170201dc003003e020403982b9058202bc0c9863503e603a400380110c6e00ec14980bb0cf601bc41e810108820534006406f8bae179c043403b801618dc001801f0102012403982b9060a02bc0c986350062106c0f9818d03fa03a40cd806f056603e407e811918561104096895f00761fc433d8a4509d611ca039c00b0006007c0408049015e064c31a803103e606340748007002205941e68145185601a40a08cef007619ec27583eb017611045f98299023211ac196807312be00343f88a45110501ce005895b12a625341a988548077002c00384550bae179c60b87eb00762ebc4af87f30f8e163c4738949196223ea018c03100e60ae2018c29d017619e433d85d70006012414b80af032607cc0c6800708aa0b040188101016202d40ca4087982e021a05ac05d100d02c6005895b12a629844a6408788aa257c40387f312aa0fdc0be4031801600c2039c00b053a02ec33c867b0006012414b80af032606340b280319856179c347401f800e000c1468031039a023c039801d01a6007c00c4073800e0a4414b828d039a021c0f4806500e62d6c1f58125016a045a043ccf317ea2a22039c00b052e0a7414880070006004433d85d70bce20f40a7808700ba2f544058a1312be0d4c039408783aa253a039c00b0006004422a895b12a62534455891111aa19745308177101a08243e58235025201da018c28d000e000c01885cd1a9a063c0fc82bf02ce19ec301867880630a3401886350322074a01dc00b08aa256c4a9894d11d623fc5a28963178500c6005828d037e001c00181d3175e006c0c78bd903f20afc1608087003a059c1dc867b0cf2175c304803112b6254c4a688eb099e202c42a87b10f7a0cb42b18bc317e623fc21788a5063a0f72003c007051a01cc5ec82b70486074c0058007051a01cc5ec82b704862fd4100806b00ce085c05e81f3016211541488297007609b205ec28d03a6019407886330a5a133441e85e70cf602d61f8861480e7001c1468073031e090c10d4073801602d415f8143017a166416080b108aa038c31e865d0522203406a87dd12a6255c47580731221038e05a8007052e040a05ec00b000e02d405e8065057e0a34001801d03f2074c04480e2817b02d415f81430582001c14681bf0162000c22a812b16620a4414b81cd03ce007417981a90ab6006441e85d707fe0ff419680bd091e054406d800b03a2254c49d895712422cbc5f441d192be1fe44cb800b17e6141a0a8c1bd154a002c5d3412b816a001c081c2bf051a000c00e81f9020602240e941038016038e0ee887a816b0afc0a18007051a02c400185cf016a040c07181d307d6006c0c581f912da156c0438451091e12241c4837281c7002c0f680b1000e02d40a185cf02420b04146800308aa02240428d8d048e08fc00c82eb0cf613ac0a8812b0ada0dcc0718293073e2a9421b88d481c7002c001801108aa0acc393865f154a2014071892e825718542ad83d1025610541c3848a82a30a14287412b87a20e4420a4103851a040c093c1d3048e0b2a081c2bf051a000c297818b03f2059c4b68554816b002c0a185cf02420b04146800308aa2cc41488065053a0a5c0e681e70ab60bcc19680b5020604c406d84ab02a1040e0018011037a197c40588050efa1bf4223888b096902d61f582eb091219ec24783890bce2932003c00305f2001c00180b5048a19ec0bd80ff09062dfa06ac455154902d6047820100ce0f32003c003015e07fc00340af971607e2003c1f3000d016e15c8c7314a900ee4af87f3007624345aa88fa807727fc6b0865f168e0b1c48740078016000c297817f0162115405a867b0cf2175c057810101fa20f42f3868f051e0c1415c8121079a04cc01d8b5d000600444af87f30ff627944ff8a1b0002016c6b0895f0fe627fc32f82cd0cb61c84003842b079e04ac25b403b8016254c4ab8b470b3a00ea057c00b016202d433d8bf302fe03a422a80af12be1fcc3f889ff148a040c06a8936820703a40018d550021035607480030cbe) (ReplayFast.packedGroup 6 0x2c409580a9013a034c05d80d5149e02fc06280c78b42167c0bc40bf8256027406980a9149e09c413780b10176035423b80bf0b42031605a867f044902fe138826f025602a406a816d0c4618bc314801509661e543be87891366111a04ec0030b322aaa04cc2e30dd228346398289052206ea04bc41f02962c3204ac17502de0c3a014c533012a046433f802914d6021a014c53302320254014809700d202a204bc16d0a6602ec32a80950b4e169428e846d025603542eb85e90bce18ec41e814f01321e1c3dd809717da00ec27b80e306ca02cc2b1409982da109405d865513ca1c843a48af3088e32f4052812f024205fc57640978a66025408c816d08da04ac212809701020a5c14e80d3094201ca04bc67f0b320b8c3364037975e00dc0808599000e05b460b80951386026c04b86c3084a13b414980990ff21fc43fd8997148a286c3d382911ace00b400080bf0b3616c42d7809d014223440ae8bad06ca03aa05fc095005a359c2768baf080a2524467819f0b42167c1b385008133191c04a4097800e166460b89c3013600dc14988d3068a2d3404a4037812e001c01b8c17013209143744099982e19ec33b868109d60a4c04a809b0c8e1fec3d384db0142144201bc097000e305c1f5846d0b3205b45a58baf0136025431b80bf0bae17ac1ef83fd07e60fe41498037085e2dcc4f4848f01d2031440f8c8f0ce20f74160832d0522191c3fc87fd132e1ab41c680990b362e8405088e90ac6075c18040c5830a025431b809b175e166403582ef191e0a4422d864705121fcc3fc87fb032e287c4cb8a1b0f4e15840af80a10a7a0de428b40378106025404d8baf12be1fcc3fd87fd143e27943d386ad146e03141bb80c70142349c01b895111a6169428b8035019a0ac201bc41f006e01d2063c09512be1fcc50f8a370ff61e9c3fc899713ca020c20f8637175e252c4a488cf0b42167c593822d08620d345af80cd014a0c3419e40c58106061457c81c105bd02fe1f5867a814307bc2cd817711a502762cd88d10e26239a04dc90f0a06243204bc0690005025605d80b50b360122041c24b125901f605d859d01690176207831b09c2176c551405381da1d3c08a8b250d2100de4af87fb0f4e1fe44cb8637006a2d7c19a843106d200c43ae8757018e0d5c0b88cec80630da43ac875d091a31dc1ab40078102001c0b688fb0caa00c402e8900806305b401888ef000e014c01b841f14ee23ca01bc007006223bc029867f152a020400388f912be1fcc31b88fb02da08b403e87fb0f4e1fe44cb87c7143e00c447780530cfe17b401b858510562a7451880830b4a169c05f88f5064232343d983670561020e0c386550a7604a42c78233040e027203ec08112be1fec3d3816d006210c44774053810223e42c2863711fa190c3ba895f153a28a43f987f90302287c3ee8ced00a62bfc0d383e90dfd00de0408205006e1fe43238080806f264401b40698cfe06c45c04037800e23e40348003010219fc53b80bf11e606f401b406991f6020447c863711fa190c3ba89d1164e0de455a40578a4608dc57440438a46178c4e940078086001c2f68533010219fc53b80bf11e623d4190895f06aa0d9c1b18b3d0ff60d943d3817d0a19013621283e68087020401888ef11fa20ac0b6804311e2191c3fc87fb0fba1d943d38643008f103c67185fd04a2015c1b0804d09e2118c35a851702c205dc648804680af103c1068ce307060dfc6488096809b103c28a840902c1010e018808111de23f431b882b02da015c021807d009a236412c806911ea0c8421286470ff21fc43fd87dd140e29143d381e303ca00b40e2855f15fe08440e5406980ae020401888ef11fa01f4026804f11b2010c04a81bf13a90136021816d00d200c404088ef009a15d446181770c8e1fc43fd8a4514361e9c08880e901362d3427580830911026e04088f5064200b4651851480fb015c021816d010200c44778069071e01f4323804d0ff6230c50d87a702ee0444074809b14ba23d204dc03111de02045a684eb091e020e04182ea80af05b4040803111de23f4034863700ae191c3fc87fb132e1e9c03e85750142126446181770a2e100c04d839a81431fec3d387f1148a020447a8321005a03141ae88f30736127c2018a93118501f6040803111de191c3f88a4506ee14cc0b6807d11ea0c8401683650142127c5a688c2814323d421283210102191c3fd87a70fe2291431b88f3017a00d43d98b5f191a0df408280a10dad01f6018849901e1015e0b6808100d2015c4af808111fa18dc3fc87dd132e01f4201839901370d743b5407d91b200c447788fd0c86338a02bc031010223bc0b6857518fa0e8420183d3087e23cc4af80c50ff623d43d3851700ae314a034c081065a0d3c479841f16bd015e2ba8081198e31f403e83a106da01a41ea83d30ab610fc0d588f305d603dc01a80c102c5004e32a8b27172a1eec3de8a1f0f8e1f6c29d858d136217e404d8183002500c600186810cee19e41ff8a110062059c41e40558caa015a029c05500a5028e0658194806712bc2734017895e005a00cc4af0031004626a80108047008c01940578046028a029c05300ad065607082d682fb0f041d941698046144a0b2c131084d009601284c4804f009c2614151804e12fa0a6c46d036504a632a81288107))) (q (q (ReplayFast.packedGroup 6 0x6743e387dd0475007e00f82bb0c69007e00184790516055429680d910720092002c59900520124034807d0162001400f80af004b0d3c00d8575036a036c145847909a602ac2ad81af18ea362459880a7057d006e0e1802501ee00cc00d852d072500ce0e18033019602fa019c1c31342002c05180f0804b0d3c0b6842f0066268407884910e4e0db40b2401f80d201f40588029009200140e180d3016a05b400f859906ee00943ed87e10f121e9c4f580a900a2031414e806f01550146207825500e500960b680bb0caa148c012805106ee03e2028c1c301a602ec05a85d91a72038c1bb842f16ba268429680d716f201441b8806080a303fc59883eb091d00960e180d3017602d42ec8d3901c6040401280610201009621783eb0c6a035c5984005817601a405a85d90b3e1684014807d0162148c0b68655003e012406a8087083e014400280af004a015406980fd00b22794223832d00d61e943ee8d3900ff0a74071406b8bb2103c2cf85a10a4616642198b030a2e13ac08480950fb62e0c3de806b070615940e2809080d70d741ca855300ca01ba02cc40f0f421f642198218804b02d4012805585ba01fa012c073081e05b404380d304aa083c3d180e30efa359403540058052007c0b680bb0caa148c03480b50b42167c0288087083e01f405880d506ee01540128073013e2d2c069805902ee13c427780b9019a11243bc877f0f0627944e08a070dd61cc435687a1000a145a066c16d09e201cc043841f0caa0354066817904521bb43a881b906820ea425b40b982da021c20f87950f321df435681050891027e0b680bb09d6016404bc6810171016604380d501a603cc04b87a10e420162012c16d083e02ec05a85d90a46195424c80fd017a13ac1f5829d05263634071808105d6122c1ae836d051a027c0df82990aca034c3dd87c304b228843908715186212cc0ef83a900490156014801f02da02ec32a852300d202d42d0859f00a2021c03e80b101d6041c05e80fd093205b420f85d90a460fac14e82931b1a038c04082eb09160d7414681bf0532159406987bb0f8609644f28a210e421c542268c3100aa077a083c16d010e107c32a8073088e1de44f286fd0f4232f40908a1101e72c3406940eb86ee00a400f816d017619542918069016a16842cf8051010e107c03e80b101aa13ac27884ef1696034c05e807302ee111c3bc877f0f06279450386eb0e621ab43d08517020a2704002c5f5000a031c07582c514f103ae03981770092020403580e3182221cc08682c100ee03a4146822b00b6074a002c07301a611b405880bb0bb2148c36c8381000a041c040806b01c607140ef819705f900163ab86d9020a01cc0bb846d02da021c20f80eb1aa62c6c07981a1000a00840ec83690ac903ae03980d501d50416039808701aa033c06680eb80d6038c16a8c10817b126407e80eb06de36341674059883e19542598cbd07520162028c087083e0354054812b022e040405e80510f2a1b4407c8cbd0ef20ddc2248059868204d402c40f9825602bc0c480a880d300a407c8068820712cc3cf851081f3012427f8002818b1c9c6d18c1a80d317b405d852302da195400f8029025a02c40348087083e02a40958117020202f402887a316221ecc1b1836702f902f60808b1c816714bc5cf40ab8a5a0d242a940a581ae0a3204ec42f1829023e0578011054627ac09880a90097125431a80fd16f101161dd80c51859007e025809d00520124052801f025a02c403180f0803f02940b6804509de13c4047804b00e602740698087016604b4071846d02ee18bc05d80d5016201a405a85a10b3e007c0e28381062e031c36f80cd08921e0c375810d015603ca00fc0e3016a188c31780d501ce007c3dd874113ca3044224813d05a902ce13980f0814b0114275808f02da0274069804b00e6188c316802900920184043806b1aca1de43c1867b13821bac2eb8d5301d2022a035c2910101018621780030c6a19ec22e839507fa07c2022c08f0096027401480490b3202942178045000618d406b828d01e2079c0f5845d0ab62de41a884591559011604780a5009602740698029009202ec148816d0b32038c0228033885e12441a78c8b00c2204c070841900d600ca022c16d00e6188c317862901aa02bc02281770a221e8c3d087ab0dca1ef439086ad022611d45bb84b50966349c09a8156814b05b404e80d3009601cc3148087012e2c3406787a101021c8465e8121141a000a047c16d009601cc04e80d30c4618bc014804901aa1664054812b011e021c05e8097161a033c05287a301021df43c487bd052229fc038847101c6013c19689b306ba0d9c1b180b3015e039c2b6839c811f02a409580030c5e02ec0318a77016a02fc31a89a10a5a042c05780f9024e134c0e78c75011d03e61698079051a040c17386691976055205fc13108a606ac078404b805201242cc80bf010e012c00180f782da03dc31a813108a60a8c0c5818d0ce20a3415f82e701f2005a07bc52d0a5e2574146829d024d012e2178495183603f41f5828d0486000c15b863515520d4402540eb85d63062062c1f315520ada05fc12d02da02fc311862f0c5202ec0588293010209bc13880fd00d20a3405a81bf0b42167c073801f0f761e544f28d450892008c22340bf825a02fc1498080817f) (ReplayFast.packedGroup 6 0x19201bca7702da00e401b895f0286003201cc5990c6e20cc48f891d12be0fd432a85230ec61fcc3fc840d0f8e1f744cb811d005a261201bc2d30cce19942cc8a7712be1fc45228141006600dc234809d04bd00de2a48b5c806724e444c8936805b166441c858f0266339438b8178805309bc153401d891a11dc02f89c68027146c31b80470bc2103c01f8069006d00060148377000210bc53b8011000e110c00e80d3002602a200ec0010c6e257c3f88a45001a05b453b8131002f3554074816d051a063c5ec82bf05ce007400b4029800210bc53b816d009a2ebc000842f14ee0044003816d001a257c3f987f90fe2287c4cb8a45146e100403584ed0052014432a891c800300b40198000806f025428b4001800202bc53b80b50092034c0088007017601ec071829d00b10006016800100670514554849114ee01b40194001800229dc4af87f3143e28dc3fd87a70ff21d943ee816d1216246c4a58405008d000653b8089005a012c53b8011000e05b4221805314ee000401e833912be1fcc50f8a370ff61e9c3fc87dd1426103c01c84eb006e19ea01eca7711a6257c3fd87a714361fe44cb802d007a13ac5a6403d8c6e19ec2eb803d1461014e48f891d030a009201cc84d0b36017201bc5d70186028428b402d806e29dc05480d3005a0ddc00880070886004e08080490a3605b421280b5000a02ec009865506ca00e411686cd195e1eec3ec89910f96039c290823a807302ec05a85d916c605b432a80050a360354137827108ee12343a6870b00721eec3ec80e70f6a072201cca1f0f8e20a4022833e806f29dc008800712be1fcc3fc87fb0fba1e9c01b803900a6241a02ac5110a1a10cc206809480a724e449a8a21143e069441d893717361b0c21684210f6a0254288403982da015432a894912be1fcc02a816d0caa00e401680370fe229146b380e90c6e109423887fb0f4e287c1bb844306ca18d414681bf03222a742eb80530cf601c40bd88d1053a074a02ac16d12be1fc45228d6701d218dc3fc899714ee01545d784050115015601c802d006e0ddc0b684250c6e0044003895f0fe6334453b8a1f146e1fc45228d6701d21fec3d38443175e1d241388635051a0644298830b08ee1d3408a853900aa013c0b840398022257c3f88a4502da00dc00387fb0f4e1fcc53b890f009e09a453b894b109605b431b842508e2146c1b282bd04e2043a01bc01114ee001c0b684eb00720d1427684f109de24d44af87f31442287c0d2883b0ffa1ab43fc87dd126e1b0c3da8077079200da016ca7702da00b4026c0af01520efc05a402d809a00b40b68655126e014448e404d805a05b432a84ed126d00fe2d7869e805b05b40168907120600e4026402d807e00b448d8051126900b60088a7712be1fcc01f87fb0f4e1fe44cb87650fba288450f8637000e05b451b86350a3200a448b8939081227e40d28069008e178404a402992be1fec3d387f1148a1fcc31b816d088610940168d67009e33443a48bb104e2014427b8365005203ba028c04d02d9013e0ba8a5c807f29dc1a2816d09da245c207893509d600de33d89370bae2cfa00cc46101ba0d442a68aac80230b8c14980630b8a05b400c801104e600fc01b8289032e014440f84dd04ba18d4195807d1452233c418890a807f018c00c805109ba117c22d85c50522013c01f405180c617140288018807f00fc63e40858c5218bc25b40198526006407085c504ba004413986470ff61e9c042803706560a240cb8a29119e242c48d82d912950226481890d121e026c44c40858022006407085c504ba09cc060845b011200dc1488085011a240c44c890e811b191c3fd8a1b0ff21f740468863118e103c469408d969a2b4c27580e90911022600c829100f3207c1518079196a074a035c91b13d624d200cc5c500c619c4181829300d600645ae4085923a24343fa8950803305b415c82b70032007400b8bf480d700442e286470ff61e9c3f88a450ff21f742cc816d00d6106c00680ad052213b4016884d066e33ec5d8406b8c6a023406f401982da022404282b907da0064298401181a6035405d800500d6004440f84dd04ba038432a820305de0a4414980e300e605dc2e280b504b20ca4057863500fa02a409584250a22040c3d087a50f561c843ee86ad096a1ed44398159026e00ba03ec2930522013c24884f5082e00fc63e86b908be06b4298406b85260b8c03585c500c601463378671001e05145ae84910ba209ac131821d044201440c8867304920faa036c4f5196a0fac167406b8b8a0162034c51b0bbe274a033c559032e1ca2000cbaf02da191c3f987f1143e2794522806700020b7c4a8894b11a624b41d88ba113d600340b686470fe229144f5893912a2252c2d381770ff2265c31b80430b4a19543fe86ad0ff61e9c50d884b006e068c0ce80690f1e00f4278823880d308a413f842b0e4a1b4413a823080cf246c0c286908003191c3fc87650ff6286c00087a70fba011c2ec833080b3034c05a80bb000a01cc05785d908222a8a02ac90b013614e2019c5d10065004e5d78049017600142ec801280a312442178489090e0db46c4814500a22d744228193056d0146248842f0912121c1b68d8900ce05b465d80fb002e1be2019c06d103e11940a48670805311dc0b8402592be342c1a387f30ff2)) (q (ReplayFast.packedGroup 6 0x316c3908655001630fc011400b8caa107c4f2872118b6112424080150de2056a004c2af0042001c005853302da00044af87f30ff227943ee8997001220bc482890f083e35146208447121a18dc11685d9164e09bc648830d08ee054406380c280130084003895f0fe627940b68011083e111c01a80c90ff61e9c2188d65144200640078c0d0fe229143fc8997140e1f7431b800b0a660e14219822d0012005c09d893701fa0a3414e81bf11ce159c58a830d06f600c2008c95f0fe6003c3fc8997000218dc0b6826112562f2c2b1822d037e106c0de800b014a18d2007c021000e257c3fe86ad0ff61e9c3f88a450ff2265c3b287dd0fe61f1c51089e50c6e05b4316826f0022006401a89c5086209dc0098951086634a400740138042001c0b6895f0fe61f1c3fc87dd0eca265c3f88a450ff61e9c008803504ee10c44f289c51aca288400c826f04e218b43fe86ad003e13bc009800f04a21774180850b0bf9004e275863711a60d1433d80bd0bae247c03a805702710046000892d1256008400088370c5a18a431b800b02da176408e8985008a011c0df802d122a0a340748d67124a035c07e863501e20bac2ba80b2801f129c03b87d680170abc000816d0042001c00580d3009202d4043800f0e1e1cfc3c387a10fb210c42198011002605d422782c505560c02009c0b502da034c218816d08660354009867b09d60fac286822b081a01dc08f8054802703542eb8c29097200142fc401182da10cc21880d5015204040958d01149e35543d9807301d2103414684b9053a06fc07181a303bd003e000816d0042001c0058049010e2794006800505b5002e010800702da19644af87f3143e27945108013083e2714006800b12162b0c62d8447055e146c16d824f066a243c10980110481002e0b6802112be1fcc4f28013138a107c3fd87a70c6e001c0058431001e2e044a484eb003e08b2007c16d12be1fcc4f28d65119e107c2238c410ff61e9c2188035001a27143fe86ad0fe229143fc8997140e1f745108637129610cc004800f0c52005c49a80fd053a0a344728c2f037e34d42b381df061a066413d801c802f10cc20f84470c6e13b46b38a81136608f405b8c7702a1003e3fc87dd02da1fcc3fd87a70862252c21987fd0d5a265c00740098a4a149c246800901da1d5464884c10681003e4a589e5083e111c00689c50c6e252420282f1130a007c6488435046e005a005c0130042001c0b6865912be1fcc4f2800b001a271420f87fb0f4e1fe44cb8a210c6e00d42188c41088e093c19a800f0036343c0138625145212ec219833c8037279420f8447066a002c00689c50e4218a4014801b0de21db427780e4801f279400689c50caa003a009c2af00020084003895f0fe61fe43ee89970ff61e9c482892d125205b450f8765106e28840d28013125a24a449580830049009e4af87f313ca003450f86370056334415e8271004e0992015c62d12be1fcc51089e50c6e002c6878cd10a3e05a401582808043008400082e305260adc15c805b05fa029c42b824302f6046c146402180020a4c04c401b93ca316c4f2841f088e0cd466884930035007e3908655083e12cc00d83a900521bc200dc41f13ca006a007ca1f001e0f644f2851d0c6e0e9c256874904e2009c22582791741006e3908449037232f2007cac9001d00666698d44802f186c25c820d05860a1a008c0290451003e1ec8178801b107c6a2400b883e2b0a000c0110002002c069808109fe003405a816d01aa001405d801f0caa148c2ec80e319f61f6c3ec87e30f121ef43e386ad0b1e006c2e58033103e01cc27288730152040411a80711a06326c0db400d801602ec00280af000213fc05a875f0bb2016455180a90fb610bc24a8789011e0062005c01100160004006800f121e257c3fc87dd121a176400f88db01ea265c31b8b2706ba2614291816d0caa1fcc3e3882f008a03c4016872701ed0036005890d0016240c4af87f9132e18dc021816d0fe229144f58907001a1fec3d387dd105e29dc487840f0bb226145938d37081608341ae822f0f5e145c27584f1090e11bc24a81e102e62312007c227169e16fc40f822309c5002e0008021069e0044003800f00160b8424f80be8017003c0008021003e0b4c005881f0cd2005c07b8078802f29dc036400b80020d3c008867118c611a4173849f135234ac005400f800229dc01082d302da18dc3328667029a257c3f88a45001e04c400b800c80670d3c24f820a801f318c24f800e804329dc0088001006e0084319813108a60a8c0d5867100de2aa41a8855280430044000803714ee001c0b68637006620cc48f891d12be0fd432a85230fe61fe43f887fb14421f744cb8a4514361e9c01c811d054600ec48b8b2706ba20cc0b6802100aa0104115849506d6096a010cb2706ba20cc27584f1090e123c24a80e9118e05dc55881110a2e103424d8b77004100ee31b84ed009e13dc0cf8d5f0a1a00ec206833c806700040088007006e257c3f98a210072207c1018a770ff21f743f88a450ff61e9c0a0876502da00cc01e89fb008e2b9c3d7403d854600f422c8b5d01ae2de201eca77007a2d3446984950f7100f653b84eb00c2143c0924033806620ec49c89370b3e0f2c023403994ee19c41608aa906a211a40b580c100de019c296852f1b12) (q (ReplayFast.packedGroup 4 0x84003801100161cfc3ec800d04ae0c040bb8004801b00040b68021000e00240698087016a002c3ec87a1086210cc008800d001e107c66780cf000b01cc05d800519f601fa007c62d04e209bc007400d82da02ec32a800502ea00340688c8d0ef21e0c3e2813f09620b42007c0bb000a107c06a800e8017021c008816d13ca3594039800b04ae00540098153192a10c2009c26f017605b406a801f09de004a00aca211a6a01fa009c16d083e27942248c5b0f8e02ec32a800501aa18b413c801f042a13ac0fa867b0126175c1d4858c801705b420f89e5001a1f1c39080110176195400280d50016004c278816f086212d43d581590d5a0bea009c52b02da195400b81f303ee0afc01783c4802305b405d8655000a107c06a82c1058a0b0c15c82b7024207cc00887a10862004c00c861f002e1f243e687cf0efa1bec62d8449096e005413d802f038e1b2a00bc655002d005632a8015096e0c9c1d1401982da02ec002841f01aa148c32a86cd0f96005e2c781470b29004e20f827104de09dc00a8449110e0212008c16d0caa1c843e3800b197a14ac2758b6f0b1d003e00a800f002210341998c3f0efa0f1a008c65503c20ba423786f30bba048c2c68327096d003e05d800501aa1204049822904a2177420685fa8017107c4f28449088e) (ReplayFast.packedGroup 0 0x60abc04b82af0012000404380b501a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h46 h48 h51 h52 h58 h64 h91 h92 h93 h115 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u28 := (R u92 Z1375 92)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1053 u69 69) u117 117),Z2005,Z2886⟩,⟨⟨(R u71 Z309 71),(R Z3969 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1293 u28 28) u58 58),Z2203,(R u127 Z3294 127)⟩,⟨⟨(R u91 Z519 91),Z4061,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1613 u28 28) u64 64),(R u127 Z2422 127),Z3489⟩,⟨(R u1 Z795 1),(R (R Z1823 u44 44) u52 52),(R Z2695 u115 115),Z3713⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),(R u57 Z2072 57),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z370 1),Z3992,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u92 (R u91 Z1411 91) 92),Z2265,Z3327⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3528⟩,⟨Z858,Z1851,Z2757,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),Z2112,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z421,Z4015,Z421,Z421⟩,Z1481,Z2311,Z3378⟩,⟨⟨(R u70 Z664 70),(R Z4135 u117 117),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1716,(R (R Z2567 u52 52) u58 58),Z3616⟩,⟨Z899,(R u6 Z1918 6),Z2791,Z3791⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3945,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,(R Z2164 u122 122),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,(R u93 Z1513 93),(R Z2376 u112 112),Z3432⟩,⟨(R u7 Z706 7),(R u51 Z1752 51),(R (R u51 Z2615 51) u52 52),Z3653⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1965 7),(R u51 Z2813 51),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u48 Z2022 48),Z2893⟩,⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1320 u89 89) u122 122),(R Z2219 u123 123),Z3301⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,(R Z1637 u95 95),(R Z2430 u112 112),Z3498⟩,⟨Z814,Z1827,Z2703,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z379 1),Z3996,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u92 Z1416 92),(R Z2272 u112 112),Z3335⟩,⟨⟨(R u93 Z616 93),Z4116,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u65 Z1685 65),(R u57 Z2505 57),Z3564⟩,⟨Z868,Z1869,Z2761,Z3763⟩⟩,⟨⟨⟨Z163,(R Z3930 u117 117),Z163,Z163⟩,(R Z1158 u95 95),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u92 Z3096 92)⟩,⟨⟨Z431,Z4021,Z431,Z431⟩,Z1496,(R Z2323 u125 125),Z3385⟩,⟨⟨(R u70 Z676 70),(R Z4148 u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1727,Z2573,Z3620⟩,⟨(R Z919 u27 27),(R u70 Z1935 70),Z2796,Z3805⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3953,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1210,(R Z2168 u122 122),Z3200⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,Z1520,(R Z2381 u112 112),Z3437⟩,⟨(R u71 Z730 71),Z1768,(R (R u51 Z2619 51) u52 52),Z3661⟩,⟨(R u92 Z982 92),(R u7 Z1976 7),(R u127 Z2841 127),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),Z2034,Z2906⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3979,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u92 (R u91 Z1403 91) 92),Z2251,Z3317⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4099,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u1 Z1650 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3510⟩,⟨(R u65 Z834 65),Z1836,Z2723,Z3733⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u7 Z1118 7),(R u121 Z2096 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z391,(R Z4005 u117 117),Z391,Z391⟩,(R u92 Z1421 92),Z2291,Z3351⟩,⟨⟨(R Z628 u69 69),Z4121,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1696,(R (R Z2537 u115 115) u117 117),Z3570⟩,⟨Z880,Z1880,Z2766,Z3778⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3934,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1172,Z2145,(R u57 Z3110 57)⟩,⟨⟨Z440,(R Z4027 u117 117),Z440,Z440⟩,(R Z1502 u29 29),(R Z2328 u125 125),Z3410⟩,⟨⟨(R u7 Z691 7),(R Z4158 u117 117),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1736,Z2586,Z3635⟩,⟨(R u91 Z935 91),(R u70 Z1944 70),(R Z2802 u117 117),Z3811⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3957,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),(R Z2191 u44 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z495 u27 27),Z4051,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1526,(R u48 Z2386 48),Z3445⟩,⟨Z751,Z1794,Z2687,Z3674⟩,⟨Z1000,(R u71 Z1993 71),Z2863,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R Z2062 u112 112),Z2910⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u92 (R u91 Z1407 91) 92),Z2258,Z3321⟩,⟨⟨(R u92 Z563 92),Z4104,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u65 Z1670 65),Z2488,Z3519⟩,⟨Z847,Z1847,Z2753,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),(R u121 Z2104 121),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2303,Z3372⟩,⟨⟨(R u6 Z644 6),Z4128,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1705,(R (R Z2562 u52 52) u58 58),Z3611⟩,⟨Z892,(R (R Z1904 u69 69) u117 117),Z2771,Z3784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3941,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,Z2154,Z3158⟩,⟨⟨Z454,Z4032,Z454,Z454⟩,(R u93 Z1509 93),Z2363,Z3422⟩,⟨⟨(R u7 Z700 7),Z4163,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1744,(R Z2592 u122 122),Z3644⟩,⟨Z954,(R u70 Z1950 70),(R u51 Z2807 51),Z3827⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1277,Z2196,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z506 91),Z4056,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R Z1609 u28 28) u64 64),Z2395,Z3472⟩,⟨Z760,Z1800,Z2691,Z3707⟩,⟨(R (R Z1025 u5 5) u29 29),(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z2011,Z2887⟩,⟨⟨(R u71 Z310 71),(R Z3970 u117 117),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1295 u28 28) u58 58),Z2209,(R u127 Z3295 127)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u92 Z1624 92),(R u127 Z2424 127),Z3491⟩,⟨(R u1 Z798 1),(R (R Z1824 u44 44) u52 52),(R Z2696 u115 115),Z3715⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z373 1),Z3993,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u92 Z1413 92),Z2269,Z3328⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4111,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u65 Z1681 65),(R u57 (R u51 Z2499 51) 57),Z3546⟩,⟨Z860,Z1852,Z2758,Z3760⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R u71 Z1148 71),Z2117,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z424,Z4016,Z424,Z424⟩,Z1492,Z2313,Z3380⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1721,Z2568,Z3617⟩,⟨(R u51 Z902 51),(R u6 Z1921 6),Z2792,Z3792⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3946,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1196,Z2165,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z468,Z4039,Z468,Z468⟩,(R u93 Z1514 93),(R Z2377 u112 112),Z3433⟩,⟨(R u71 Z721 71),(R u51 Z1754 51),(R (R u51 Z2616 51) u52 52),Z3654⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1967 7),(R u51 Z2818 51),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),Z2023,Z2896⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u92 (R u91 Z1356 91) 92),(R Z2220 u123 123),Z3305⟩,⟨⟨(R Z549 u44 44),Z4095,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1640,(R u48 Z2444 48),Z3500⟩,⟨(R u65 Z821 65),Z1828,Z2706,Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z382 1),Z3998,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u92 Z1417 92),(R Z2274 u112 112),Z3337⟩,⟨⟨(R u93 Z618 93),(R Z4118 u117 117),(R u93 Z618 93),(R u93 Z618 93)⟩,Z1687,(R u57 Z2506 57),Z3566⟩,⟨Z875,(R Z1874 u5 5),Z2762,Z3764⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,Z1163,(R (R Z2141 u44 44) u58 58),(R u92 Z3097 92)⟩,⟨⟨Z433,Z4022,Z433,Z433⟩,Z1497,(R Z2325 u125 125),Z3386⟩,⟨⟨(R u70 Z677 70),Z4149,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1730,Z2577,Z3629⟩,⟨Z925,(R u70 Z1938 70),Z2797,Z3806⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3954,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,(R Z2169 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1522,Z2382,Z3439⟩,⟨Z739,Z1773,Z2684,Z3663⟩,⟨(R u92 Z986 92),(R u7 Z1978 7),(R (R Z2855 u115 115) u117 117),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),Z2049,Z2907⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3980,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u92 (R u91 Z1404 91) 92),Z2252,Z3318⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4100,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u1 Z1653 1),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3512⟩,⟨(R u65 Z837 65),Z1837,Z2724,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1122 7),(R u121 Z2098 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z396 65),(R Z4006 u117 117),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u92 Z1427 92),(R Z2297 u46 46),Z3352⟩,⟨⟨Z633,Z4123,Z633,Z633⟩,Z1698,Z2541,Z3602⟩,⟨Z884,Z1883,Z2767,Z3780⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3935,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1174,Z2148,(R u57 Z3111 57)⟩,⟨⟨Z442,Z4028,Z442,Z442⟩,(R Z1505 u29 29),Z2360,Z3415⟩,⟨⟨(R u7 Z694 7),(R Z4159 u117 117),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1741,(R Z2588 u122 122),Z3639⟩,⟨(R Z947 u115 115),(R u70 Z1946 70),(R Z2803 u117 117),Z3817⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3958,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R Z2193 u44 44),(R u127 Z3245 127)⟩,⟨⟨(R Z500 u27 27),Z4052,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1533,(R u48 Z2387 48),Z3446⟩,⟨(R u48 Z752 48),(R Z1795 u115 115),Z2688,Z3689⟩,⟨Z1004,(R u71 Z1994 71),Z2869,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z2064,Z2911⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3989,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u92 (R u91 Z1408 91) 92),Z2259,Z3322⟩,⟨⟨(R u92 Z567 92),Z4106,(R u92 Z567 92),(R u92 Z567 92)⟩,(R u65 Z1673 65),(R u57 (R u51 Z2490 51) 57),Z3521⟩,⟨Z849,Z1848,Z2754,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),(R u121 Z2106 121),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨(R u65 Z409 65),Z4010,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2304,Z3373⟩,⟨⟨(R u6 Z647 6),Z4129,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1707,(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨Z894,Z1905,Z2776,Z3786⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3942,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,Z2156,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z457,Z4035,Z457,Z457⟩,(R u93 Z1510 93),Z2365,Z3424⟩,⟨⟨(R u7 Z701 7),Z4165,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1745,(R Z2593 u122 122),Z3645⟩,⟨Z957,(R u70 Z1951 70),Z2809,Z3828⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3962,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1286,Z2197,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z507,(R Z4058 u117 117),Z507,Z507⟩,(R (R Z1610 u28 28) u64 64),(R Z2408 u63 63),Z3479⟩,⟨(R Z787 u112 112),Z1803,Z2692,Z3708⟩,⟨(R u93 Z1032 93),(R u71 Z2002 71),(R Z2883 u64 64),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R u48 Z2016 48),Z2890⟩,⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u92 Z1306 92),Z2214,(R u127 Z3297 127)⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,(R u92 Z1626 92),(R u127 Z2425 127),Z3495⟩,⟨(R u1 Z804 1),(R (R Z1825 u44 44) u52 52),(R Z2697 u115 115),Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z376 1),Z3994,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u92 Z1414 92),(R Z2270 u112 112),Z3331⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z4113,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u65 Z1682 65),(R u57 (R u51 Z2502 51) 57),Z3550⟩,⟨Z863,Z1860,Z2759,Z3761⟩⟩,⟨⟨⟨Z161,Z3926,Z161,Z161⟩,(R u71 Z1152 71),Z2126,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z425,Z4019,Z425,Z425⟩,Z1493,Z2315,Z3382⟩,⟨⟨(R u70 Z668 70),Z4137,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1722,Z2570,Z3618⟩,⟨(R u51 Z905 51),(R u6 Z1924 6),Z2793,Z3801⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3947,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1198,(R Z2166 u122 122),Z3198⟩,⟨⟨Z469,Z4041,Z469,Z469⟩,(R u93 Z1516 93),(R Z2378 u112 112),Z3434⟩,⟨(R u71 Z723 71),(R u51 Z1760 51),(R (R u51 Z2617 51) u52 52),Z3656⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1971 7),(R u51 Z2819 51),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R u48 Z2025 48),Z2902⟩,⟨⟨Z315,Z3975,Z315,Z315⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R Z2221 u123 123),Z3308⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4097 u117 117),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u1 Z1644 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3501⟩,⟨(R u65 Z824 65),Z1833,Z2721,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z383 1),Z4001,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u92 Z1419 92),(R Z2275 u112 112),Z3339⟩,⟨⟨(R u93 Z622 93),Z4119,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1693,(R u121 Z2522 121),Z3568⟩,⟨Z876,(R Z1875 u5 5),Z2764,Z3775⟩⟩,⟨⟨⟨Z187,Z3932,Z187,Z187⟩,Z1168,(R (R Z2142 u46 46) u58 58),(R u92 Z3098 92)⟩,⟨⟨Z434,Z4023,Z434,Z434⟩,Z1499,(R Z2326 u125 125),Z3388⟩,⟨⟨(R u70 Z679 70),Z4150,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1731,Z2579,Z3632⟩,⟨(R u91 Z926 91),(R u70 Z1940 70),(R Z2800 u117 117),Z3808⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3955,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1215,Z2170,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,Z1523,(R u48 Z2383 48),Z3441⟩,⟨(R u48 Z746 48),Z1774,Z2685,Z3665⟩,⟨(R u92 Z988 92),(R u71 Z1988 71),Z2859,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1079,(R Z2059 u112 112),Z2908⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u92 (R u91 Z1405 91) 92),Z2253,Z3319⟩,⟨⟨(R u92 Z556 92),Z4102,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u1 Z1656 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3515⟩,⟨(R Z840 u89 89),Z1839,Z2725,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),(R u121 Z2100 121),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4007,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u93 Z1462 93),(R Z2299 u46 46),Z3353⟩,⟨⟨(R u6 Z638 6),Z4125,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1701,Z2547,Z3603⟩,⟨Z886,Z1889,Z2768,Z3782⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3936,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1176,Z2150,(R u57 Z3122 57)⟩,⟨⟨Z443,Z4029,Z443,Z443⟩,(R Z1506 u29 29),Z2361,Z3417⟩,⟨⟨(R u7 Z695 7),(R Z4160 u117 117),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1742,(R Z2589 u122 122),Z3641⟩,⟨Z951,(R u70 Z1947 70),(R Z2804 u117 117),Z3823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3959,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1274,(R Z2194 u44 44),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z503 91),Z4053,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),(R u48 Z2389 48),Z3454⟩,⟨(R u48 Z755 48),(R Z1798 u115 115),Z2689,Z3690⟩,⟨Z1008,(R u71 Z1997 71),Z2875,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u57 Z2067 57),(R u57 Z2919 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3990,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u92 (R u91 Z1409 91) 92),Z2263,Z3323⟩,⟨⟨(R u92 Z569 92),(R Z4108 u117 117),(R u92 Z569 92),(R u92 Z569 92)⟩,(R u65 Z1675 65),(R u57 Z2493 57),Z3524⟩,⟨Z854,Z1849,Z2755,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),(R u121 Z2107 121),Z3052⟩,⟨⟨(R u65 Z412 65),Z4011,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2306,Z3375⟩,⟨⟨(R u6 Z650 6),Z4130,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1710,(R (R Z2565 u52 52) u58 58),Z3614⟩,⟨Z897,(R u6 Z1912 6),Z2777,Z3787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3943,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,Z2158,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,(R u93 Z1511 93),Z2372,Z3425⟩,⟨(R u7 Z703 7),Z1746,(R u51 Z2611 51),Z3651⟩,⟨(R Z972 u28 28),Z1952,Z2810,Z3829⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3965,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1291 u28 28) u58 58),Z2200,(R u127 Z3291 127)⟩,⟨⟨(R u91 Z510 91),Z4059,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1611 u64 64),Z2419,Z3486⟩,⟨(R Z789 u112 112),Z1806,Z2693,Z3710⟩,⟨(R u93 Z1035 93),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1063 6),(R u48 Z2019 48),Z2891⟩,⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u92 Z1307 92),(R Z2217 u123 123),(R u127 Z3299 127)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R u92 Z1632 92),(R u127 Z2427 127),Z3496⟩,⟨(R u1 Z806 1),Z1826,(R Z2698 u115 115),Z3718⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u57 Z2078 57),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z377 1),Z3995,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u92 Z1415 92),(R Z2271 u112 112),Z3333⟩,⟨⟨(R u93 Z609 93),Z4114,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u65 Z1684 65),(R u57 (R u51 Z2503 51) 57),Z3563⟩,⟨Z866,Z1866,Z2760,Z3762⟩⟩,⟨⟨⟨Z162,(R Z3929 u117 117),Z162,Z162⟩,(R u71 Z1155 71),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z428,Z4020,Z428,Z428⟩,Z1494,Z2317,Z3384⟩,⟨⟨(R u70 Z674 70),Z4138,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1724,Z2571,Z3619⟩,⟨(R u51 Z911 51),(R Z1926 u46 46),Z2794,Z3803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3948,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R Z2167 u122 122),Z3199⟩,⟨⟨Z472,(R Z4043 u117 117),Z472,Z472⟩,(R u93 Z1517 93),(R Z2379 u112 112),Z3436⟩,⟨(R u71 Z727 71),(R u51 Z1763 51),(R (R u51 Z2618 51) u52 52),Z3658⟩,⟨(R u92 Z979 92),(R u7 Z1973 7),(R u127 Z2840 127),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u48 Z2028 48),Z2903⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3976,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u92 (R u91 Z1402 91) 92),(R Z2222 u123 123),(R Z3316 u112 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4098,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u1 Z1647 1),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3509⟩,⟨(R u65 Z830 65),Z1834,Z2722,Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3913,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z385 1),Z4002,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u92 Z1420 92),Z2276,Z3341⟩,⟨⟨(R u93 Z625 93),Z4120,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1695,(R u121 Z2523 121),Z3569⟩,⟨Z878,(R Z1876 u5 5),Z2765,Z3776⟩⟩,⟨⟨⟨Z188,Z3933,Z188,Z188⟩,Z1170,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z437,Z4025,Z437,Z437⟩,Z1500,(R Z2327 u125 125),Z3390⟩,⟨⟨Z686,Z4151,Z686,Z686⟩,Z1733,Z2583,Z3633⟩,⟨(R u91 Z929 91),(R u70 Z1941 70),(R Z2801 u117 117),Z3809⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3956,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),Z2188,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z487,Z4050,Z487,Z487⟩,Z1525,(R u48 Z2384 48),Z3443⟩,⟨(R u48 Z749 48),Z1777,Z2686,Z3670⟩,⟨(R u92 Z992 92),(R u71 Z1991 71),Z2862,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R Z2061 u112 112),Z2909⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u92 (R u91 Z1406 91) 92),Z2257,Z3320⟩,⟨⟨(R u92 Z561 92),Z4103,(R u92 Z561 92),(R u92 Z561 92)⟩,Z1661,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3517⟩,⟨Z845,Z1846,Z2726,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3917,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u121 Z2102 121),(R u57 (R u51 Z3001 51) 57)⟩,⟨⟨(R u65 Z403 65),Z4008,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z2301 u46 46),Z3359⟩,⟨⟨(R u6 Z641 6),(R Z4127 u117 117),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1704,Z2551,Z3610⟩,⟨Z889,(R (R Z1901 u69 69) u117 117),Z2770,Z3783⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3940,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1178,Z2152,(R (R Z3129 u29 29) u63 63)⟩,⟨⟨Z451,Z4030,Z451,Z451⟩,(R u93 Z1508 93),Z2362,Z3420⟩,⟨⟨(R u7 Z697 7),Z4162,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1743,(R Z2591 u122 122),Z3642⟩,⟨Z952,(R u70 Z1949 70),Z2806,Z3826⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3960,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1275,(R Z2195 u44 44),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z504,Z4054,Z504,Z504⟩,Z1587,Z2393,Z3458⟩,⟨(R u48 Z758 48),Z1799,Z2690,Z3696⟩,⟨Z1017,(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u70 Z1097 70),(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨Z368,Z3991,Z368,Z368⟩,(R u92 (R u91 Z1410 91) 92),Z2264,Z3324⟩,⟨⟨Z575,Z4109,Z575,Z575⟩,(R u65 Z1676 65),(R u57 Z2496 57),Z3525⟩,⟨Z856,Z1850,Z2756,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),(R u121 Z2109 121),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z417 u89 89),Z4012,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2309,Z3376⟩,⟨⟨(R Z656 u46 46),Z4133,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1715,(R Z2566 u58 58),Z3615⟩,⟨Z898,(R u6 Z1915 6),Z2790,Z3789⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3944,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,Z2161,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z463,Z4037,Z463,Z463⟩,(R u93 Z1512 93),Z2374,Z3427⟩,⟨(R u7 Z704 7),(R u51 Z1749 51),(R u51 Z2613 51),Z3652⟩,⟨(R (R Z973 u28 28) u52 52),Z1958,(R u51 Z2812 51),Z3830⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3966,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1292 u28 28) u58 58),Z2201,(R u127 Z3292 127)⟩,⟨⟨(R u91 Z516 91),Z4060,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1612 u28 28) u64 64),(R u127 Z2420 127),Z3488⟩,⟨Z792,(R (R Z1820 u44 44) u52 52),(R Z2694 u115 115),Z3712⟩,⟨(R u93 Z1041 93),(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64),Z3865⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
