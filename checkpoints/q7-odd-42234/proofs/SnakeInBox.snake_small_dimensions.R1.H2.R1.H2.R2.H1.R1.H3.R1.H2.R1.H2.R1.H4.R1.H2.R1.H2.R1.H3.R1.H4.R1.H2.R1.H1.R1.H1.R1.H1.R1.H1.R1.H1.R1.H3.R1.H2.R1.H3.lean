import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458323 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6644391979) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 3162431) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187765) (lf 136354743648356) (lf 106115557187765) (lf 106115557187765)) (lf 990909030104334484)) (node (node (lf 647215) (lf 2056419) (lf 647215) (lf 647215)) (node (lf 57727649128485) (lf 3228009) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744817) (lf 9224362949183415074970)) (node (node (lf 2080579607) (lf 140204310257855) (lf 2080579607) (lf 2080579607)) (node (lf 7449468971) (lf 16644087928) (lf 7449468971) (lf 7449468971)) (lf 14564253893) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3293461) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 119856968712216) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 125909316706469))) (node (node (node (lf 873787397950718084) (lf 15906676909) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3195211) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084401006900703232156) (lf 66526963769429)) (node (node (lf 663569) (lf 991320) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 3539315) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 17249067201) (lf 88520954929301) (lf 88520954929301)) (node (lf 26941189365801) (lf 12886007872) (lf 26941189365801) (lf 26941189365801)) (lf 1044953874766020744) (lf 123710025212065)) (node (node (lf 14832607389) (lf 3490079) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 138549740404776) (lf 106115288604825) (lf 106115288604825)) (lf 1513262256791060496) (lf 13208364209916567142438))) (node (node (node (lf 1368199) (lf 16040911023) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 3424597) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 15101272277)) (node (node (lf 12013707411) (lf 16846119099) (lf 12013707411) (lf 12013707411)) (node (lf 102266259734699) (lf 3473791) (lf 102266259734699) (lf 102266259734699)) (lf 15235375299) (lf 139103322218701)) (node (node (lf 7969714099905612644488) (lf 3219847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434227) (lf 17046757502) (lf 434227) (lf 434227)) (lf 1679437) (lf 6913040483)) (node (node (lf 12819112095) (lf 3424553) (lf 12819112095) (lf 12819112095)) (node (lf 11584825526706189451290) (lf 125356808634426) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12470404363979179180050) (lf 66527500754985))) (node (node (node (lf 1286289) (lf 17248919729) (lf 1286289) (lf 1286289)) (node (lf 6912532515) (lf 3440993) (lf 6912532515) (lf 6912532515)) (lf 1144019871287591070) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 1153060609606910140) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 12080685108) (lf 12684992683) (lf 12684992683)) (lf 15369609413) (lf 69825364451407)) (node (node (lf 102815008792731) (lf 3195149) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 15033573472) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 57731139264549)) (node (node (lf 53330676293657) (lf 3506485) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 126458065109076) (lf 35738222026781) (lf 35738222026781)) (lf 46734814781461) (lf 15638241449)))) (node (node (node (node (lf 548883) (lf 1630363544824922154) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 3440961) (lf 3422871587) (lf 3422871587)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 16577667223)) (node (node (lf 1695889) (lf 1859763) (lf 1695889) (lf 1695889)) (node (lf 10920940892388331929608) (lf 3457387) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 141300197728441) (lf 53332555817037)) (node (node (lf 10671562903) (lf 9445881521099733975230) (lf 10671562903) (lf 10671562903)) (node (lf 11879702699) (lf 17046741118) (lf 11879702699) (lf 11879702699)) (lf 14027382921) (lf 1843297)) (node (node (lf 6241361941) (lf 3408153) (lf 6241361941) (lf 6241361941)) (node (lf 1396149972701069334) (lf 136349643374616) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966989007) (lf 1062977070778040484))) (node (node (node (lf 303109) (lf 139104127590573) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 3490125) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 1549291054346960920)) (node (node (lf 1712273) (lf 141303956054201) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 101715631349911) (lf 141304224751809) (lf 101715631349911) (lf 101715631349911)) (node (lf 11215908654132681342992) (lf 14630838362) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6107537483) (lf 141302345490593)) (node (node (lf 2214846487) (lf 3277089) (lf 2214846487) (lf 2214846487)) (node (lf 864792845361676440) (lf 116560312827956) (lf 864792845361676440) (lf 864792845361676440)) (lf 1712335) (lf 135805726941351))) (node (node (node (lf 9740061023700435124228) (lf 140203773452463) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229502117) (lf 3178841) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 14564368537)) (node (node (lf 12013756563) (lf 208915598770268) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 1105925) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 9298167940976811344076)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 11275477032) (lf 483379) (lf 483379)) (lf 7315497035) (lf 6913024067)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 139650460008506) (lf 103916399583387) (lf 103916399583387)) (lf 14295916691) (lf 15638257893))) (node (node (node (lf 1417349) (lf 1071986469257216176) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 3375461) (lf 127004935774371) (lf 127004935774371)) (lf 35738221944865) (lf 12765570287955624935450)) (node (node (lf 117108525670547) (lf 2089087) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 12885991488) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387141674136125460) (lf 15436226662) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 15906480325) (lf 59930430971973)) (node (node (lf 106113677910169) (lf 3424567) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 123159932829786) (lf 68723570860085) (lf 68723570860085)) (lf 12544200349672429731908) (lf 2040041)))) (node (node (node (node (lf 1335429) (lf 7315693613) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3178821) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (lf 16577519767)) (node (node (lf 1433759) (lf 16712130791) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 3342701) (lf 92919941079177) (lf 92919941079177)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 18143619768341) (lf 141304359002361) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 10201653272) (lf 11745452199) (lf 11745452199)) (lf 14027366537) (lf 53332555800609)) (node (node (lf 10537361557) (lf 3162395) (lf 10537361557) (lf 10537361557)) (node (lf 170428463366166) (lf 102265856147496) (lf 170428463366166) (lf 170428463366166)) (lf 16040714443) (lf 1892455))) (node (node (node (lf 1351813) (lf 7449927759) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 3244369) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 16711885013)) (node (node (lf 3422724115) (lf 1121531562716496056) (lf 3422724115) (lf 3422724115)) (node (lf 3154468899) (lf 3441021) (lf 3154468899) (lf 3154468899)) (lf 97322144410151951708749891) (lf 121510733455565)) (node (node (lf 119309428007063) (lf 17249018081) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702697) (lf 15301927012) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 123709890896033)) (node (node (lf 4228112411) (lf 3178789) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120665752) (lf 126455917625396) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 15101206733) (lf 9076870068535266394278))) (node (node (node (lf 368657) (lf 16040960209) (lf 368657) (lf 368657)) (node (lf 8412526040113556504708) (lf 3440987) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 136904298930329)) (node (node (lf 46730922074131) (lf 1711436585126035516) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 1187845) (lf 4094042157) (lf 4094042157)) (lf 11953940561512599404548) (lf 9298154428528259072156)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 12483436602) (lf 3959840787) (lf 3959840787)) (lf 6241755205) (lf 15504023779)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029098) (lf 125357211287616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14698569923) (lf 16712016103))) (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (node (lf 1035920284480454790) (lf 3539301) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1441187619047604256) (lf 138003676373211)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 14630821978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777987) (lf 17114603743)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 16912621692) (lf 103916265447589) (lf 103916265447589)) (lf 5436465227) (lf 13134568226422340206660)) (node (node (lf 123705863938201) (lf 3359035) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221977629) (lf 138553095848026) (lf 35738221977629) (lf 35738221977629)) (lf 12544200349672429617172) (lf 7449976931)))) (node (node (node (node (lf 1597575) (lf 68726792429613) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3211591) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 1108004269683425430)) (node (node (lf 1187857) (lf 2023655) (lf 1187857) (lf 1187857)) (node (lf 101716168319113) (lf 3391859) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545760) (lf 53332555767885)) (node (node (lf 10330573015638421454868) (lf 17249067257) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16040452263) (lf 12080701492) (lf 16040452263) (lf 16040452263)) (lf 1044953874766020804) (lf 12986944728738332016672)) (node (node (lf 12684894365) (lf 3391773) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 123156577386536) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092566125297862) (lf 61029808365607))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 3227987) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 15101272217)) (node (node (lf 3422773267) (lf 16980599003) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 3359103) (lf 102816082665643) (lf 102816082665643)) (lf 15235326147) (lf 139103053766813)) (node (node (lf 101715094446217) (lf 9482770506747171569856) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953460909) (lf 16644104312) (lf 12953460909) (lf 12953460909)) (lf 113263389532354) (lf 9445746397716005126304)) (node (node (lf 6375858207) (lf 3162407) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115755) (lf 105565599039546) (lf 34638576115755) (lf 34638576115755)) (lf 5704933443) (lf 9076870067985174806694))) (node (node (node (lf 368669) (lf 17248936113) (lf 368669) (lf 368669)) (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 52233044189211)) (node (node (lf 46732801155093) (lf 141304224653533) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 10201636888) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 14027432139) (lf 15504007331)) (node (node (lf 53330676293663) (lf 3375413) (lf 53330676293663) (lf 53330676293663)) (node (lf 9224227823600260169882) (lf 139650862661696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 48933972369477) (lf 136904835915945))) (node (node (node (lf 647185) (lf 2056439) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 3457383) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744829) (lf 9224371956933029675210)) (node (node (lf 7822230220957683957892) (lf 141304358887647) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 15301910628) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 14967070927)) (node (node (lf 2214830107) (lf 3178773) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 98966247473176) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989323) (lf 130307766132963)) (node (node (lf 8264866511433774596240) (lf 3506491) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810925) (lf 136354475212896) (lf 68723570810925) (lf 68723570810925)) (lf 121510330671253) (lf 7315677227))))) (node (node (node (node (node (lf 286727) (lf 1630363545496207434) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187757) (lf 138553766936676) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573102740)) (node (node (lf 9961593105864873607174) (lf 2056403) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920688686960707141640) (lf 3359083) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744801) (lf 9224371956382669815962)) (node (node (lf 10256524826167014998022) (lf 140203773386943) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228243495) (lf 16912449541) (lf 4228243495) (lf 4228243495)) (lf 15637995717) (lf 17114587343)) (node (node (lf 4093911069) (lf 3211543) (lf 4093911069) (lf 4093911069)) (node (lf 4228276247) (lf 123155503644696) (lf 4228276247) (lf 4228276247)) (lf 100949364644900102929465414) (lf 128108474179749))) (node (node (node (lf 1089541) (lf 16980484301) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3244363) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 53332287332377)) (node (node (lf 1187977) (lf 8121024600) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 3252619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 84122774184073) (lf 141304358772929) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 14227767303) (lf 35737416622121) (lf 35737416622121)) (lf 1044953874766004360) (lf 141302345490649)) (node (node (lf 8117414157133615939732) (lf 3522847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184553) (lf 139649252048936) (lf 136902151184553) (lf 136902151184553)) (lf 14027448525) (lf 13208364209366475784230))) (node (node (node (lf 1630343) (lf 17114718415) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 3473749) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 136904298930389)) (node (node (lf 14161191059) (lf 1144052860663316666) (lf 14161191059) (lf 14161191059)) (node (lf 102266125508770) (lf 3506559) (lf 102266125508770) (lf 102266125508770)) (lf 8338874188302428700867) (lf 139103322218653)) (node (node (lf 7969822190145161576596) (lf 3227907) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 10200743953) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 827491)) (node (node (lf 14966595743) (lf 3522857) (lf 14966595743) (lf 14966595743)) (node (lf 11584834533905444192282) (lf 126456320278586) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1745107) (lf 66527500738601))) (node (node (node (lf 1417361) (lf 17248886961) (lf 1417361) (lf 1417361)) (node (lf 6912598055) (lf 3490145) (lf 6912598055) (lf 6912598055)) (lf 1144019321196232862) (lf 50033349713947)) (node (node (lf 99516071190675) (lf 1153060609606779068) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 15369674949) (lf 69825364451359)) (node (node (lf 120407194837147) (lf 3244301) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 15301640209) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 3522869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311931) (lf 136353669906516) (lf 68723839311931) (lf 68723839311931)) (lf 51133264076869) (lf 16712016101)))) (node (node (node (node (lf 548899) (lf 1941613) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 3522881) (lf 6644097059) (lf 6644097059)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 14161600663)) (node (node (lf 1302663) (lf 1728691) (lf 1302663) (lf 1302663)) (node (lf 10920940892388331913224) (lf 3539307) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115557105825) (lf 68725987057755)) (node (node (lf 10671546515) (lf 9445881521099197104318) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 1187847) (lf 11879702695) (lf 11879702695)) (lf 15638143175) (lf 53332690051161)) (node (node (lf 6241624093) (lf 3424537) (lf 6241624093) (lf 6241624093)) (node (lf 170428463464486) (lf 138548666662936) (lf 170428463464486) (lf 170428463464486)) (lf 16040730831) (lf 1044961022799544484))) (node (node (node (lf 565253) (lf 1135037413527748780) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 3457359) (lf 29140078370853) (lf 29140078370853)) (lf 4362592315) (lf 1549304248486494232)) (node (node (lf 1204243) (lf 1153058410315186392) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 119307817394327) (lf 17249050849) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783085) (lf 15033171975) (lf 106114751783085) (lf 106114751783085)) (lf 5302214723) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3391779) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120764072) (lf 119858847760436) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 15101206735) (lf 131407143297191))) (node (node (node (lf 11342651529) (lf 1144045712428351662) (lf 11342651529) (lf 11342651529)) (node (lf 6641602578041397330052) (lf 3227993) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96114251527134608856825886) (lf 136903762026649)) (node (node (lf 7748434236364146507923) (lf 208915598770236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009387) (lf 1089543) (lf 4094009387) (lf 4094009387)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 1269787) (lf 3326211) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 12080021521) (lf 417827) (lf 417827)) (lf 5436448837) (lf 6913024035)) (node (node (lf 12819095703) (lf 3309867) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 116561118134336) (lf 105015911276699) (lf 105015911276699)) (lf 1794259) (lf 136904835916005))) (node (node (node (lf 1679493) (lf 1153052362329948336) (lf 1679493) (lf 1679493)) (node (lf 127005338443943) (lf 3391845) (lf 127005338443943) (lf 127005338443943)) (lf 1441187619047702576) (lf 12765561280206010400794)) (node (node (lf 117110136283283) (lf 210015244632158) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 56630151012419) (lf 140202833862875)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387137825643986964) (lf 16643981329) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906611405) (lf 59930430971941)) (node (node (lf 123705863954585) (lf 3473719) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 125358956118106) (lf 68723570860077) (lf 68723570860077)) (lf 12544200349672429731860) (lf 16712016041)))) (node (node (node (node (lf 1597573) (lf 8389501005) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3227973) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 1108007568621060294)) (node (node (lf 1695903) (lf 2040055) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 3285391) (lf 101716705222823) (lf 101716705222823)) (lf 141300197630113) (lf 51133398294557)) (node (node (lf 48929945346069) (lf 17249067261) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226795) (lf 11274616839) (lf 12819226795) (lf 12819226795)) (lf 15638143173) (lf 12986944728738600517712)) (node (node (lf 12684861595) (lf 3195163) (lf 12684861595) (lf 12684861595)) (node (lf 1396149972701069334) (lf 105564391079976) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966972615) (lf 61029942616163))) (node (node (node (lf 1613957) (lf 7449927727) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3293521) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592303) (lf 14564368537)) (node (node (lf 5570207763) (lf 9445854497302006923448) (lf 5570207763) (lf 5570207763)) (node (lf 3959808043) (lf 3473789) (lf 3959808043) (lf 3959808043)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 17249018049) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460911) (lf 15435874311) (lf 12953460911) (lf 12953460911)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 3195173) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (lf 1843409) (lf 8781695141208057757862))) (node (node (node (lf 630801) (lf 16040960177) (lf 630801) (lf 630801)) (node (lf 8412526040113757855876) (lf 3490139) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 16711884953)) (node (node (lf 46732801122323) (lf 1711436585126035516) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 1089553) (lf 7315267629) (lf 7315267629)) (lf 13758931139) (lf 9298167940976408625308)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 12885426193) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 15369789635)) (node (node (lf 1318945) (lf 3244337) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 126456722931776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14698569875) (lf 1908967))) (node (node (node (lf 918828892453732484) (lf 811059) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035923583082487942) (lf 3359079) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1441187618913386528) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 15033171973) (lf 1433647) (lf 1433647)) (lf 1695943) (lf 15101321375)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 17046683665) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 13134568226422340206628)) (node (node (lf 123708011454621) (lf 3391803) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 139652607492186) (lf 68723839311925) (lf 68723839311925)) (lf 121510330785941) (lf 7449976907)))) (node (node (node (node (lf 1335443) (lf 13429788191944442740780) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3227975) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 1108007568620961942)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 68725987057749)) (node (node (lf 10330573011789929414664) (lf 141304358969569) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16040583343) (lf 12482723847) (lf 16040583343) (lf 16040583343)) (lf 972891882010476680) (lf 12986944727638820388896)) (node (node (lf 14832378013) (lf 3522845) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 125355600674856) (lf 101716973658265) (lf 101716973658265)) (lf 1712209) (lf 13208364209916567371846))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 3277139) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 2040025)) (node (node (lf 82814444134824463330082835) (lf 16980598971) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 3383707) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460905) (lf 16912449543) (lf 12953460905) (lf 12953460905)) (lf 119860593524939) (lf 9445746397715736690848)) (node (node (lf 86441664369572614550798358) (lf 3309863) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455804051498) (lf 116560715481146) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933395) (lf 1908841))) (node (node (node (lf 630813) (lf 16040730801) (lf 630813) (lf 630813)) (node (lf 3154452519) (lf 3342687) (lf 3154452519) (lf 3154452519)) (lf 864796144299262110) (lf 51133398278219)) (node (node (lf 46732801187861) (lf 141304224522429) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 11274616837) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 14630469649) (lf 12550824083) (lf 12550824083)) (lf 13758980293) (lf 1035953273856082082)) (node (node (lf 35736342732825) (lf 3391797) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (lf 48933972369429) (lf 15638257833))) (node (node (node (lf 253959) (lf 2023651) (lf 253959) (lf 253959)) (node (lf 57727112241189) (lf 3539303) (lf 57727112241189) (lf 57727112241189)) (lf 106115691389105) (lf 8191345281055680184474)) (node (node (lf 7822230220957885309060) (lf 141304358887615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 15503777987) (lf 17114587355)) (node (node (lf 1946378261) (lf 3195157) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 102264782405656) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731147) (lf 128108474425541)) (node (node (lf 8265006124671624773776) (lf 3522875) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810909) (lf 138553498501216) (lf 68723570810909) (lf 68723570810909)) (lf 990910679573217476) (lf 7315480619))))) (node (node (node (node (node (lf 548871) (lf 1630363545496207402) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 3375425) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 139653278580836) (lf 106115557187741) (lf 106115557187741)) (lf 14967054535)) (node (node (lf 1302673) (lf 2056371) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331929636) (lf 3391851) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115557171377) (lf 1810525)) (node (node (lf 87421443301523) (lf 9445881521099734106334) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 16912523388) (lf 7449468967) (lf 7449468967)) (lf 13356277897) (lf 17114587295)) (node (node (lf 6241394717) (lf 3227927) (lf 6241394717) (lf 6241394717)) (node (lf 3422871575) (lf 125354526933016) (lf 3422871575) (lf 3422871575)) (lf 14027448523) (lf 130307497435301))) (node (node (node (lf 73733) (lf 16980484269) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3293515) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 66526426865689)) (node (node (lf 1319057) (lf 8121024600) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 3449251) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 17249050873) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416605737) (lf 14228185172) (lf 35737416605737) (lf 35737416605737)) (lf 1663051) (lf 141302345490641)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 102266661453876) (lf 136902151184537) (lf 136902151184537)) (lf 14027448525) (lf 131407277777063))) (node (node (node (lf 1122313) (lf 17114718383) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 3490133) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 123709622493337)) (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 3539327) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 139103053717709)) (node (node (lf 7969822186296669536392) (lf 3260675) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 10201735192) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 6778806307)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (lf 14698586323) (lf 1621361843598311464))) (node (node (node (lf 1679505) (lf 1153052362330144976) (lf 1679505) (lf 1679505)) (node (lf 88859811084653856798556166) (lf 3514795) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 12765570287955625001034)) (node (node (lf 117108257235091) (lf 1139548160517701820) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 12483338298) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 12913153249393756454942)) (node (node (lf 102814874558611) (lf 3260685) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 15302008932) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 59930162520101)) (node (node (lf 87046200935750735069642768) (lf 3359031) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064504365) (lf 138552693194836) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076821) (lf 136904835899561)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389501029) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3547567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021045) (lf 138555109113976) (lf 139100906021045) (lf 139100906021045)) (lf 16577716423)) (node (node (lf 1433735) (lf 1126035161941164210) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 3178861) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 711652314142883974) (lf 9445881518900173848766) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819243183) (lf 1187975) (lf 12819243183) (lf 12819243183)) (lf 14564335813) (lf 53332690051105)) (node (node (lf 85837127663781805736280084) (lf 3490073) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 170428463464470) (lf 139648178307096) (lf 170428463464470) (lf 170428463464470)) (lf 13893198023) (lf 1062975421309026468))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 3178833) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 15101272277)) (node (node (lf 1543675923) (lf 1153058410315186360) (lf 1543675923) (lf 1543675923)) (node (lf 3154485291) (lf 3391869) (lf 3154485291) (lf 3154485291)) (lf 5570650179) (lf 139103322218715)) (node (node (lf 101715094462601) (lf 17249050817) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702701) (lf 15033491552) (lf 11879702701) (lf 11879702701)) (lf 6107553867) (lf 141302345474265)) (node (node (lf 6375612447) (lf 3457315) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120764056) (lf 123157382692916) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15101206733) (lf 135805189808295))) (node (node (node (lf 6198790635083801870468) (lf 16040960233) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 3359067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 16711950553)) (node (node (lf 1220629) (lf 208915598639164) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 1106053) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 12080783412) (lf 417811) (lf 417811)) (lf 6241787981) (lf 811075)) (node (node (lf 14966579351) (lf 3522861) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 119859653066816) (lf 105015911211163) (lf 105015911211163)) (lf 1728707) (lf 15638257893))) (node (node (node (lf 1417373) (lf 1153052362061512880) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 3424613) (lf 127005338427555) (lf 127005338427555)) (lf 1441187619047702560) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 210015244632126) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 1468216364241534982) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 16644186232) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 57731139018789)) (node (node (lf 123708011454623) (lf 3506487) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 126458467762266) (lf 68723570860061) (lf 68723570860061)) (lf 12544182333624451366932) (lf 1908905)))) (node (node (node (node (lf 1204359) (lf 8389500973) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3342661) (lf 15235063971) (lf 15235063971)) (lf 106115557138589) (lf 999917878626533526)) (node (node (lf 1695919) (lf 17114783975) (lf 1695919) (lf 1695919)) (node (lf 101716168335497) (lf 3482023) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 48930482233367) (lf 141304359002337) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040452267) (lf 11275395112) (lf 16040452267) (lf 16040452267)) (lf 15637979273) (lf 12986944728738600517664)) (node (node (lf 14832345243) (lf 3244315) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703145) (lf 116559507521576) (lf 106115288703145) (lf 106115288703145)) (lf 16040714439) (lf 57731273482279))) (node (node (node (lf 73735) (lf 8523735119) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 3342673) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592287) (lf 1843417)) (node (node (lf 1812127763) (lf 1153058409375531192) (lf 1812127763) (lf 1812127763)) (node (lf 3959775267) (lf 3506557) (lf 3959775267) (lf 3959775267)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 141303956119745) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 15436144742) (lf 106114751766697) (lf 106114751766697)) (lf 120410282221763) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 138550545711156) (lf 33539064487963) (lf 33539064487963)) (lf 1728595) (lf 9076843046387410583718))) (node (node (node (lf 368645) (lf 17248936169) (lf 368645) (lf 368645)) (node (lf 1368103) (lf 3277149) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 1794139)) (node (node (lf 29139004497941) (lf 141304224768221) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 1187973) (lf 4094009381) (lf 4094009381)) (lf 14295802051) (lf 1826911)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 12886089792) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 15369789603)) (node (node (lf 35736342749209) (lf 3260721) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150619963546) (lf 136352327729216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1744981) (lf 15638257833))) (node (node (node (lf 253969) (lf 679987) (lf 253969) (lf 253969)) (node (lf 1035923583015338118) (lf 3408231) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421881) (lf 121510733439131)) (node (node (lf 6641530511650192507012) (lf 141304358985967) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 15033475168) (lf 3288719403) (lf 3288719403)) (lf 15503843527) (lf 140202833862863)) (node (node (lf 981886983818403986) (lf 3326223) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 17046839422) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 13134550210374361710628)) (node (node (lf 123708011454617) (lf 3440955) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 125359358771296) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237829) (lf 7449976875)))) (node (node (node (node (lf 1597587) (lf 16980484325) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3342663) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 1108007568218308758)) (node (node (lf 270353) (lf 8121024600) (lf 270353) (lf 270353)) (node (lf 101716705222793) (lf 3473779) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933327044768) (lf 53332555767837)) (node (node (lf 10330573015638421454856) (lf 141304358969537) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8781505959783715651750) (lf 12483354682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 123710025212121)) (node (node (lf 12684861589) (lf 3359007) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 126455112319016) (lf 136901614280873) (lf 136901614280873)) (lf 53331750412365) (lf 13208364209916567371814))) (node (node (node (lf 1122439) (lf 17114718439) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 3375445) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 1777817)) (node (node (lf 10134659219) (lf 17114816731) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 3408255) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 139103322218709)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 16912539772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119860459299010) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 3375401) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051482) (lf 119859250413626) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107586627) (lf 66527500755045))) (node (node (node (lf 630829) (lf 17248919785) (lf 630829) (lf 630829)) (node (lf 56628003282983) (lf 3375457) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689390) (lf 51133398278171)) (node (node (lf 83417800140907063963435012) (lf 139104127525053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 11275378728) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 10404369013426501148690) (lf 3227913) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 837768498751226002) (lf 14630920282) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832738507) (lf 1876069)) (node (node (lf 53328528777241) (lf 3424565) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026805) (lf 123159530176596) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029) (lf 16712016101))) (node (node (node (lf 385031) (lf 2023635) (lf 385031) (lf 385031)) (node (lf 26940786663433) (lf 3178857) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389089) (lf 9224371956933029675162)) (node (node (lf 1237015) (lf 141304358756543) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 15503843527) (lf 14967070879)) (node (node (lf 4093878299) (lf 3227925) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 105563317338136) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 128108474425509)) (node (node (lf 8265006124671624741008) (lf 3178813) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95507501207548606221221916) (lf 139653010145376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 990910679573217428) (lf 7449894987))))) (node (node (node (node (node (lf 286739) (lf 1630362445313294378) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 136354877866086) (lf 139101174472891) (lf 139101174472891)) (lf 14967054487)) (node (node (lf 1433745) (lf 1859795) (lf 1433745) (lf 1433745)) (node (lf 10920940888539839889416) (lf 3441003) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115557171361) (lf 53332555817045)) (node (node (lf 10268893331) (lf 9445881521099734106302) (lf 10268893331) (lf 10268893331)) (node (lf 7449600047) (lf 17046683653) (lf 7449600047) (lf 7449600047)) (lf 14564335815) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3375385) (lf 4093878293) (lf 4093878293)) (node (lf 4228177943) (lf 126454038577176) (lf 4228177943) (lf 4228177943)) (lf 14027448519) (lf 1062977070778040516))) (node (node (node (lf 172037) (lf 139104127590605) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3342667) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 66526963769369)) (node (node (lf 1450129) (lf 141303956185273) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 105180088500219139439820828)) (node (node (lf 88520954929289) (lf 141304224751841) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215841098488869093392) (lf 14630469639) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50033081294923) (lf 123710025113761)) (node (node (lf 2214846491) (lf 3244321) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 105565196386356) (lf 136901614182553) (lf 136901614182553)) (lf 15101206735) (lf 131407143526599))) (node (node (node (lf 9739988966106397196292) (lf 140203773452495) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229469349) (lf 3539285) (lf 125906229469349) (lf 125906229469349)) (lf 8523341871) (lf 16711885013)) (node (node (lf 12013723795) (lf 68726792364093) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 57349) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 7969822190145161576584) (lf 3293443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 11274616849) (lf 3557187603) (lf 3557187603)) (lf 6241755211) (lf 843875)) (node (node (lf 12819095707) (lf 3195179) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648923) (lf 138550948364346) (lf 103916399648923) (lf 103916399648923)) (lf 14295916739) (lf 1621361843598295080))) (node (node (node (lf 1286277) (lf 1153052362330144944) (lf 1286277) (lf 1286277)) (node (lf 96218610196643) (lf 3539297) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 12765570287955625000986)) (node (node (lf 99516339626131) (lf 1153060608667254972) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 12885426181) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 15101321435)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387141674136125476) (lf 15435874321) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 87046201075363972919820304) (lf 3408183) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064504349) (lf 139652204838996) (lf 33539064504349) (lf 33539064504349)) (lf 48933972254741) (lf 15638241449)))) (node (node (node (node (lf 1204357) (lf 7315693645) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3424579) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (lf 14966907031)) (node (node (lf 1695879) (lf 17114800375) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 3309933) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 1253401) (lf 9408965512754617893054) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 10200743943) (lf 16040468655) (lf 16040468655)) (lf 15638077637) (lf 53332690018337)) (node (node (lf 10805813403) (lf 3522841) (lf 10805813403) (lf 10805813403)) (node (lf 170427658059798) (lf 98967321215016) (lf 170427658059798) (lf 170427658059798)) (lf 14966972619) (lf 1062977070777794724))) (node (node (node (lf 1220741) (lf 8523735143) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 3211601) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 1777877)) (node (node (lf 1812111379) (lf 1153058410315055288) (lf 1812111379) (lf 1812111379)) (node (lf 3959791659) (lf 3416479) (lf 3959791659) (lf 3959791659)) (lf 6644392003) (lf 123709890977949)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783081) (lf 15301640199) (lf 106114751783081) (lf 106114751783081)) (lf 6107521091) (lf 123709890961569)) (node (node (lf 2080595991) (lf 3522851) (lf 2080595991) (lf 2080595991)) (node (lf 1116994424494424216) (lf 125356405981236) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1712333) (lf 9076870068535266394310))) (node (node (node (lf 237585) (lf 17248936173) (lf 237585) (lf 237585)) (node (lf 8412526037914533249156) (lf 3391835) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 15101272217)) (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 139269) (lf 3288703013) (lf 3288703013)) (lf 11953868503918561476612) (lf 9298167940976811278492)) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840803) (lf 12482723857) (lf 3959840803) (lf 3959840803)) (lf 7315529805) (lf 811043)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 7010609527555859234970) (lf 123158187999296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1728659) (lf 128108608659625))) (node (node (node (lf 1679517) (lf 1153051262549885104) (lf 1679517) (lf 1679517)) (node (lf 783718705347707014) (lf 3457381) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238779502624) (lf 122610379350227)) (node (node (lf 117108525703317) (lf 210015244501054) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 14630469637) (lf 15906349229) (lf 15906349229)) (lf 1630403) (lf 15101321423)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387141674136010772) (lf 16912449553) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1695823) (lf 59930162274341)) (node (node (lf 106113677893785) (lf 3522871) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 136354072559706) (lf 35738221977645) (lf 35738221977645)) (lf 12544200348022960848916) (lf 16712016041)))) (node (node (node (node (lf 1335431) (lf 68726792429645) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3162439) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 1108007568621060246)) (node (node (lf 927837191354318982) (lf 2089207) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121808009) (lf 3359091) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 68725718605853)) (node (node (lf 48930482233365) (lf 141304359002305) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819226791) (lf 12080021511) (lf 12819226791) (lf 12819226791)) (lf 15638143185) (lf 12986944728738600452128)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703129) (lf 119858042454056) (lf 106115288703129) (lf 106115288703129)) (lf 16040845519) (lf 61029942616103))) (node (node (node (lf 188423) (lf 8523735087) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 3162451) (lf 95119098552483) (lf 95119098552483)) (lf 8523358271) (lf 16711950553)) (node (node (lf 5570224147) (lf 17114833147) (lf 5570224147) (lf 5570224147)) (node (lf 10994520702001000833058) (lf 3539325) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161584323) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 17248821441) (lf 119307817394325) (lf 119307817394325)) (node (lf 11879686313) (lf 16643981319) (lf 11879686313) (lf 11879686313)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 3309861) (lf 6375596055) (lf 6375596055)) (node (lf 33539064422427) (lf 139650057355316) (lf 33539064422427) (lf 33539064422427)) (lf 6107603027) (lf 9076870068535266164902))) (node (node (node (lf 630789) (lf 17248936145) (lf 630789) (lf 630789)) (node (lf 2751782947) (lf 3342685) (lf 2751782947) (lf 2751782947)) (lf 140200551866543) (lf 52233044189259)) (node (node (lf 46731190542357) (lf 139105067049149) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 10200743941) (lf 7315234853) (lf 7315234853)) (lf 15369543875) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3547567) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 14227767313) (lf 12148170899) (lf 12148170899)) (lf 100344827939109294114947140) (lf 15504007363)) (node (node (lf 53328528793625) (lf 3309873) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224218816401005428890) (lf 138551351017536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 51133264076883) (lf 16712016103))) (node (node (node (lf 385041) (lf 203416228479026) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 3424615) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 7822122132367603810436) (lf 141304358953151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 15301640197) (lf 3288719399) (lf 3288719399)) (lf 1892551) (lf 140202833862815)) (node (node (lf 1286173) (lf 3490067) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 92369177608216) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 13134568224772871192612)) (node (node (lf 7084274890716363292816) (lf 3473723) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311901) (lf 126458870415456) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237781) (lf 7315677259)))) (node (node (node (node (lf 1597603) (lf 15906676941) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3162443) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 1777753)) (node (node (lf 401425) (lf 991336) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 3506547) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 68725987057741)) (node (node (lf 10330573015638421438472) (lf 17249067233) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1450033) (lf 12885426183) (lf 1450033) (lf 1450033)) (lf 1044953874094915720) (lf 141302345490653)) (node (node (lf 14832345237) (lf 3440927) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 136350717116456) (lf 136901614280857) (lf 136901614280857)) (lf 1513254010252525584) (lf 13208337187768711561254))) (node (node (node (lf 1237127) (lf 16040911055) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 3391829) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 16711884953)) (node (node (lf 10403094675) (lf 17114816699) (lf 10403094675) (lf 10403094675)) (node (lf 95669055742114) (lf 3441023) (lf 95669055742114) (lf 95669055742114)) (lf 14161633475) (lf 123709890928797)) (node (node (lf 6789122479188201341064) (lf 3195139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 17046683655) (lf 1466419) (lf 1466419)) (lf 119860593516738) (lf 1859683)) (node (node (lf 10805829783) (lf 3408169) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455803985946) (lf 123157785346106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107586579) (lf 57731273498665))) (node (node (node (lf 9887797121271134814212) (lf 17248919761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912548903) (lf 3408225) (lf 6912548903) (lf 6912548903)) (lf 1144019871287689374) (lf 51133398212635)) (node (node (lf 83418980732527781374738436) (lf 1153060609606910172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 12080021509) (lf 11611234469) (lf 11611234469)) (lf 14295867589) (lf 69825498701855)) (node (node (lf 87421711769747) (lf 3178765) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 15033171985) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 59930430972003)) (node (node (lf 53330676293661) (lf 3473717) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026797) (lf 125358553464916) (lf 35738222026797) (lf 35738222026797)) (lf 51132995624981) (lf 1908965))) (node (node (node (lf 385055) (lf 2023603) (lf 385055) (lf 385055)) (node (lf 57727649128487) (lf 3211625) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744825) (lf 9224371956933029609626)) (node (node (lf 1677910035) (lf 140204578824415) (lf 1677910035) (lf 1677910035)) (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 14027382981) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 116558433779736) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 130307497681093)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 126459138850916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 972894631594852500) (lf 7449894955))))))
set_option maxRecDepth 524288 in
private def p2458323 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa42e18c8511621b544778d7f0f7e2bdc27185ff0a460dd442f878e9b73187c6844db789c61e1a6dac82310dd36ce40f886e9b63208c6c94daf984a27726d6cc25148136ae3a0879a9b531d043cf4da78e8e1e726d2ca6b137d368e3818da1908e24126cfc4f70f5d36764758d9b999629726ccc317012d365e520871b12a22982621cc43157136563e888aa93fb35a450345758aea23aa1ffc9fd07fd354630f8893115600a401287bb0fde35426b9c399115d35a655789da9acf1b9c30b4cc18052009c66088ae999b33345838cfd1ae62bfa666c61f04aa359c57f86250c4e2bac5798d6911322bec12f8adb1b2a33bc6664d95905a16cc3f6833b10d933364ec833b199935a62e1825515a22b2465186170b2613dc36a86f315f6025c12f8adb065e23bc55c895913b233360148027113e0dac3dd87bd15be333457b4d678c3e09544498d69192a22cc57d83a31acd29ae5578a6a9b2720940394d91913e305c56f49bd8052009444988af11560e641d187bb15be2b6c1a08287071630d44de498d94ca26326c7c8931b1b18c46844d8b912632126c4c627126e2bca6c3ccad11d936164498d809b07187c6c040558b862b445648055159e328c30b859309ee1b543798afb11de025c55c82f312b22814238889f0f820c9a6c0c7e9115535fe014802515722afc4ac8951137a27a4143838b15b60d041ce8ade982f1eec3de87c115ee305c56d4cb78c4632da6bec82f0f4535ee35d8d7989be17ea6bbc9e515762812661c5c3005600a4651861709ee1b5438f8afb11de17ec55c84e312b22bdc53487bd198535d664188ee9ae7224c30f88ab1ad3095464a8d689ae324c45794d6f91da35b63cb889e93232a9c4c84d5d8c4e35726b5c61f021e2b4401186250c4e2bac57985c30d7a17ec2fe84df1ad621e447188df033a0bbc0394d6b8b86328c30b84ff0de61cf40cb81f69ad32bec3f78d6784be2b6a67ec8970c4a189c5758cfd15e535960e784609ac713dc30c4d61906a23b26afc08302b625b44c9caa9132535764958af29ab70dac6abcd5713b1356641788ea9aaf256455c88ee9aab10341e94d5386ee1e326a8c28715b5353e2fd888311bd353627280729a970f8c4664d4990ee276455d8a969a8f1f8c45544d989b217ea6a2c82900e5350e44b8cfc9a8313bc30c4d3f8d3617c269ec8930fb234ee1d188ac9a73224c1d18cea9a6f20f44834d358d8a237a699c8a115fd34c619d84949a5f163429c4d2d86761272695caaf155934a6345894f155a2332693c8930c6e24d44554d2599962762691c6311161329601580271949348636a88ee9a3f0e644564d1d8b86186268dc63b1155346631d8cd89a2f00a4013834106d60e2c68acc3513b1344e1d18d118fde3372687c8bf08a230ca686c8b90cf9342e4a78a749a131fbc66c4d078fde22aa682c6d911dd340e36a86169a0318d467fc5b30e7533f62e1862d0de2185a67dc6350c2d33e63e088a299ef1bf430e4cf58f7a228a679c33b093d33c641687b099df256455c88ec99db0f741dd4ceb8fde22b2674c95713c5339e20c8072948b2b4456480230c6a16cc49b886d0e761cf443786ef0de6207c410809700e60c6c0d0849a92ab25545224a6f89d21862521ca6f152a290a672c36b19c7291453289e099c30e8c66e4cdf955e28fa66ec89319b718ec4584cd9873a22c266bc3f31905335662689de99a7320c4764cd192b22ae46534ccf91022382666c395048e0a82665cabb1571332619d82a0998f1bec30e4cc58d162332661c7410ee933061cc836b15bd32fe1dd89f192b227c265ec91711bd32ee1a18cb98052009c1b54cb795d632d627b8ca2996713a46514cb18f9622aa657c647115532b65528abe99570e6449988ac995313dc3da4a1b9546286a653c82f11d932962db85ec9947170c3178618994320f44364c9f924618d4378873a993b16dc5754c9b8c6e1f4464cc9311155325e20b88e0992b226427b87d70c761ed4443861899270d0c1f4836699230d0412f836b191f1e7c4ec8c8d957629ca645c56700e532263a08772990f104c0394c698aba31a2642c5c30c62185a641c34115722afc4ac895113b228144f4836908da04441c64a11943e2a9c5084c818f161e242b4882100e531c62ca8c7098ff21242ca809698fb20fc04b4c7b9122223263cc743101a200a63bc743101a30bc4018c75955631ce55d8a8298e30c6c04b4c6f911e24644824c6d8eb20082635c743101131a62af88de98cf116422b809698cb1d544464c639086244c4824c61970603645d64c5f87161e7462ec9eb14f32a5453c4c5b84c2098c615cc2b0019316606685ea98af088c3c64c55912e1164382890e98a703341b54c5183420f4a627c16f0cf931364a98a6e9897097c1c54c498c3e184a623c3d310fe241a622c94f13b60da2621c959147930de0068231186d310635b8072987f0d641ad8020987b18f430c4c3b92da250602f894112c124ee49d800c9873003461bc05f12762a9c4af4c3595762792619c35308020f4a618c44111d930be1f988ca985b13dc3094c2b810624fc554896c985325b40414c27919230964a88ab0984713a43cf4c218b9a173c0104c1f84d21ed260ec0eb0bfd306e271878a983303c42ff4c1789c6091c3c54c1589c617ea609c02f017e06440b8808500e5) (ReplayFast.packedGroup 6 0x3aa635986789d4f2aec4ec4ea587b62392751c39d115939663dd87bd1cb13a8644b888c9d3f22e435688e29d3b256455c8d509d3722845b64e998a721a0a682c4311a093a5e45b891311c1331e44b8cc69d2b22dc48988de9d2722dc46f4e91814e028c3dd87c305522d22747cac5141711b44abc95714153a36417879a9d17194c5a24e89917e241a743cc251cd13a161a4838c984b30945364e83905e1e72740c38b1cff09e42354e7d88560e3273dcb611cf31a6c46448a58f86229273bc25f0f3d39d62dc85bb187139ce30f88a49ce30d541ab80209cdf1d0c40784cd0ee139b64f28abb130d39ae405886e9cb339645b44e69901a232a733c34910ed39067318e409ccb0e2c6c389e89cc7187c4504e6191760f42721c391071e10dc1a08e42927f2aa449f4e5f8152028c3ed84f70a3939760f084729cb7077c61dcc3b0105396605480a700ca018c41e8ca1105621a272bc2d5059e11ca72ac3410719394e44e8b6c9ca3202440285490a61393e4068c2e9c9b0e741544e4b901639263f6886e9c8f03541b44e4587ba11b2721cb4d072a2d52720c63b16d938fe4168e3d84be1e7271dc34307ba0d9a71cc959157236fe4178dbe9c6f21a44168dbe994302a40538913194138d63e9886e9c67097c5a4495f92be017a718c01f0a7124f606c85ea927724f449d4e2f955a38b640688c89c570fcc4664e2981b20da2713c2af056a199c332815302ae14bc2948c389c4b33543b94e23910221e43e98c7d0f5d287e5538a1e9c4312d42ad84e69c3f171433e4d35925a387467388231a69387647188e10d8e36c270dc8cd1556256455c8c309b6716c46d94e19818e0432673c41b19cd385e2b285610f0d385613687b49c27210413687b09c1b3834708c6c1104e237a706cd451c19383e0f986c30e6d383646f88e10d86339a705c905121211546384dcb89fa372a704c56b00e61b0c4154e079132381600f84fb0f5e1ed4420826e9c07159c2734e01908221b26fdcdf7104e20a46fd4dff8ea21e2a6fecdf7104a208c6fdcc4100e637e620d88e29bef237c4708419188137d63188be69be722dc45c8c0f1be31b645f74def8c2e141c30e4ded837e072c24d4c418d7231026f5c5910b0a21b2541c8d1155625645418a971006198443b4de99086379e2d4886c9bcb0e840fa81469bc7193c39d4de189ea1eba6efc8870bfd377641e87ae9a3b18cc68e4ddb8dde1cca63ec84118f937663e987b09b27066c2b58d929baf0cec24b4dd589ae1e2a6e9c86f061e21926e8c94f14be1c526e7c2670549373610783789b9720fc3d74dc98096051a6e3c4e30c0537164068af69b870bac0394dc1809605126dfc43711d936461cf88ae9b130e7c4564d7f8e8e1e8a6b8c8c91ad7332c5554d678fc622c26aecabb14d1354621b88ee9a7f194c45a4d31911e348632988ae9a2f194c4584cfd991a29a2679c87b19a7091c666c7e10f112b2620f841d1591330e2148ca68aeb15cc2ba4cb7872a34b260bc4f70a412b3e1ca8cf29593208c0394a4589ee1872515c02b004e34fa4edc35308020de24bac3951a610e0e317861680ab0e0c02a8d32929b020c4a68974937b20bc57d495387d20ef24a4c5cb1acd16866cb85f08b0728fc5578a5e870718ec6c285831126015407e802b004e00941c18b07123624445798b0303c2047c4c4898b129e254451f8a610b42321469f8aea8b431b5437d87150d162bba1c1c4370706160e4998ae6870718ec6bf805501fa0e0c57588931ae200ac013802503c2047c4c3898912b2253c55c8a3f0be21a1c57785cb1a42185a1c1c89300aa03f464286d5004e00944778ab912b2261c08f81e11ae1015e0b783d880ab187c07e89bd15fe18943138cfd15d62bcc583805515ce362402b838310f6226457d889f0b662b4401187bb0f821ef456d8af70676138c522878b10de07cc1228385903e01ca1c1cad1159203f42e186171946164c379809709ee2bec36a84ef09d22b9c2d9833308522b240118387070611045718c3f070a25645398ab911d620b443687bb0fbe1e7c3a08af6870b0ccc014802713b20dac44f8adf0f76305c200886d11020c541e840579b1203f43138af30c4a2bac30f805710f6226457d83851a2e36421c2c0fd070a333202bcad11592170c30b8ca30b261bcc04b84f715f6008c2d98333113e1eec3de886f15ee207c4108a4503e601ca02ac9bd15fe03f467e8b0708ca10dc65b8d6b160603f467e8b070c4e189457581150c3e04044ed8af30b862b445648057159e2b1c651861700aa13a42c984f70daa1b9c37989cf13ae2bec4778aef012e24f44a48ac105e625ac5198953010628ac41c85a10a5a160a4e1c957138532de57f8cfd160e189c579862515d6187c6ae8cb7160533063de889e996f330c4edc87b11322bec44f8c1715be345c1f9879719a526f630f8893196e2b9c4998d7315be0d044de83871aa226fc4a789db198126f630f889301fa24cc6b98adf068233344de4dbd907223aa4e0caa5138136ee6658a689b071fbc4584cb7996e224c6c14cb781fa32dc21b8d7e9b7336bc4664cb7996e35fe48c8b069ab727f41b74cb7996e2b7c1a08d71112600a4013862315d6321436a8d5a996f224c6bf8afb196e35c26bfc10f15922b4401188931b72013456d861f04be24c4579862315d6)) (q (ReplayFast.packedGroup 6 0x1acc7788b589e8b28344f74ebf909a3d1435686b312263afc5b08eff16b13d167a2871d0152029448f8f6b8c6a1cea7a2c06100ca1b4c44f8f571e8a2da27abc7bd16ca18bc7ab4f658c3e3d727a2c84d117a225c38e8087010a20f44878f3d124223ec22d45f78e3a17dc4844f37819205c277ec3a109293abe0428b0d021a3864753c0c507a538ce00e80c51d31213638e80a9014a01840328f37109a1b2c7a686d0909b3cdc38e8f5d10992796489883d112a3d4a426c84d16d125661ae888c909b21345b68f4519822d92426cf651e8a2d9479b871d1ed638cc5ba88b7111e24244558f530f7620f44ac87eb109a2da45a488e107b63abc5a6822f0682097c1b38ea713c93a7653b8e9c9c673d9435e8b6116ba1b644748f6b1e8a2d9479b8f6d1b2a2da43a088eb157e2a9453b8e33010e02244258efc9c671eec3f58e329edb20b477d882f16d132b643b88eb195a2a6a7b5c9251ec93da676a88ea9ecf1f5c4584f658e3a02a479b80a500c20194367873b12622db47b287bb01523cdc7a28b6501461ef47764f658e3a02a479b80a500c20194367873b113e3d8e4988b6c9c5f2abc7174f459e6e3d1403080650da23d645b68f619eae227a7afcabf1b7d3d762e1889918593d6e21b8e549c87029c05182470f120aa4151880b04aa23245588ed91c853d663f18f509eaf1eec7a84f459e8a1f7c77e4eed9dda14827aac8b71e793d4e45b89049ea3138c05480a30a4538ce719879c9e9f225c3094f4d92561cea7a5c81d0152029c4928f498fba21ba7a2c81d0152029c03080651e8a1d443e4878710de24ac27186ca9e8f2d241cd8b4c9e8b207405480a7010e022442589131e753d0e2e186129e6f18d479b4f418ea2091c3e7878a9e7f10c44764f3d912e241279dc7df10dd25be3a18772921b25bc041490b921621e44864f398f921e1a79bc06100ca18bc3654f1f903a3a5a75fc0a9014e1eec75f4ebd9b361c52750cedb0719298e5328a6291f7019403088fb123e1b3a47dc91f00c2019436985c50bee23ec47b88bf0e3a02a40518c6f16da228444f861f0f76184c27b852316d2138c75e45f7923217da4a8c4d50bfd17de2fb806500c22db44898921123e2dc436786d30b8a2d5445f871d0d0a3a841e8833f10fe0d4c4878b4d1c560fcc5588f1f12a203344ee83689d43021c03182bf043e08747504c7598ea201279ac2bf07a93cce27884c29e6303f41c645f791b6018c03085f71242109a2fbc91f123217da796c01d02de3a622fbc06100ca236c36986cf0b8a1c740428b0d16da3cb42fb80f101d60434797c8970c2d3cb62e288bf0e3a3c7c44b890e9e3f20f45b488a1113e187c3de8f1f0bfd3c7605280a30c8e0e7c78e4f2b8c3e351a794c68511993c6632481489e232d140788397029132861f488cc929f253c5568e2a92b320f43a38b688e3b25646508f1116e22dd438e86d50d0a36145b68f070152029c78c4d858c623612793c085161a049405e810c9e4b23341178f0d956e33a41b3495999423c4436a86850112021438f87070ce619c47868b6d16e224cc5ba8087010a2d542308d511572256455588cd07b60fcc1f18b4d16a23c8e1a983d29e1b328438f8b611e221c7444d89391e1a228444f861f0c4e2d141d08b491e4302a405187bb0f86148c78fc4e316c93c3645086271e193c7607881489e3735ac4664f1990de21b4405882d1e2f232478acd6b11d53ace05480a31d653c367868b449e2734ac52f4f118e3a022404286b30d7a1c1a786c71d0c5e02a405280a31e1929be07e8a6e9df30d041b34eab89d23aaa539c0cd1df127964f28a7307161e74214882d120d328603080650de21bec36780a9014e244c650886f1e1f3c1c3f48b6c9e1b051c0a4860f0bf2146a781c6271141328603080650de21bec367881d16ca3c0c5b68f0919423c2e6608b689e132db4783c7bb113d3c161d580f107613c0e03080650de21bec36789130e3a225c3188d809df313142ff4ec7845e32226aecd5d13c91c7603280610e3a1bc437d86ca8e3b3b1c5ac871d1df22d82780c22f0ee93bfe310889c9dfb02a4053886d11b221a277dc0a9014e24943e8886c9df33bc45b68ef7924a3bd63f48ef39126346a778c62111413bbe40587709ddb13dc5b44eeb96d23ba605480a31dcf13dc3eb863b0a413ad63118eb49dcb03641b54e9d8f761f8c3f78b6516921d0471e471d8e3a1c7c74e8ee39b0a2db2770c3411a17097c43b879d1a162a6276fc4371aa23b761c58edb957e3b6655289e89daf1f8c5b24ed5957e3b4e5528a769b2b224c6ca4ecf958625542f44e9d96b22dd438e8e9d16aa3b2c5a28ecf113d3b461b585e70ee93b3e05480a30f76148427b860f16d237943e08b489d9b189444e4e9d8dce2d745ac85b70e3a1b543428e9d1d9228f405480a50146227c3dd85210a46183c2628141019a17ba765c62511413b26450862516893b1e03280610da61b9c3684ec587ba0ef2761c06315aa084c1254e679cce0e2c54c8aaf13cd2a5e4ac8a9710ed374600d801d0eb528fe6e88a3e9d8312f425c851c98db2c3456a875718d93afe436886f107a20745b48ebd8f7a2d9275dc3db11993ae6117836e9d6f297438a4eb583c21c52759c7bb0a453ac615f83d89d5f22bc23a8087010a103422d4ead905a21a2755c82d0f35) (ReplayFast.packedGroup 6 0x25ac041500985c60afa803c8970de22422802c6a120070fec4665001919623241fd83f90d3e017a7ffc307060a0e2a7fec4491ff71b7c4774ff981aa0fec1b44ff783120da27fac097187e3fd41e9496780be29644b34ff582d200827f9c68b17b51596433856510d90e1e1c381189fe33f0c24a82a706b23eb413a831107a939ae5ac8aed1cd524fe49f800c9f933f2424d4fef97c23ee64178be69f6f3ee41d18fb694272a8c5094fed85f20bdc1c54feb819a0da27f4c40711c134fe3f78d3e9fcf08441284fe5809604fa7f1c2df057d3f8610c821707a13f7e34588c89fbb2a944ee83669fb735ac4654fd9987e13c43d74aad955e2ab44654fd785be0f427eac497093a10140e181f8984322644438c1f1841388e44c87db09ee12547ea8fc31106388c0e1861c9fab2264444888b0f6a372c30e826b0386025a66dc8990fb6336a7e9c8990fb613dc31e804b05520a9c290820f04d6308430c86130212162404b4fd184c21d2c3ce4fcf8b5a1cd27e6c88310f2185a7e5c9490c2e173c0b944938c7a012c0a28147019a124c1b58223055139ae1ed8407080a100c5f280730b5e39ac4654fc99f5a0f4a7e3c8c117b63f1636c8d588c2b21f430a4fc387a63eb424a4fab91263eaa7e0c22306cd3efe44988b09f7b135c3c34fbb848e276a7dccd111f6f227c5f14ea786b63a9a7dac4ef0c253ece37d890e9f63172c4464faf8b6607cc7d24fad837a063c0fc4fa18676012c0f782a9070a09147d04fab8fde22ca7d4c82f17c13e9e49b85b310d93e961c2886e9f4705941e94fa180e63e7e27087869f3b2afc475438590420e1250bcaa7142d3e6e1a4844107793e662e286b311c6387c642c67905de064c634807288bf072c0e78c8488bb117c048845c9b0f2ac453086a1119a060c38a4a779b0e29da7cbc3cf1f2b0c5415f4f938d8e1b140394f918d821b0c039429b85360a642914f8f80de01c42104f8d911e24644554f8b86fa0de40ce80f69f1322f44608bc89f0f2fcc45f8bbc9f0b00cc3c54f83910e1e1c3c48033047630827c0c9191de93dfe1a48f7d88560e2a54cca9910ed3dee12f8c5f8e8e317a7bcc23b0f1136660208d989eef211422b89069eeb0cc4422886c9ee300bc01985fe9ecb1f743c74f5d85ce10827acc5c31e3b18c42fe4c67812e319c38289089dc708bc7718ec69e032ce404b44bf8cfa19fc25f853892d72a9c4b54ee399aa0d9a738c4b50a7138c63cd8cfd0ee1309e017819d1b612b2657c8ac9175d29b601780330c01290e1a18366948317a4521877493df309c536498b9562232247dcad5161a39c2426c6471eb117de5528a4087972a94536435d93de2db431d835c878f2a944c5435d93de2db41ae892513de3b8a1aec35d13de2db403080650c6218dc369435d96e227bc5b68893109a172c38e808500c2022403286850c2e03f47ae8f1d169a3dc447d80c7078e05c41ae8e310d050f1e342884d13de2db438e88930b96185c07e8f710c26029c0528ad5161a30fc25d84b30d0617fc1e383cb1e4e17dc24a8b7516aa3a7621b8f5691f71a1442689ef16da2dc438e88930b96185c07e8f5d1e3a2d347b886130152029c043808500c6018404480651eca041c4468f0118da05c45b48f5916ca20ac40688c915622a9447d884b0fd221a247dc9ef16da224c38e88fb11563cf44168e9c9ee323045a88f71117a2dd27b8c3e91c3611044178f5716d22d544998d949e033c044464f65969a0d0444985cb0c2e03f40428b0d011201940868f7116ea3dd41c689e7155e2ab46508f649eeb02240328f749ee3224c2e58f770c2d3c764268f5d0d522d844f78b6d0e3a224c2e58617010a2c3404480651e3a2d140868f7116ea3dde45e8e329ee3172c04480651ee23dd62208f659eca2d427b8c8930b96185c07e8b711ee23dce4998d729ee302240328b5503c23d945a883e306923db62368d7707193d964608f2c9ebb1c744f78b6d0152029403080650da624c439d4f5786823dc47154f01897a3a6275fc7e911613abe3a087bf1e0127be7b689ee9d5b18bc7ae49ef8e3a02a4052806100ca27bc7568b69113e22847ab861f0e761b4a756c71d1d5a27bc38e80a9014a01840328f6b0da527be42685cb0e3a018403289ef11323abc369872d18593abe38e8ead9eca22824f7cebf16ea01840328b6913de10dc7bb8b549adf1d1c4178e3c93df27bc07e8b691d7e2dd45b8806100ca35bc72186d3126e2d547568e3915553ab634288c91c56202c5a6889f0f7a1f045b28cf31691390e7ba8b689adf21342e5871d00c2019430b872d0c5e1b4a4f7cb691d7e2dd45b8889b109a172c38e8087010a1a147218f7916aa118449c872d1ee6185c5a888c11ade3dcc5a880a9014e23244668e2b10160f6c5a68eaf1ef60e444f78a0d158a227c47687bb1d593dee5b480a70146095412f8b4907361fb41534f7980c201947bb4e4380c201947218f77926e1b4c7bacf57113d390e450861f1d7e2dd45b8889b109a021c042868516aa118449c86a916b218945a28f7316a2390c1ed88cd1adf2ac45558aa5157627a455c8d6f07213dce6a583491ee32ac476c838c9c8721e443f887b1d7e2dd442680a9014a028c0308ad50d0a0f4c0b7889f0f761ef43e0852116ca2d243088e4301f205027b7c0eb06f53db642686ad16c2))) (q (q (ReplayFast.packedGroup 6 0x120624388b317c612041d08b7f08fa11fc5928b59089a113c04b8f0317ba16ac73544818902124c44c8be08927121c2288be711662f8c19d8b2516b2113422780970852124c69e8bdd19862afc55289e913c62f7c7dd8ba91142227c1a0861f0c4e375c1c68b7f01fa07bc6e44493890e11445f388b3164a2d64226844f012e10a449b8bdd13c6124a459c8930903121c5928b59089a113c04b848111660cec63e87d51bcd22ce5f08481090e2c945ac844d089e025c6238bdd0b5622cc5f18d3d08fa39ae450861f1c471bbc39d4d3d964a2d64243844d089e025c19d8d3d113e375e5ac8aed0f761ef4544838517bd34f620281f3093d22ce1d187eb0c9a22ca623cc4707460e8480a8be2988f0cec5f08481090e2c945ac844d089e025c5768c4717c6278c5ef87e111422a24313838516fe101466dc1ef093d311e2408cea9843165c2c4886c9513219c2c5886e93bb22ec7f44481890e24dc5ee89dd0faa2d64592844f18fa11fc5448be3090611e4240844d012e378424387d516b22c942278c7d15da220444487590eae00842438b2516b2113422780970b5221a480483d7017e03147f2901495731ed412a8e649513121c23f8cdb13bb121c23f845117ce10a45f089331512124e5ef8fbb17521f8449b8bdd06822f8c6538abf154a27744f4838d114203f4313849316fd2a26243893317c22c945ac844d089e025c49b8bdd13c72f8c3f685a919ea187c31384f316fe25b60258520890f0cec243448d952a2a22243ce2308062d64576840500e612344f18c471f6e1eec69e8be312da2f9c73585af155621bc55d85690ad62ae461088a111d6121c30f86d50e6e405c5ee4c2193c6375c44c8c209baf388c2018b5915da101403989e31f6e1eec2d68c6789ee375a610c48d093a278c71184051f6e1eec5928b5915da13dc7e98c2103f23f540df861c92db12344f1896d164a2d6445f8847109222546334e2386763edc3dd89e3091a25b424d8b2516b22bb463e8ded0386226427b8c210c39375e31a8518891b278c6eb8489091a388c5f18b2516b22bb449b8bdd1fa64052711cdd7091240026ebd01b17c624dc5ee901716b22c944f1896d18fa0cec24a81e9037e388a6e5c6350a4134e622388ec987f012c0a449e39f6e1eec5ac8aed17c2278c61f8405080601cc69c8be30f7a0cec2d78fa517bd30fe4f18be11f6e1eec5ac8aed187e2f8c3de833b17be125c24d83a116fe3ebc7d14c3f8746375a4f1cbe112da311c7db87bb16b22bb480d8be30f7a24844968937109e2f7c5f38be517ba30fc1ed8401080a100c5d48073068213843c7822306ce278c5068ab7158a2334450870b11d530fe5f08fb720362f8c3de8bdf12da213c3dd8b2516b22bb461f8881110a1e1c3c484d709c2091411d802100e605947cb4c3f97c23edc80d8be30f7a2f7c4b6884f0f762c945ac8aed1b9621ec61f4dcb9f6e406c5f1892117c21ef45ef896d109e1eec5928b5915da3e0c61f88890eaa1d4c1e88021062a3a9c42585970b2a187261fc7870f1230fc270824500e534ee44c8dca92db25b47db87bb16b22bb475b88811a762f8c7e48405080601cc6cf833b1f8d3f2619d8fc89a7721e469d4fc992da3edc24b83a307422f8c5bf87bb1f4e3e8e7818bdc9d6f0cec75b840316b22bb4202807312da3edc3dd85649b3f22646cf4eb7867625b47db87bb164a2d64576849707460e845f18eb71fb23f2275bc49b0f762f843de8fa710ce2f7c80f8bdc92db0cec4b64c3f8f0e1e2426b823b187e3e8c010496da0362f8c7db87bb16b22bb475b8405080601cc4b68fc69fe32a944ee496d97c616bc43485691142187c4b64fc78f762d645768be10f7a16bc5ef838510d13ade80d8be31f6e1eec75b893720322f747db87bb164a2d645768ff49f8722644464fa1848a1e2275bc92117ce406c5f1892d126e2f945ee901717ba3edc5f087bd17be1eec5ac8aed092a074c7e1888111823f1c7d08bdb15722dfc36c868b1576189c75b4fc39f6e2f843de8bdf092a2f743dd8b2516b22bb480f88690b5e40747f88245111201cc0f78fc2a03f2d64576838503de4052542caaf15093fc624a8869203a091403981ef1fe214443c3501d855214443c7501b874640067db87bb19b9311e19d8fb7200220b43dd8c47080a2d6457684030aca01ca744c8951d11404e4488cea9f53223c7444c47a002125c1d0882d1f6e1eec6238be71f52404c80cc88110f2367a809caed164a3edc3dd882d2002125c1d08c4717ce3ea47ec8b591f933e9c7e44fd9911221fc7ec4c4789361eec5ac88bf188e3e9c7d650019f6e1eec5ac8aed067624844998be720261014201807317c620b42d788690ad22284417861f17c225b627b851892c3401441a808312da2aa44b09001102a204c02f501392422f9c4168fb70f76404c4408879105e367c5f05013926e2f744998be312422f9c19d882d1f6e1eec5928b5915da20bc5f08ff5a02e404c43490191fc209ac80483d1111221fc7fa5019854e012c7e1888910fe1ec2809c33b0b52404a80bc3a1202b3c0c5bf5013892a404c44483d31f8606f4025809704d60a9a809d01304d61ecc28482a6a0273fd404b887f201d3fd63d887af1fc213d42788ff4a02313843c7500f837a0f4a806c1c907a5402e2d887389b2723846c988e292d7) (ReplayFast.packedGroup 6 0x16f40aa8c2aa0eb287c4af507393ea294471383baa0e31104812506fa0d23022836c957158941a675b844104be41a2835ced9204941a676d9024a0cf0e9445a506586d20ef4459846d02f202bc0d3906382b6037c4be8994a0c311041c64cad8e8e20bc656505f8ea21f2c44887aea0bb207482dc7c920b31d446db4e8188620f747408a42a0af11142218c3aa0ab037c4a2897ea0a71f4445650519d6e2afc1a489a2a09f23ac41787d1176141360ab8c38a09725f44b1504988562f62823c0a1013a1c625aecb5d0032005400b8a36a08b1d1c5ff504386862832820c3a5115d40fe55f8743134540f68138158a077250c4ca50398f7e20445545037930a243281aca0d157940ce81983430e862832819cabd1d6d40c634c902f899a17a2816c747141940ae4d281e2a05327643a18a969aaf10c46ab8b10a04f264c6144b1187ba2c426f9cdf317f140961a4838aa0472fe43458beea04316242c98520897b3edc25e8618a03f10ac1f1846aa03b14342898868a0372284532501981e610541bd5017896a1a0280ac1c902e540065fe868b17e53fd660287c317453f9e1c280731fb313943c64fd584da1ee27e9ce6918013f263ef87869f8f1f4c3d74fbb80d6019c3678a6c9f6f010c01f86189f5f078438b4e838e8e3a0a7d6ceb71e593e1e7c38fa5901a30127d1c1c902e13e1e7718c049f0b1d0c40687709f0730145ec83e31cd13cb66a88bb89dc71d0c3b84ec780623e1275bc44111dd3a9e5e1834908820eea70cc3551119383626f851a9c0f1d5c3d74e0586aa223410a83789bfb0dec1c08355049935561a4874304ae089c15a838f168308344f54b3d97ea189c5c24b3597ea1a2c5f54aaf955e2cd44644b398bfe067c2fd4b3591960fa45d6868b17552cc651b868b15012cb66d788ca965301bc0b84b25806200bc1c04b21808601043dc4acd84222b3258ec22f19252c661be837b05d60932557caaf11912c563238f6696230d0c1178366961b10ac2354b058c8e359a566c2df04952aee1a4842b04be0e2c6bb846a955f2efc3458bbc955308b46444aa78f7e3b8a552c7571c0d2a8e4978e0c95431d5c7024a9f91823a9a54ec8b91bf900865768020952b2ba454a4a93960a2a4a540caf5150129965808a6494b32c2452c4a5395c2294a527cad9149d293657e8a4c94972be45254a3b95ba28ea51ccae5147128de5788a36953722ec6aa409795aa025a501cad5140500f6016803c953300c470c404d805a0132023c09b008d012604d8048808f00d40234049806a012204bcacd012d006600c8096802f005c04b4015802a025a010cb2500412a56590802095272cf40104a81965a0082532cb39004129665a0802094a72c640104a4f96220082526cb350041292e598802094772c540104a39963a008251bcb290041280e5868020811b0234010408b81160082021c043004101060208020807b00f4010408f811e008201fc03f0041017e501805e801b280c006408394b2020a4a3ca59128d28ce52c8a32944b2964512498194b226024b2ca9312c9252e549894a928b2a4c4a249d5952627524cecaa31339250e551894294532a8c5404a219546292a4dacaa313692616551898492fb2a8c4be495d95462572507caa91441271e55489c693672aa44d9497b955225ea4cfcaa7133d28065538a00938b2a9c4e249b9954e26e24d1caa5134512c655284b0941b2abc54c499b955e266a0c6caaf031927ee5578a4e93e72abc4f94973957625ca4e6cabb14990b6e50682da933328344cc41bb941a06ea4b4ca0d12d126be50689fa931f28344c7455794ca155a4bbca6512ed02ee53280ba935b2994529420d952a083243bcaa110ed26ae54f887693472a6c43b49a1953a21da2e0ca3b0b81267e51b85c0933b28e42e045579452155a258ca0f09610b6e4e682da841b26b4106499b935608324ccc9af041906ee4d181ba92ef26840dd4973933a06ea4b8c99f037506364cc818c92d3266c0c640bb92ee02ea041c973010525964b8808280bf25a402f496392c6017a4a5c96500bd00364a5800c928f251c0064945928a00324a1c943001938c63a08e309c0f00647034e058032381262dc03918b5364e0528d929c67174c7194ea78ba63cb2705c0431c1537f64968dfc959320745644d7d8e8e35f2738c8bb11c534fe1d38d3e9aab0d4c6aa4e6b8f7e3b1a709c7591c2538563ac8e149c1f24bc7074c7f808631fa081c03702050ca604f8328864f027c19341e3813a078a0f3c09d03cd079604e81e481bf009c06f4233805208ca11ac0290469099601c826489db00ec27644d180561342267c02b099d318e45b8c62808f0094023459f8142167a024c0250091037601380dc9c431f8c66e4e1985be3f9a22fc89308bd380e49489dc9bcf0e644ed4dd7872a3eea69ec0331c05330e01f8e18996b226465a4c55917e315207ac02f01e903de01780f681f300bc07c433d814e0cf20fbc0a503ed07f605281fc809b00f402641f9814a07e2638c04318e1043601f810c84e70104139426f808209ba07dc02f01f5094e018825283f702940fd4271808209c213ac04104e9139e01984e684a300c4128424d80620932127c031049d092e018824a98fb02947d64c478ab639c24f4cf891f0d278e0198e2091670784236449383421b4c243c071084d)) (q (ReplayFast.packedGroup 6 0x418e1b483bd08d622cc23680af02f20c8c06f897d1219321645c88e311be321433e503f815e418a795c193033a1a043008c698b1e311a4cdc8b90d66238c46f82ef0b8a29b47cc899b033a01cc6348681017e3e8a4cdc5c50d663c72190c99b06422edc5d48bad1e563bc45d94f2b97522eb45d58f2b217a2eba795c3490db23adc2db903e86430c845fd8f2b205340a45fc50338f9a37fa814cb99215a2fd444f8b990f761f048638bf69e57266c1908bdd17d216dc5cc8bfb17fa0d0c449903320522fd46a38b8301b23cac86989d9152e1d1c5fb87cb1a35434e2db834306d6088c86985eb147a2a5c39f874717ee1f2c86ac81d0f11434e1a1836907ce1b8c370868f0cb22d7c5798b2b06860dac11589411852110c1598837078623b4865c9af158940a65cc8343205208bc449834306d62c4406c8bcf20822e0a819cbfb11262e641a1903317ea434c5c180d91d6e2afc2fb8ff11e5617ac34290caa1a7224c31f88ab0f9641a45fb50cb86d20f6c40e88e68643266c1908be717e6432c7788c0ea1972f9c34385b71746432c85e8c04a197224c1a1822f19ca2e3431f88ab115e0e945ec8b1113b22a5c3a08c1b8fa2302a190c99b1836432c19050d19de22f6a867c69d0d32250283ec34320f9432e77890caa19b21c42f08774a197306c5f290c9913e1eec3e187c117be2f84863c8990ea213dc6cf881d10821ed43c490c5841e09ba190c3211d6e1b6477a8bee9a8f224c31f8d46a18708941158e74a18318ec6ca8beca17f345458850b999c617c2740c5f70bd1339606c8ce512790c8655e89fb157e0d0c7408be315fe2cdc5b58bef0b6e1a1c36c89a30cce19940a982db82ae05542578abd13f62b14713874f0a5214b43fb893f1276257c61483e504560c8416d4e819d021b6485c4e819d0242e65ed90b917d642f6449863b1a8d42ee2dc85bb127542e61a187432171410631f9040a17308bc4498abf157a283431d8ff1079622ac3dd90ab8eea17841b54e81a156224c55f85f71d0218ec1a188ab115e42e42db8687195a24f485d83a5170a1f2c5c350bb97a21f2c5e950b997be1f2c8348be09d032b144ab8abf1db23fc41a18e80a16f16dc3438e26a157224c55e83430e8628342db863b115641a43e88be0a1531d443e48d9e98372e5c36c8b950d0e16dc60d493d8c4624f2851c0d916ed306e5898adb168e0d0c75b8abf157a268c4f989fb213a1d3c71386670cca054c0ab81550a5214b44a18963121a0f9422183ba9337306c4cd8b9917ea2eb485190ad17f1428e85a87bb0c620d0c5cc822f17fa170c3a18a7313ce2af475b8441071a413e36a80fd1b15266e60d90a313362ebc5d58b8f209e42b45d950a58b7e250a827c6d90b8618c444990b5209e2afc76c834908820e3481280fd04be186427b8bb0a0df09e4812499ba146306c4cd8b9b16922e5c83787bb216a2e7c3de8b9d0c5e3ab465a9087039a1d5c3ac8707215228ea837c6d9113e2e7c318906f1b2a2e72837c8930c621d0c1a185c3105e23ac55f8ed91da61e6c274861901fa41824cdd0a31836266c5f88c030db241bc3dd87c3216a3032837c89f181a18c46ca906e93370d0c2e190ab13361b5436c8beb17de1d0c1178631112642d430987bb09d229cc53a8e8d1aaf3ab45f6499ba156266c3dd90b51802355c3df90a4a16b18c4858c8931155266e85590b11aae266c55e88eb105e3bd4852c5c30c5e3dc45b68bd5214a301a859cb67166630ea4cdd0ab216208bc3a1834314d635a45068775094e0dac059822f0e8629ac3ba802b0ee620444078d690686170c5398a430c620f9c59b8b6b12c6250c15a8257133542c66008631112622ac3eb906917fd42be5f590ad8f86227a855c62f113e1eec3e187c11e422ffc7568cb5210e07343ab87590e0e292c854d021020e0132853c22f14e5429669a87d31102421a851cc1b213236146074a7394d635a43ba8a7306d542667fa889e983741e460d86d521322e645fc90a19d5a424a84fc78920ba2f3a84ccc1b0daa41e484c86d9172e2fbc756908517d9426660d86d520f2303c5d18ead213142763a6909b8b7a283283fc25d04b230aa60dd0791836303c5d1907f2133421460550978b361c4a84ac6330bf541761118e3a983741e460d8bfb17322fe482e9093a10a2fda60dd07918362e84606907f21234214604507f8ea21f348434c1b98362e3c5d9907f211f2ec4842c7c1113d41fe2e187cd1142187c3138b79199f138c65a84f70bfe048c28f4c1b983641fc6ac8abf158a3fc4769895721222e7c6678bd508620f74842908e999f2db458085c309c618bc2fd86c51f26339c4148ccf0f0d42462e188a10c3e3dc42718f510bf63e4c41487870f1e220417588e0a11f0f742188b9f08d6290c13c8e82a0ff306c7839069173d306e3ef907f086223bc55f8ac51fe2255c84087511c76088c60d508d9486088c3c4508187ba2e7484090859c760a04235507f8fbe170c84290890c3e3dc41a18b6920fe2afc7f884e30bf617fc7c980cd10520dac845c2230f1d42163ef908521131d44843cead196a367c2cb81cd0e0d42164508c06a1071e2c3c382ed049541fe475882d15fa2da45e9881d10ca219c69a833911023e4c70b907ea103227c603507f99ce239a83ec3e520f708ac1b350798c62224c6a350778b7e) (ReplayFast.packedGroup 6 0x32845588ff106860fa47788369163a303c06c8c051a8e2e32894c7e30f15304e190844118262e64897912906860fa489a88ef22462afa89ac34307d206cc1de89f522473fc41b48b1d224544a65cc8655226a2d7c579834307d220dc89488eca26b2e645af8af31656195489a51398ff20eea89bc34315622aac4d189f10ffe0eea89ac34307d244c46b09129957e2af47f88d2b13e6439c83e8ca1077a1a8c894899112bd44c61a183e912ca25ac4cb91311942232c35186a512be44ce83e82cd197f32fc4ec513186862ac45558ff113e244a41de512f97322fe48568bf5225b2fe45cc8b6115ea227c45087bb0f8218942e58bf717062a863a888991ac634ec6cf8109020e2a844208017007d304e1a183e90d36328455589f119960ef41dd88ed11de0c045648c1315620fa47f8834306d2176c3ff89a298271a6c6508aab199623bc36e86df11da0fa41a189f107760c041de8ab514c62ac47f885f71a561954515910b18262d1c58989651852265c0ad80db06da17ac1019126a20f036c1b64c138bee442c47786df11da0c047f883431486439c83e8369044a036488c8c1295931b7436f91070d3632845588ff10caa0fa45648621166e2dac895cc29132644a61a190e706d2034c0ad510b8b76034c2f54ac98d36328455885f714562ad45318aab19963fc41a183e91de2290c873907d06d22cdc5b5822501a62b22609cb43161e2b26263899b8dba442a263c96b098e30a2190c3b30642304c5c78b4d176a22e48948ba90d66266c47188df1766227c3e18ac8a253437477a8bb29d4303f475051259172238c4708829188143767788baca1b31f4c6cf4c1b815a0e32263c95f098e24fa609c32107660d0c6098bfd17f62bd45b088b918362f742e286b31336238c6428bf907b61b5486c90dc98372ff45cc8b5f16560d0c32a8c1b179e0f748148a5b16220da4891cbf501b2351c5c151098ea220bc5fb4a5b87ba10c41a189d913e2332c1de83bb11da23bc0d983010b021b964a68a5b0dc9306e5b08af51539304e1908c1318362e8460891091716447c60680d916062dbc59d834322460da44ec89e113e2332c4aa9125044a08ac75b86df0dba44a4614844307760c044765129a19e24f4893c5b90b7624fa892c0d90686195488f8c0d22460da44f0898d13b2332c4f8862316de2cec22083bd077623bc47681b306021b5436e85cb112630a44c99125023203f431d8616a24b06cc0ee870d02b616ec6725123a24608bc85e8c02a24703641a1836b13c225544ec8ccb186a0f941f3862316062dbc59d844111de23b436f86dd071a0e2c7ff80ff04ae44864b58c29121a250c4af90cf098d447e31188a0a2132e841a18ef1181a44245eb8431223a2c446a38c02a23b35a488cc5cb112618fc82451099de23484606504993ce2af41c688ef01fa340a60dcc13064244241a1904918362e3488c8bd921eb0f7487a4c1ba0922e8c7788c0f1a422f641a188931a8e18fc4558c051622276461a838b04be306a88dca9714d21dca824d04922332dd45848a9c9ac718f46b15115905e301a884cef522123bc488a51178136027c145511596da2c0454e430585f60c14142510f92d630a44af90cf099a17c2884cef5221e4422263c5b9098e17a2887c6551dea441c88786df0dba10c487f88ed06860f7487a8ef122270d0c59b8b6b2226276461a89f1071a40dc05a83bca2270d0c873836901a62cdc5b590372226279a81bc38d1ffe40dc081511393e60ef486383baa22318f430b510f8caa43fc4778431221144361ed88e2a21715d438950ffa1fe44267788bd4a1ff2afc7f890e7068632e45628957157a27cc21883dd21da11ac1de83bb14860da4140820301a63bfc0ad8b3721fe2652883cef1173d37de45c8df6a20b017c50a84d0a2072b64690c3a511263482880c1af071943fe87b8942a1fb207457c50fb8c76148a87cc46b20de290a87bc5b90e9a268a87ac0d9116643ce4fe8368a1e3163425d8538a1d310c487488eea1df18ec6ca50ed87ba076423650eb81fa095464a50e9957e3fc48738ac512ae2af44f9834308620f74813846b077a0da404089d5815e056c4cb89d5064d439e1a183e721b7036c1b45027958a255c55e89f3157e3fc41a1843107ba0ef41dd836908d602bc0ad82f5204d304e1908ef51826436a872c1c30935438e00c8015008143861b4817b0779437e40285491011436e5f28ba1181a435e2e28ccea0c7138c3004f2b8ea237ee3e48788999f227c45087bb0f861f0430f8627180630246678b8a98270ecc45c8c1316122dd45d18be7181e171435988e311be321417790ad180a37ec79584209827304c5f190c917293e661a1843107ba418a609d0d711721acc47188df05de171453683b321b6437436a8f991c3e19e403280891826311c30050dda1ae22e435988df076623bc21890dd21be42b440e85c50d6629b45b28a9ca1bf17143598a6d16da2a7286ec8b90d66238c46f82ef0b8a29b45aa84211e56321286dc8b90d66238c1ed85c514da0d0c32a8abf20ca3fc48698bd514862db46fd822f1801435e45c86b311c60f6c2e28343173e435c86cd0d3157d435e35985c514da2d2464286d511de10c454e8b92a1a73fc41b488a1019a187c2fe5065958a255c55e89f3157e3fc41a1843107ba4192863c3011abd)))) (q (q (q (ReplayFast.packedGroup 6 0x3f428c4c445088630a26a3c6310882409412f8d95176126760028321176e0ed45d490dd0b8a351c75b86850daa26726a3c3b51752351c5588ed923123ada8c5c8191551462636a8d8b01fa41861a49060a2ff10c48bc4d479d6e351c61850dd800a0c845db83b517522eb45d990dd157a34ac8c4868522fe3c0c5bc517f976617145c7889f0f8645fa8c4cbb3171e23248c3c80b230b45f444f50dd800a0c8486e8bb6a30723bc2218445119a2324389899b07d6153c61d518187760efc1a8815aa2ff2ebc3248c14a1bb2ecc1da8ba921ba3ada8bec7bb0f861f045d79059176143765c786d51d5a423a1dacbad07661a6c86e8bab0db216dc8bb8abf157a34ac4fd8aaf119a199c33283b50fee268a8bbcbab175a1b6475b4d47919a23241f583ed1a8d437686e8bb3088245dc69585cb11260d2431d9048a2f30f8c4595177975a2e3c86e8bb308821a6c5a58b1715be233446483eb07da45dc311917911de2afc56185f71db2298c38a87130a9e257c1a4838d204a044412b90bb0bd545ee5a680150032005c5295179975a2e3c86e8bb322ee188c34d88cd07da0fac464844116962c5c56f86df0dba0d246a388ed157e17dc76c838d204a03fc12b825b098d351e5d686dd0dbe2d2c58b8adf1a8d45de5bc869b1a9634845d34d47906e351a897c80d175d351e61488131281001619080051a8e44ba8bac89f0f761f048a88c0aa25f2e8c8978be7200232845588ff1163a30148ba9079181d45d65f385c3228544be8978bfca2e734ac6504ff38d363fca6a3c0050642351c5cc8b97224711047574d47800a0d0c19083e91a8e2fa4220912313b233a44f88ccb156e0ef447786591941448e220916f22462f7458e907917e945c63428f58a2472fa41a183e90d2232848918ab0a2df2fa41a183e917f242b45fa917122de32848ba89d913e245ca8b7caab1996227c47687bb0f8220b4884916ea2eb0fa41a18369019a290c11183b3155e328440586851142227c30f87bb0bfa221c3c4517399960ef432c88eea2e32fe41a18bdd0d2216dc6508ab11556268c665889f0e7e23b43dd87c1105a45be6cf8bf6a2a3138c6ff4f1da2121e226a3c00506423c7422090e11d5e2bbc5938b5b22da2fbc6a389d919d2332c55b915111dd351e7578b5b164e2bbc8708f1d06860fa41d98b1d17d6351c5c0915511de2afc55e8d2b13e62abc62283bb0b6a1fe44d1516da15a227c5f587bb0f8242245f6502ba08e266c38a896b030240aa2a1d157019e150c30f84e322d7170c2ff45438db2266c3898c29128224fc2a185bd0cc945a60cd81489e3b0d0c1f484411d5e2bbc5938b5b17b61a6c6508aab13e2332c1dd88ed11de358418086df22613abe34586d9194235ac4774df18d3632845558ccb1de237c44774c13835e02d40ad4005982600145f385c517460d0c19083e92286303c7578ab11fe20da458e8c05019a2f9c32391449d5f2f9c5d185c52286303c1f48ca11e3a277c6268be70c8e1a142fd84c5182a36546028eaf181545863a087bf0ee93c76342834306d2033478e514397ce0d0c1f490ad180a45848568c0522862f9a899c7f9141900166098655064200145cc84411abf2d7c5798b2b06860fa48998ab115563fc44f88ccb06d20ef447688ef1ac205ec05788370366357a899c34307d2328446585552266458c0bf8189077a459e1b491659fe227d28b1c6a7129629528aecbdd06860fa48568bf522ba45865588ff106d22284066915f8c3e45128aecbdd215a2fd48a1cca10d0a44fa002cc130caa0c842208005172a171456d8b4706860fa4870914311de2afc55e8ff11a5627cc5218ca107760b24101869f22b7258c4da91599cd208d28a1d0e116262d1c1a183e90dbe1b748a18ab115563fc44f88ccb06d20ef41dd88ed015e431a8a1c6d519421a1438588a1173e26764498631216a17ec2818f4292fb005c5324005a2b2171432a834307d243846998c4515622aac7f889f1199632e41b48b1d077a0eec47688ef015e1b7c0ad899512fa037c41787ff13462674002915516c62d9c3e590b4988b3284342834307d2224c3188f592092033462250e186860fa48704d338caa0d0c1f48d3315622aac7f889f1199632e41b483bd077623b447780af0dbe056c4ca897d01be1ffc4d1899d000a45547818b6a9a6719541a183e919421a1434f91431a6623bc55f8abd1fe23b644f98cb9077a440489a4d339942456c3858d32a2b73284385915111422cda8accaa122330d0c1f4911921c340145588aab1fe227c4870511996ae2bac32a834307d244644778abf157a3fc476c8d2b13e60e3465083bd035e1a7c89a511996462d5c5758655068645448aa8d2b22322dfa8abd0051b5e3fe28aac6dd0dbe0d0c1f4915115622aac7f889f119960da41de83bb11da454e06790c6a2a31b7436f834307d23284465869f22662504614883711da2afc55e8ff113e644d41de5133868644ca8a7d04b01bd2a865768b5917c642b45ef88a1113e189c3dd87c116fe172c5508be0a29b2ad45318714a2970ce44375149906a25aa02ac027004a015408d514789c61e3a8a2c4e30bfd450e5b58b57215a17145b1913fa27e22828a0c0cd20c544fe30f8c14a27b290c83e913b844a30e289ac34320fa0da44a580af132e056a609c32118262ff45d1912f8d36) (ReplayFast.packedGroup 6 0x3112813cd2b20913fae013802906d915ee6c58f59017a15ea76fcfeb0bf934ce55f8abd1fe234ac1b48ca1019a45c2697c2db068600146998ba1168e2c4c4948b9308620f746978b951dbe1b5436c86dd172e224c2e583b516ee18fc30b80fd20920e346b489f31e8a439c8638ac511d93b7e4948b9307ba10c45898adb168e0d0c4778abd13e627ec1dd8edf216e2e5a76fcb9316262d1c32a8ede9f3305140a3819703f53b7e1a183dd086223bc55e89f307762b144ab8abf1fe2290c87682c921d134be16d8d3317420ecc76f86d50db22e5c2e288b90d6634ba76fc5d51a66001416d8ba112522e4c2188b1315b623bc55f8abd158a3fc44ab8d57204e2e5c1a183dd086227cc1de815702a60eec76f8369040e3e62813cac512ae355c5bb864b06860f742188abd13e60ef40a585c511721acc340867d18d217ea699c2db06860014699892516762dbc5f2893317ae10c41ee83b51716435436c86df0dba2fc488e85cb112618fc8739027186241244f990c6a1ab10c41ee88ef157e2b147f88ed912ae43e2864c3a521232244848509f8fae367a848c6531ecd37c631d8c2c9a670d0c2ea8df11a662cec5818bf10db241ac5eb843107ba23bc55f8abd158a3fc44f9895714860da41de8d57044a054c0ab8f98a0d70b6c4998004a057273452e4f9981be25e484e893a9e4310c44774df185b600142208d331be22afc76c8f20962b224458a4f2186860e341c580fd04be32d46044df196de2cec2e285d5068623bc6b086d50dbe224c3188d8b01fa37c45c5838d2092447461a89f3140a3e644998bd69be323bc36f8d6111da2dbc59d8655068624cc5eb83dd1aae466c5048a071fe227cc6a3836922a60eea699c2db124a0012697c6310cf2387c2fe85fb2322465a564cfa30d012a868cb8f58933b191c60a457b8c6217147ac85fb232e03d4259867b00de34ba2a1d1a10cf10b6e00282db118a24e45508bf907d20d0c2a1844117c637c434d8ca1155627c466583bd077623b456488ee8a872dac59b8aff17f22e7c23283e9068626745f790230db23abc650844508862ac45558ab51fe227346658a6319260da483e8b1d11d608940668c010a8640ac30f91450b6a2a5c3328667095e15ec0ab893f2311150e066854295430b6c5508b99215a2fd47908d33225a2f72790c44122dd34ce2ea85c522b92b261808ac8955f20bc5ce4aa185b60fa47788d33157e2af47f88d2b1926227c46582230ed61eec4058aa1172a451c5cd4aa185b634cc55e8d2b19423bc45578aa11fe52abe16d8d33157a34ac650868b155d34ce16d8d331de22e5422088ed11de1b54450889f0e163ab46508b9d15621e5c8354d3385b63bc469984411d5e2a845ed4d3385b63adc36c8aafa2da267622090e10baa110469942db800a267455f8ff105b62fec5cc8bf9113e1eec3e187c117ea2fdc3a8881d125a427a190c5b719590b6e190899d155e2f8c5b58b3715fe2e7c55e89fb157e3fc41a190e71e4245dc5f785b70d0e283433282db0ccd3c864ce8321000a2abc5f18b9f181a195449690fe955f2abc7788be4955f2abc667c8a10c424322190c3b306421b5436c8ccf181a42445f74ccf86421b646678ba121ae2fc2667cf0306421b6436a83b3199e2ddc8ca8b96864326741908f20a1431f243a890d4a1131a348d250818e863002834ccb30f35355e218898187ba22ca190c32113022e8444f87bb0f861f046019089181126064ce83211e0617540028ccf172e2b144ab8abd13e62afc7f88343125a2e4c21883dd1c760ef41dd846b06d20b3c0a9815705ea0c9c06f898113ad333e4ce8abf158a255c7f88005113e1f046678441125a42045e94ccf9db20d0c2208d5707190c862e283211742333c6064321800a26741908f21973e2afc76c8343088241a41c68c071aaf03f465a43218caa17541909065125a2e4a190cabf1e0617143598a6d117219542ea834311424194869889f0c3e0f6c2fe88e5064203bc7908db0933b26746ab8bfb17322fe48c386d52141469e3a68a0ca30f461c00251a582a6199a6abcd571d6d468e4178c08a3430724340519f92ca26a28cecc470d01153638c854d0e29465e0c880bf01e9355e4ce8d57232e30328cdc34307ba22cc1de919993e6281a8cac6332329465e36a86d917de0ecc848c62f2329355e36a899d1142355c5d08ead2121355e30f86d90daa0ecc6ab9195172d355e36a889f0f82355c1d991958b8a22e435985fb0bfa387c33c9193832202fc0b89029896a156c8145191896a156c07780e502e240a604985389fef0d0c7fb499d933a40a45fd518791de10c48c350c786860da41de83bb01a606cc8635187925a2f3a4cec99d1d6e45de36c8bdb223f3bc45f74ff787ce3fda889d0cf185143d62aa8940a1bb22845f14d639132358a723c70b114126760028eb7133a2e7c557cef1172926764ce8aaf1e062f8a557d11f181a1104557499d933a2f948648be2933b1b7436f86551de230342208c3122260f744ce4393806e00e41c94d4786860f9c7234aaf876a26764968bd4876b0d0c87a4321971624b45be4005864200145db8b8f076a2ea44ce8aaf1a8e45da557c3b517522e3c1d98bb322ee2af46959187155d26760028321176e0ed45d48b8f21ba26746a3cabf1db2351a8c7c3eb11960b341dd518d9072)) (q (ReplayFast.packedGroup 6 0x221443f833f1116004c008800f074e0e8c57483f306d23fc4558920f0d0a1a4434d8a3715ea1b9c33e91c91291487e498921d8fd2486a596cb2d06d1486e32688aa9ae724d43268d72a4330e7c56c5217829205140df81faa42b114448e8908a427036c908c4cd099630e2907c0130022003c6a58a3906a638ac529520d952e2aaa905c58f0d0148263298140a40f071c22d5205911618c47b85203838607ea900c81907ea234a8ffc62d1c1d25be118896ea3fb03c41bd51fb80de01b441551f98fd2148a8fbc41d083e01ca645c8e111be107420f8c8a9b87238446f87890342370a8fac42b23da0e328f9c5b70d0e24f28f8cab1119547be2d98520a3db28344f351eb832a0f5a8f4cbd908562f228f3c87910fe0f4c1ec82e1084d47961e982e107b1478e17e8207056d402679183d7062640228f0c2470f11477e1f9822f23bb0f2c7f8877323b721cc1b351d9838607da267c545099d3fa64428fe8a3af45b43b851d596c2005c00a8a808e8b1d141a289a2986f08a461b51d387f2206446551d18e8a0d145064e0b9c16184a8e7c3e90d2247361b48ce30bd5472e1cb89daa393071408651c78afa47160dc8c28a387033c1a383689a9b17f42ff81a11a99321e80c8c86a3831f9c8dfc04b0a3d46f626f8f1ca377005c00c803ea37307d40a451b78dc236f28dac02f0066180a6edc5ab1bb546ce1998595109546c61b58cd522c146be3e98864a35b139479c51ab8dc223aa8d4c5b10e7946962db8666a34302f407a519f8b661cca8cdc33910d54656441892b11c546461b485e5114108161028234a30f1d244d1518595562734332517d935e2ada8bbc15702a6037a8bac955135533be6778a04a2e3171435485fc99632244658516f8d86238a855d0ab141945b662689a09a8b08bc1434d0d904e351238ec71d1a19459e017803315da1af4301471d814a02a438e873ca2bb1af4707c5c30bf902ee2db834301a6055c05d4d0d814a02a439d4af19c1e003c57886ad0b96457468681ed02e10a2e145828705ee0ca28aec6ad0dce1cda8abc05f14694556336866502ae054c3478c38a20f0d0c1f39106a2a7220c2fe514d8d1e17a28a1cead17a544c62e18c149f072c445f54c2d8c6a30b2586c005161a2edc5d68f832262453436a86d91756224c2e58933174e10c48a1863b11da184c27b90e8a29b24cc5d38431175a450c4774f6791223d9a8a1c933174e2af46958d4b0d162eac34d8ba90b8a1a141f1899d1cd22eba89bc6a1226b0fb44665131961a0014898889f176544c65d98bad171e44c4427917d223944c65c78bb30f822ec43e18baf0ea21eec6cf43eb87d6232a7c1cb0d000a2ed44928f829d4b1a14752512d86a20ef2895d0eb071944a60f084709f072c345d98bad176a3e0c88ecef11751446615a83c2a1ff1d2c12c879c9f072c345d98b8f1f0642b45d750e9905e2ec27c1cb0d171e00145d98feb11b24612667c43111652c3600282db161a333a789cf130e2d2c365d190e9181e2c346028b1d19d224cc55b8f82961b2e8c8748c0f17fa2c346748ab719421a14800869b17ce41be2e2899c961b2e8c8748c0f07d22ff41a18c9320de2f9c34d8e2919422e345588ab71db2255c71083a5161a2f62837c3e906860da40668c9304462e8c8748ddf181d2c36586842b20dd43e68a68ca09bbf191c3f184e31bbe1e2a874cbfd215a3bc46028be721d232845588ff11926088c8ba50e997fa3bc45f390010b8a450a667c2db000a30444928ccea1c3131489450d792ba258a82cc1e101bd333e16d8c1117462ff46079059199d43562db85e8a18f052c1e050b78e9a250a82cc2db1746303c60890ad180a207444f87bb0f8241646054feb89c63c762e1862f0bf534ce056810298a7088c6294a5b8b8a1acc2fe4659887e30a21c9c62f0bf90b6e1a1800505b60e4c5958af316be2e644928bfb07d224cc5e784310cb22f7469988ef1ac223b441b8feb14b62ac45558ab71fe227c44ab90e7077a11b40d98d5fa33e079252dc43115e62d7c69988ed07d22cac65088cb0d22202c52d8b1119262fd411187dd1e3934ce1f48343157e2af45628ff11a5627cc4ab90e719420ef423686910d46069c89a465988620fa41a185d51a66170c6af86310cb232845588ff116220da45fa9065819a4512699c43107d20d0c69988ee9fd70fa41a18e2913b233a44f88ab7077a32840d98691226119661a186850cb23d641de80cd22cd34be7f883688e1b194c6b34393868634bc1f48393168e2c4c3868b950d3632845588aab1fe227c466584411d5e0ef41dd88ef1ac223b40d9830122551c361c98d2f07d20b6c1a1800508823abc4998b931fd623bc36a8d8b01fa0e347ab8c350e1a28142364feb92662e4c2ea9064988b34ac4f343939a5e0fa416d8343000a31142208eaf126642dc34d8ca115622aac55b8ed913e2332c4ab83bd11de358447681b307263fac04f8b0d16a53fae1a18aab13e20eec18083bd15623fc47f589651852265c89b85bb224e056c1129106a16f3abc88c8bdaa0d736bc650503f9b5e0da2622cd2f07d20b6c1a185d520d642dc36c86df0882170c86390e1188a2ac45558ff113e20da481f83bca18f31141a191570db20fa45588ab71fe2255c7f5917916a62c7c8aa50b78baa110475788ef157a41946958bcd0b8a) (ReplayFast.packedGroup 6 0x1a4457a8a370c6e252256ecc9115ba0e8c3f5920499231d0406c8033005a08bc3df8c9109d21fa431d851ea083004c008800f2082488651d90ad15f2227c01980310f761f0493450fd917643f447051b9925a23820dbc449071a06dc4775167815e0562598c44902020e32536c0130022003c57a8a6d166143e6019802d0b6618d42915041806600b400880310676410457a87ed0b660a8c7d3851d06321eac13a50419142189c56c87ed21f13ea64d5887712aa33a42f6836b0eda228a0d7c5c50c0100160d780051f522b640098011001e299454990411de22bd40fa892f005e00b431c8141006600b42d992330a35440e019802d0f7648b287cc3a124094106008800f00260084450861f15e13eee00780130022008432291669f53004c008800f14ca2a4c7d480211e062bd431691669f53003c00880131d962992578c5c31ee1001631d8011001e004c0d78a9324aa24a423a8b0915e22b9444988af07460012578cae508820d2457886370022003c00989291eaa28344f3838d071603f412a8893115e0e8c51d8c9504be29327aac9290e861d1c57c8cb115f9304e1d28c1295e3122449480130022003c2db8a370c6e1b9c57844898026004400780210c86459a0d7cae508ea12240d78ae11eaa494c5804f5588ea06bc57088a1164a00cc01780130022003c018889f0f760df47aa8395110e28ec3c587c315f13d5630f8b25005e004c008800f00620df47b8839724ae2bb20d7cb0908820d245698acb00260044011800f07d23d5453288a1035e0da44ec8ff1199630d44f88ab111da3adc6b0838d1ffe0ef48c78ca1119606dc4b5855502fe257a0d7c3e908820d245698acb1f52328470d8ab115563b6466589f1071a35841de80ad022606bc81b4fa98c3e004c008800f0d0a17948da80209eab1fa46934ec78fd222d2609c02f005a46e2244c47516122b94220834915a62b2c0098011001e2bd42448a531d5e0fa451b8a6d1942386c5588aab1fe23b6466589f11ffa35841de83bb060230a44c98369071a05ec6094a6d80260044007869b14da17140104489964a00bc0098011001e00c4929837d14ca0e5c7818a4e88eb11d4763848891eb12942984489924223d42448897120d12260098011001e23d423a84891eaa299444188bd0de22bd47dd8ef115d93d56007801100261b540348067111e24749298fa9120e294c5728425110622f41a086f1001e004c0088a3724a6294c5498af51f762cc45769041239e2b641d2849903a643e2244c8f508ea245c45b8897244111d647a80130022003c49084751eaa2a4a23ac89709122bd4462892113fe242c2288ae50022003c009847514a6019c0358905117a28dc8818a6524b22b640fa9242a4b30d0492e8aed0c4a473e2db9264a207231431b8067006600bc03585ff115e1b4423e87368913248424489ff90fa220c48244898e122314490890b08a22b94008800f002611d4529834109122c044478905117a28dc7dd8aed13fe4106311910293ff16dc8e780d920822b62244c0130022003c77880211cc63dc223acb25005e00c41be837f091211d448543fd929627fc1fe4489964a00bc018837d09120dfa47acc8f11ea4962934cdff15f9499e3248140a4b700cc01887bb0f7a1e2c57c524f8dee242247ad24f002600440078883116e22fc47a88bd15262b9451b834924b62bd47dd8aed1de22c04881862324a6294c932c0d9239d494e592802f0062494a931cebb06fd49867788a64a4b7323c0f6925aa487490c36886451ee1496e45e88b711fe23d4033806b24b61b4492fc6350e6d496e441925ca49f004c008800f0b6a496c45b88bd249e28da92ec62d1ee1496e6479259912e1c1422a89211211495e3128a4ea49f16dc010924f1ee14956592802f0062105c1bf525387320df2928c40107a1493e3168fbaa49b225c484524b8fce1e2a876c42f21d949262228ffa830711c40c1846aa48f24547a9524595f243f43c652438c9e1cda920c6eb121148fe0698368a47b08c41f78366a46b2994450889f0f7616cc91a523b888e3ffc4764a6d8026004400786850d3629b40105239907a436291bc1d301fa00bc016861f022a050456c522f886e0e2a592c0130022003c5928a65111600cc017889f245e1eec30f92350bfe2bb431085b315e948d6019802d0c3e148a3b1cd2b0ec62322919c60f0e751d8e66f8a0d0ec617a2918c36b0ede17c2917c0130022003c592901aa40b00b40189204a45b16cc291522b89ee2bf2914c6f518c5489e017802d03d6072c09f4f6d805e00b40a4814503a603f47b6520586760aa2647c8451086025a592cc8f15c20d4c9028b251dea01a403389251266108a912d0bb136208ca902c63b2409488e3d7920f8f6a21041375205a40a229c77a520590fe22ac498920515da21fc4558c8f15c20d4c572839915d210ac0098011001e0cfc4458af5124a24645498b090d364124695920e991f004c008800f191e2a4c4929222a36308bc8d8522390fe1fa468d4c8f8fd2323a705c88510fe222c3788e0aa443241c763c7050e06114c04b4c8f91123b1c57c920515da21fc19f8033005a004c008800f0c76147c45884e909ee29343a0922101b22b641d383a514762ba411787bf07e6097c6478366a4431d040098011001e488451d822f0f7e3242910d20515da))) (q (q (ReplayFast.packedGroup 6 0x24946ca472995ea003c0098011095e28dc4a488971c4a2c22257c5b70d2217aa105c02d15c22c9401780130022003c018837d073a28ec12f8afd016b24c46ca409787de41ea035c3ef06ce0b3c23540698d363282016c06b15b218f4002806b15b2025c394810901222ba4033802f005a004c008800f0282074c90181c1037a3f3405a8e4500d228e205ac72900d62b64084802d005e05040e08067000a025c9018f6d1f9a02d4584890915e22bb457a800f0026004430b85cb146e1a1c0de8091140e34ac0348ae519422a4c488926080d32c9403480111d6102d6002806b15b2025c394810915e22bb457a800f00260044033802d005e05049018f6d0c2e172c51b86870b6a074c0d2834115d22b2c01184370db2354455f8abd158a3fc476c89a313f6255c86d838d0716082c33291a51c8a12bc05a903b02b13db60358ad9012e2bc45768af500260044007889324c13d56319916a8e5301ac56c80130022003c3948af100413a8634d8e2a9cff1f543d8472980d639fc0078011002600145748729161210dc04b8af500ce07ec0358ad9068200bc016814101fa0e3476c8abf11de23b436a86d9146e172c9308b091126184c417922a9cff2b640098011001e187c31f901a95e318cc5784e7792c626d411a4c8f922624224a7c57d0f351ca604b8af5002600440078f8114ca228430f862107132bc4010412986822ac455b8ff11db2255c1b38e7f0711025e034806706be001404b84270e522c2444b86f1025200145748b2500d2004c008800f085210ac51c88bf202a0f42094c341000a2ba400780110026025c54983f300d62b6431c8f6d0e522c24378894f01fa04a41c68f5713ce1a146b491b50e6e2bb448d919114c9253e44b83f30c7200bc01680130022003c0a08d431292074c5768a3708da1a44457c94f140d1ca60028ae9001e0044009809715260fcc0358ad90c720d045698acb005e00b421b8729071a03f40a081d308da28245028ff119960da44768d61036e02b481b472987e62b4c565802313ce3b646958d6914122afc6178e2b06ce43e423688ef11da358416b8555030a0bec0d68c3a812f01ac56c863906820014574802f005a025c5848437115e1b5464787291aa23a840a04c8f991e025c58488af0daa0014574843700d62b6431c8341005e00b46a88abf158a3b644ab838d01fa05040e98721221a11b2647c0971612003c0098011115e1b9c51b806b15b23eec2db86d5000a2ba421b863906822b4c5658023110621e445d8ae507ba41246b489f313f642745068a4307761d3c164880122a922be0028ae900d62b647dd800f0026004431c8341115e220445d88b91f9a2b9451b80fd0b6e3d548fa48af9256003c0098011115e21ec449889914ca293492d889e915f00145748097161210dc0358ad9001e004c00886390682323c07e838d13d629e4902861309d213dc5269235164a004c008800f115e0e9c455888d14761eec39f8e76a40b0d0404b8b09000a2ba421b8c8f01fa0e344f388870b6a28347aac743006600c49224c8f80d62b6431c802f005a0514002806b15b218e41af8ef51eaa0eaa56ac31b08c1025e0358ad90c72225c3788915116e3d4c484831b191e2b540948109012e1cea56ac63915aa00bc01681410c3607ac6384c8f80d62b649138c8e94a700145748b2500ce004c008800f085210ac484890714721bd437b86eb14a544ee1f9843706822afc5628ff11db2255c1b3838b21fb09e487cc3f308d508ae115913aa1b70fc486d504191762392722c42b1c8940567ca890e9eab00cc01687ed24593a7e3ec88b09cdb132c4a14e2595a62b2c0f3c8ef1ac21b92035c00f0022004c0358a6503ce3b2c57641e783ce2bd43168af09c0703f46a140978b16025a0f3c0130022003c0358f0314c901ae1a0800515d2004c008800f03ce2bd40358a9308ea380c010447587e6036434d84749c0701ac0f390f880d718ec4928893000a043c0354a53a02a025c18a83d88ef3074c39b4489886e41220f3c6371126043c49881e688eb0da47f88ab11c55079e002806b86be22bc45587ef075100160098011001e00c400290411602379c529834103ce2a4c203892900d6122474f8475146e293c2db80d9112618dc4578f5507462a5c51d89d906d608bc87e406b800a003c008801303ce2a4c20388bb20822c0449488e31c0600c46f38a53006600bc31d8d21149e45ac4058341164a019c009801100d6003c57686cb01b2224c2e588af115622341d187bb0ef21cfc51d8af9045e38941b541e78022003c00990411602079c01088c51cda43e63238ec780ce00cc017806b0bfe46d42e286ce9cdb00cc0178643126a17fc648c87d1b01079e8208b0103ce004c0078011070e293c3118af50fd243e2609c11b1cda0e3a56ec78b13c321ec45541e78062410458081e715f200cc01688930fc618ec3c7852310be22aa0f3d0411602079c1c38ad888eb19446094387874a194c12dc9331d8d079e008800f002600c400290411602379c52984751612119456e8afd1122481451d880d06820364117836b13b230d45988ff1156227844c68ccb15a62b2c0118c9123a62cb4464825b07f61a6c351894b128226a461481e7070e3582902c3a30fb24812919c64d116932460098011001e27647f88c3515620e3c46480fd0d36) (ReplayFast.packedGroup 6 0x2d8448c8b75124a2dc4499888706ba4a045ac85fd251a31b44069288a51b01943ae87e924fa246449280a9014e021c031808910564a2e4258868a5132dc45aa8087010a022407280eb168a45ec0f083f3185e10dc943c02f08d94a0605480a300ca1754940928323f14a160f08ebca50712e427352818ea249f405480a70146021c04489190fba212c434877f23f149fe0b78680a4fb21ec6c0527b8c6e1c723dbc87b0f6d49e607885fca4ef0cec4335275881a49ce1a983d0a4e3007407b526fa3320eea932c37d06f20674932526d86a60de4935c409081601ca934c3550eaa0df41bc87890f1606742b4926585de01ca931c7d919b1498643c887f07a60f640d082e100e549761ce839f0099496e026851ca4b3469492bc9ad1585494e2e19252a4ab1d543c652538c6217ea922c56b034201ca852c5bd2149490e44c84f7196a43643db8e07020e1d640205237907e1bbc2cc5235a45622ec3618f911b6248b620788e0a07b19b433281b102fe40f2915c8bb11c6237c2088db0a44f0f2c7f891db0ee948862d986410e6548663ea826b0f61482e22a8908a40b114c4834d73912635ca8fbcead196a073408651c5925a46ee19d886ea36b26bc545519fa33e391c466519f956e255c450870f08d93dc61aa83571ee146464768d6104120bec6144f7d97ae3df45e3516b8b6624dc39e512581d603cc0b9510d8b8a482c70f510386820e2a871c1df0d3a1c52720c37d01863e2a645ce410bf500160028c8a990f0014643507b800a47da835c005237534360028d0c9b8700146e14d4d800a3532642c005190940ee00291249bef00146fb501b800a438a7f3c0051fcd0236002808c81170014045403f800a00fa047c005011d010600280409f6f00147db4043800a010a590c005164112f600284bc9b2700146c94f93800a3e4a1c2c00507093e460028f909f1700147c54e1d800a3872704c0051c1136c60028db09a6b001469a4aa3800a2a8a673c00519cd2a760028a9c988300146204c81800a3202039c00500e5405641688029f7706840ca83d49ee3001443f888b0c623eda7b6c19302e13b1e35e8eb19256237a647c8b7191d3a4e20b847d0336065c4718e25910a0dea648ce9711c2323e45d8462986f066c0fc4b25832a05ca2b9c57323892c261bd837f073a0932580c8990f712bf648a8e9291a70fcc4694af9899a132c61b4aa999122aa457c430584ba0c143ce422d845a2be61138c3895eb08a41a2836a95db19346ca4ae98c9a096a570c6f11d592b768358c9295b3244c4834ad390320fd44654acb924e486a536c3ef04620dba529c325045a0a12527c82f1e7d28ee1a18aa6947312644318494946f0c7c43447298b56219208cc1e102310e2634d847510ea24f217bc43b1875082e45b8c8e841306ac0d688ee80cf164429c4033921e21544844031919600be6958a0680470c0c011402d841208041b3402385ee11aa009c34d0b762832008c71b0ae6167a007c0ad187100160098011001e008c5328e630009008e31d8005801e0044009802d15c2008c1a48a3904162a4c0028ae9164a00bc0188033161210dc0338af506fa0dfc53683db119a2adc4ab8ad908da2c040f0921880cf00b45708b25005e00c41bf83db000a2ba40198b09086e003c008801300460d2451c820b1526019c4668aab156e332c4ab8ad911de11b458086d503a624c467f4067805a2b8400780110026008c1a48a3904162a4c34291b515da1a4451b8ad9160224c4373919e8067003c0088013005a2b8401183491472082c549800500ce00cc34291b515da1a6c3488af5146e1bac71288bf111e246c6c889090e6e11640fb420b964a00bc0188111881a0dfa019c0130022003c1c4802d15c22c94017803114a6498c57a802d15c200145748b25005e004c008800f00622ac45558ab70bee3b64665895715b22c04447891b00660df41bf8d9104160e741ed8a4f072228ec236846b01fa040491b811106461ca2529c00f002600440118349147222fc0168ae1000a2ba4592802f0062294c55a8ab714c6255c56c8b01111e0df41bf839f07b6293c0f0862308da1c542148aca94a700b45708b25005e00c49314023805a2b840028ae9164a00bc0098011001e00c4011842b1472294c1bf83db081a2a4c53688cd14a600b4570800f002600440028ae9004610ac51c8b25005e00c41bf840d1d8e2bb45498a6d15ea0df421b8b09117e10a455a8a6315b22c04447839f149e0784311871515971b5448c890894a700145748023086e2c2448f80130022003c011800515d210ac51c8437161222fc21490068067003c0098011000a2ba42158a39086e2c2445f888f1236294a011c02d15c200145748b25005e004c008800f00622bf44f389eb1db229ac66f8a7914122b64580837d06fe0e741cf83db1476293c236846b06460c940ea81e103b62bd4105893122063654526803315f21d040118c910041008e5698acb00461e7c3ce857f1852250426691610ee2089c2aa91270bd2045c2f74033806600c43ee8adc992332447b84afd802600440078afd1c4b299456cc02d15c22c9401780130022003c018837d1c4a2b641cd92209c4b004c008800f1d960e2257ec38b04aa0e3407e802d15c22c9401780130022003c018837d073a28ec12f8c9515f92bc634888cc95cb)) (q (ReplayFast.packedGroup 6 0x35d621b8d749c9b01945b287e5014e028c7264e5f8e3a2d8472f8f0316893c6636e8dbc9cbf4b3c72f806516ca3d8411d8a030b92039478c83a121a62d5278cc06516ca4b3c72f8f610476280c0728f189ec3397c0328b65014e028c925928b00ca2d9409d8f60a497397c78c83a116aa170c869c089010e0214925917b06820fcc9668ab106ba434a966c06516ca4b348314f19814a028c78c52d381e24b461cd837ca49701945b284e300ca2d9472f82470efe492a967c06516ca13741ae8f1ca59b1a144644e4d848e3932964c3e911954a2644a88bf1119397e0328b6516924a243dd92c916d213dc72f52cb886e440a964c06516ca1f04963c84d16d94b0e5a888c116b94a269619288a58b1f343d852c380ca21345b24cf184aa33c26c1c3a71b054ac66268ab31c5901969588064a58308441264e59881a2392032d28916da01945ba875d1cb14afe38e8b610c3e18841ae8b5901e2383a95ec0f106fd331e2e58cc6a3bf0fcc8ef91f0a577006c07c4e8588563a1295cc39b0c9203c461f52b78e3a2d840f0835316a20f8c215928711950be6236847305f20c9a95ac451120d4ace3138cf4a56301947c08b74a55f1fa47c652ad8b9e173450152ab803e139a954c341071d4a861a08ab11db20e3a788c895107a3762748c82f1861322e41d88ed0606314a032d2a116da1c745b08f03168a227c78892a116da01945aa875d00c61eec3e18b490742322c7484f11a5422db40328b5525522d64450871d16c20294051861f0c4e3c42954d2a116da4a9e38e8ef116c14a964ec8366a547007407a52a180ca2d5494fc9331de94a7678d88eca5370b4c16c8472a52f15542a7871a9e8f1b547564efb85a20c9a727cd2b1c9d322e7a3825098a71d043ce406598a62d240328b4d16d23ba48568b6c969b10dc3a087bf04be29dc3ce4065905e2da4032882d1df62db462990ad169101965b8880d00ca2dc46298b49086e021c474808508ca118438e8b6101123d8c6458b5d169a1d0c94b88ed157a34ac54288cb100a0f6c1f182ab16a249ce4609272a52f23a438e80a9014e20b4417886910d62da43e8893880cb1d74031806510553c36191896a991708bc1a083f31e1a30ba629c75d0152029c031806518a620b46458b6d0fd621b4434892510553d8e3458d711c853d1e05380a30552083c1534eed85520a9c10782509917314c4168c8a9c871b646a84c8b8efe227c3de90d916d1314e05480a318a62db444f88a10f761ef430f8eec98a710dc47687eb086e029c0518087157e314c5a6839d05520a9c11c8ee904e9314e76c8ff106ba029c05183412206322c12a8b590546314c7ac4c8b9db23fc405380a30682440c12a82a3054e088c1d38ee516891c766458f630e3a2d647a384f71c853d1e38e8b590c8202a40518f070a41315e4058c569d930fcc60bc34106d11c76764864f182e2d5449b871c982f3b243278c169ce70fdc636c6a51199305e94b8b75015202941ae87350daa35447398b711d924a5c5ba929b16da0294054835d0e6a0214043808918da2d7434885b7253a2af46958c17113e38ac5b487c11e8d4a7636a80a9014a028c0a48147019a183c6a88abf0a3617dc26285eea5373b2432889310e394a6605280a300c205240a380bd01f1305e76480a9014618e444f87bb182d4a5e48f8ec90c9e1c723b1c7cb115913463b184d0a52b174c0b788c10cf94a46120837ea4f710e441d88ec9d933b245b6893124f54a061f188ca9d670fd42354e739256322e31a871c98db02a405286e70e691dfe3bf8b6900ca322c75992830152028c27b87d30a391dfe6458b6518da2db43de8e730efe2dc49408b6112561c727c5c37d017a3e2a940cc6d16da3acc5ac8c8b16ca1ef477f4f0b83ae1c52784c2d308d53ace7598c8b16ca31b45b6862f0152028c29084f71e153ace6368f089cbf02a405184e30a39322e3a8877f16e21f7c05480a7010e022440e886910de244c425477f86ba1dfa3d3c16f07ad1dfe6368b6d110e02a4052877f1cbe1cd45b087a70c422d6460a8ead1e162d923d3ce5f18da2db44628eb316b24a445b28c8b0f7a2da494087a6a523221c60a4eb3a522397c3bf888710f63acc3a98755140602f430b4eb398da2db472f80650baa4a0c759889ca52720343b952918efe02940548e5f0e6a2d8444385fd16b231b4946cef116d9397e30f8e5ea5171f9c1544e5f98da3a6a07dc13b01f5322e6368e528eff31b45b6806519164a2c30f877f16ca4a3445187c3169218bc9418e5ea51b31b45b68c8b2516187c3bf8b6519ea2da23bfcc6d16da02a4053808701121d44425889d0f761dfc434528b991602a4053808701124a345b287510fbe1dfc945528d918a018c032875d10561e9c6369289913e2db23d3cc6d16da02a405380a30f761ef443485210f4e2da2645c8c500c60194645882b0eff02a405187df0efe14743028522a503018c03287511055322e94692810f76221c9448b612522322c5ac528998da2db47319288a52331b477f8b6ca2af455c2cf528f945e167a946c6f116c2021404380890df62d7434584c525021eec3bd8b65101a27bc7c25289923e1c72940c0a9014e21a447c886ea4fb1a444644c6d8c76221c1ae928116b217ec93e80a9014e021c044891918da2d943a8877b0efe4a2a636d27d1262) (ReplayFast.packedGroup 6 0x242463f89049daf2e9c5bc8ba51d3710ac8bc4e8d80c200548354e7b9fe62f743488be88a131414284856c9ce3157429c4e5393c61a0c33c81950ace1b4a726c1090c2d28fe31181e1147e24f208cc0d9023137060fd81fd032e370271bc19d084d37860308017003200545494da38a3e14842b084e69b330c341534c7f839631c25bac04b05512dc602582a692df0c64032c06100c90b6e1af82da8f6f20444b744bd90f612f23d9c061032201ca366c7b70f651b26364806f0d992db62db9154845b00a41164af980522be25b2c02921850b6e47482da96c300e483f4b598686473a5aacafb21652d1640f91ac96431d1c74644bd910e12f2526c7bf2315263e44b8da291f7210490c484d8076471a3bfc7591fa91c7645f8f768b0f22ec93a44cf8c5a45721aec4a5099d04a606291c88183147c2c38522814f018400b801500322932044cde101110266030884718fe021c3da408980c2005400c80171641021e0308d9880cb005c80d406180ca2d943ef806116da398c030806516ca3d440948b6c80c301845b880651e962d92042c98f148d01860538089010e021404c917b00ca2d9438e8b610efe01841f9880b01821e245ac82230d3636e477c40a78112021c042809922f601945b2835d16da21345ac87e316aa1c745b0877f11f60e945a283410c4603640538b7100c21a6c40587890f0e088c26290b91dc9262e2038e7091f70d745b680651c422d921aed2a706ba2d62060c06516ca1dfc6db40a79e1e029c5aa40a99ad2290a053c0a9014e262c496886e813301945b2809916aa030447d4b6986920e3a1aec35d00ca3fac5b24b51869240b204cced701323a6a5a4c7470f3d02667748b691dae39345a48099157e38dc76c85f700ca2d943bf8b51098a262c3c34b5180ca2d944268b590e3a2d8412f898b1e962d445b889190d362dd42f48875245d38de0328b650f761f8c7294099813223ee5b68ed71141028e41788f0813301945b287e30e3a2d843bf80a90146021c0428089112618ec455852309ae23ec04c8e5f12223baa04cc06516ca1f8c05480a30c76148c26b88fb098a224c4268b591dae1dfc0538b7100c2202c3c48241255a223473d8a07013238dc5ba4ed780ca2d9438e8b611dae2db44268b590c462d141cf8e209daf1c745b08627257e2d12745c83d215139ee38e8b610d36021c042808919be34ac2f48d4b0b6e4b0a72fc8b91f61396e1f98ef8997b0d644464b5d83b2396a5a8c06516ca02a40538f489617225c2e1888c95a3006c07a498b80ca2d94405881d00c22dc22b9c01d02e1152e45b8cbc814b18f4291406180c202940328b651dae2db4060c3991c41018672f8b590e3a2d84946806516ca02944628e5f0e3a2d845ac869b01822d5473d8ab10bee2aac6658ab514c62adc4ab889300c20904695877f010e021404492ad111a02645ba8e43086e2d744608b5106920f8c6678e8b2091026638e8b6100ca2d9445f8b51085645e45a287dd00c718fc7c640619c9a2d245aa8b590e3a2d843bf8b0b0132018c0308ad113160f6c2118f27111a16d47b0837d073e2d1431181e11cba17ac2f4871b0e2a11b4191832501ae152c4a085729ec301945b2806106e6030c38680f69e4f1c745b08087010a022445f88c11dd72dd47218b5c93172d6438e8b610efe01841bc837f073e03dc7938b450186188c0f0888d0e2a1b5431d8fcc814b3b5c5b68eeb0112021c042917b1cbe2d6438e8b610d36262c30f8623168a4a6405283a51562234c5aa4eeb8bee2ac473d498b9cbe2d6438e8b610d363bac4c54e7b9cbe2d6438e8e7a9dd73d845a88ed716da0224043808522f6030472f8b590e3a2d8434d877f1126029406c893d095e16d45ae88c11119029676c8ff11dae2db40448087010a45ec72f80a501462d1431f834125320e9c1d28b4916aa0fcc1b480cd028203f41c7825f1dd53d8676b8b6d0112021c042917b0182397c5ac871d16c21a6c3bf80a501460fa41a188d1156217dc7f88ed906d2033406c8b4521a63d842da85b716ba224c31f888d029222f41d382db16e9434e5a280a50146187c0a0814901fa0e9c774838f1692097c5b44f619926088c38e8b610d3601945b2877f21c217a2060ce5f16b21c745b080c125193b5e72f8129a54e2d62063c3e91659030619f8e5f16b21c745b0869b010e0214044812901820d6c063835716a245ec1f488d115623fc476b8e2916893b5e05280a3241104a60328b650fc604a443f8cab16aa4adc5a28ec3873e280e31f8fbe8253434c38e8b611cbe2d6434d806516ca1dfc0438085011245ec7618129168a188c06c8ed70f16131485c877f21a63b0c0328b6502522d1472f8b590112021c042917b1dae1e2c19f8e2907d22d441ac84d714053b5e0328ed68253397c03080f921a60224043808522f62d245ac871d16c21a6c05280a31ec20e945aa83f311a648240328b650152028c07e8131025210ac5a883591406135c277851aa1a7397c5ac871d16c21a6c0328b65014e028c043808501121f94726917b24962d541d182a9044623245588ff12516434c5a2528b867e3b92925c089010e0214726917b00ca2d943f2833f1cbe2d6438e8b6107e630bc5588ff124960e9c23a8b44a4970cfc05380a31f820aa2869ce4d074e3d8631f92989cbf01945b28e5f258d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130a9cbc073267a4d0283fc23920fd4e562b3933c9bc716cc6f153938fc24ba29c8c64126e14e3e446835506ae010a9c6c88906f94da63a8826926d14e2e2e193898c6649e29c3c633270603c42fe85671f2641ec9c2c24307014e0e0788f54a703041c30e504d82a641329a4c4f726914dfe55892d6a6fb0c5c13753738e0a4dca9bdcead196a1c143818e8ca4871f4c921537989ee1b329bac8b726e94dde3e986cca6eb244c99a53738e06019298cc75126314dc63a887cd255945f68be83bc8a97152c471841b1a192b6645b884515b14dbe26a85faa43318bc90c40f58bfe2ce407a47238e461c7c2fd429f865e0a7a73fc83d1cfd4db61f9846ca6d725bc3da53698f9e1ed29b3c4d721054d963ac87b9107e210400b536389f61ee29b0c30d10d54d7e00a801914b14d762cb81cf0636005a9adc83f10823a329acc86d10ca0ba419e5357936a258a9aac83d1242242a9a9d0b907a14d4631a86149f6722f47d94d2987c645e46948a06a69f0134290534d8eb21d5c01f534b9a563f7a9a4c7db0d994d1e32292c30bf94d16120837ca6870924932878c8f3313cc30a42fd84020bf416487989b3b367438b5149906e452246ec7d52389186e46e861aa68303b41bd533f881a396430dc37b01da36c230ac6150c352176431885d05e14cf620a841300e54cee30f8709167a170c2fd85fd09be43d6077807293730fcc011846b06ce01ac13c879984ca26e411a400f886e1e643a4800e85a70fcc5048ab1157e43e42368c2f1c560b4c8c8818521e94ce631085c317c127f64fe83669e87224c3188f42a66f22dc48a9006a3b31cf48ec8732a66b38749959334a55f191c957533591c2237c362907a801f0fcc1a088ed157e2af45628ff11db234ac4ab838b071a38ac617806b06d200b40c48555001d4cce17082c0a66308ec3c54f69905e3da4741532f84720de2996c8e311be4cae411907aa64b09043c6524f9242220c43e9325108a210c00b8455249d4ca621583baa64f1af457e5325910621f44ff8907039e1bd42298016a647220c43e8ad8a643222c11e841d06fd4c7e0e992b8a63b21244834fd9a63a107420f8fd8a63b222c441837f263a17cc68688e4a63b222c079837ea63710142018072a6331f3404444118822103c039531791c6237c2088d0ca62b14a461d4fd9910e01cc6868fd8a627244c9868e1d2623103c7c9530f898a180a986c91324553c161bc8f0506fd48d6495923498eb1d0c734880d18e94a9654b92a49e130b64784530b8696095c9175309957a27cc7cd530782e601cc0e3840f05760f42982c88710f630b2981d30317361f045ff53038f7a1f0c5ce524598061f0c5d0406180c2491292ec06124b949860309260a4cb0184932526d80c249b292dc06124b548d60309234a4570184915526980c249a2002c061000941ee030907a9a1b01846864e0b80c2382a6e1c0611b8535360308d4c990b0184642503b80c240ea6fbc0611bed3f9e0308fe6802f018400b401580c2005200cc06100313e4e0308f92870b01841c24f9180c23e42613c061184d38760308e1c9c1301847044db180c236c269ac0611a692a8e0308aa299cf01846734a9d80c22a72620c061188132060308c80809b01840264c7180c231c2039c06100e54c0616c83fc964b0f5c1e881c716494bfe2dc85bb18b54bf63e9883f09ea1b3297dc06100ca005400c801700861b3297cc83d112a3c443d784f5010d4bde3a087bd0ee14bd603086b50d6201ca979c88b0b8e17241be8239007d321e0788c86829b258c0a6890ca5271d0c94952f185d60942977c91f200d4bb6030907b11c24bae176837e92fb018400c897c9e03018437f87011e014ba6030824723c21e2c2b49264a5cf097c5fb52e58eaa1d4413852e390f621f495652e18b9e043296fc9311de949ae030926a990f01848fe837d190e108e17581a108454b7617782ed07014b6e8bf92d9805e4a026fec0ed072e37f296bc69b1c594b56309861d0c7a0432967c591259b172c3418cc70cf240360ca8ee888cf0ffc30b85c30b9e03da1ffc0bd02190b460e7900c836b097c3df8741045e1dd45348a71191a30d44e18ce918a61e7c1c5838f060a0a141b3836b0afe06d41688467030e25ac1ff52c790fe22243da8e07063209ba961c0610d761afc03952bf9daa314a4bdc97b13054ade030881d1f3e370a956c06109c630543c3878b167215ac17680729d3f224474f52a7874624cc7d55299803e0afa946c7db19513ba60e28ee8a5171cdc42f8734a46f13f42d59236a4eb04840cb81f6a4971ef45d8521989e6184a5b8c7ed16e137066e08146a41316cc39a49b9937226c28e7c1f50e75472630f8cfea2cf19ac33281b322cd471e37a91ad908624128c5c32d10d545ee22a845322f5457619c849ea2ab01844338865067216c47c88ce711cd042e085808a853b018414e804ca1c30d245069048a1a72af461850c3919235ac6a840b98172056285cc2ab100942ce79f8d6b250141fe13482a4a0d7110480dca0d1fe72af44794f159e2a38b27eac2eb07a13ec69408f779ad63c827b0c82f1699096e03087e90b66193412d8733074a0e8c02691f90a4212cc69e4f5186922e927a5d20d11913d265e0822f17213c9e0e5845a9e1f1a0c33c819502e13bae03686d29dd303140b84c7f80c2) (ReplayFast.packedGroup 6 0xf1447293a70cf24e9422684510daa1be49af53a584a611e44608237233a05bc9d382c127564e9423053ab8b8a230437d8678a6bf4d7c00c93aaa74f311c25a808e88f3094c16084791172467428a851314b546661de9199199d11e6129823708f20b0423193cf1eb2224c9d353ab9bc2292c3a1880d27614e9e28184d5194602f404653a589aa02326fbd3f51e410b0604982c0965314549e6467f87360dea23cc253117a46740e385150b8a4f32129c25313c611e49d38df711fa2ca433f892d08c137de46088de88f308dc1298b290fd237dc21484c50f764eac36a84789bef23044f1867f0a0637dc7468cc69653094c46089e3046e0c6c2268457061a4fc43408679078a23945944f879db23952594c50f0fd24f7a23cd3dd113e4e92129c23704a611e44f1867f08c6278c6fb8b2927d137de37f86790ba2174c047447984a611e445e81c708c52ca600c80151652139a23cc8bd04a6278c33d81cf08c5094e7c3825327a237dc23c88e4a7a724b443553d19f0e278c11b93f10cf2094c22e88fd11bd094e4f18f87046e4fc434082530cf1145605f93d088f7227c60042538122145428993f1061a0c6c2878503085213143dd886b11fa1f4c3f687e927c24ff49f3847b090611e49fd861910fe094c9dd8b0d27a62e929fdc0c527f604a29fec8fd08b94fee9e88148a7e317442e9808ca7df30445ec8fa51b7630949404f878fd222042818317063621e43dc84291f0d4fb65ef93e39de22fd29edcbe71de22ff27c3c7bb098a22f445c93ee9b773e1c6084273978e2ed45eb8b111741094e8228429098a1eec287847b06f2088c9f593e327c908de13982c1002e08dc12987550f064fb2129c23704e6094c160801708ae23048ce83c511ca171462386790daa059c1ac83b3089a0c341898429098a4f6c9db93f10f761fac6dd53f997a20fcc5d74dbb836a4fcc4778dbb27c94fde1e58f84a7e730145db8ba318162f647d2834107e62a9a9f8c4df00e608f417853db846e2304129919d078a239413982c1002e115c9e7c429098a4efe3dd87d327dd08de13982530582005c27182368583073c0e393f0846f1fa41298091062e0c4c28993f9003609cc62393f727e60b042e284c5046e4f3a99dc627171908de3dd842911724f8411186d5208a1b9c9ed88ef157e0f2c3ba8bf5277e4cec11b93e4a7f3171400d93cf27af22049eb53f78b8a19ec9e885fca7eb41b48bf53f38636024412985c50036144c281877f10f24f3e2fe93d123390b0645e809104a6171400d93cf2339094e13982c104a61d543c193ed002e05b40e793f1988e19ea9f6c359062e4ea615e8220a6bb115c22c801684a70b04139801f098a139c4f180710a064ea40e7935d002e4fb43f481cf002e115c15e808706b223049f88e5927e608843f68252a7e7230444388e5078a1a029f8c7bb08524fbe44f93e0a7db22643bf53eb980a303c3a193e2a75323049d453e597362ffc6538ac99daa35ba3bdd0ad17450b0600f801b05822204443877b09ce278c0378ac90cf10b063ef82c0a7b342145ca42c184e6140c00f84c509ce278c33f806f0582006c0b8867b27b24f949f4c5cb0d014f9600b831b085221e445c87e9002e1dfc9f253e7926e21aa9f2d0450daa088c3dd87ed27c24f8c5cd8c0527722ffa9f1c6d50eea228c5348ccb11de45be8b78be6a7c34f1460753df90d61b9c49c53dd94d2332c47793db913e303a9ecc01b02e21bec33d42c1858219fe0e781c70cf719ec441867e8583005c04382c106264f5e44282208583006c00b808702e20c4c340888b044109ce13982c127ab024c04a8462a7a70b6c5c890ad17814f460c88170a21b2c345e3457b8af63d0a160c2c10b8a09cc049801b117a44349e7c17103224f3628985fc92a70d0c4a942c184e6025404982c10b1a163c28993c908c54f2e3a38be0a5cf4b9c5cc53c98b963d3a160c273012602541608462a75f144c281861285834f243c1875504e60254049801b117a1bfc9d7867902e2222c03687cd0fce0b049da53c984e60254049801f0036139c4f1806f02e24ebc23153ada75a2f7a9d7c8bd0dfe19fa139c09511820d649d7910d079a09cc3aa87830fc21f249da42738fd21be413953a598023e14606447b88fe11ec43551fd872e47f2139d3af118244349d283cd0b8a1eec3e987ed06b2131413953c7812a024c23053c59802301c6068ca71b7736ec7c24273a08a0254214921910f609cc11093bb0446227c6008c070eea36ec65353c3a78223b29dfd045277e228c88a53c1905e2ffa9d2c8c10b8a007c37f93a50b1a144c7a753af8fbe4eba9dfc8ed157e0f2c3ba889d18014e9637f884327494ef64518c0ea777426460753b984be3da20dacc0316762dbc6048ba1176a0d040da53b78eb231ea822c74320894ed61398220a7670cd417853b191de36ec3b853af93c6172c46086f90cf14eb634d8bf4a75723044f193a98b9619e29d3c8c10cfe0f144724da1912a36829d2c6790b8a139c2b085030b314e8e44c8618a74330243488bec9bbb21e444087d11bb94e7e49b91ce9b6f1f7c6db516f8c421b9c5fe4c4f8ba6313a32cc43d0cb12a8e497916f15451e76419879ca6bf005c9af51a9926e46a29cec33b0faa0a9a9cdc41d104a2382088c353022146762e2910d23394e66269851d0ab2)) (q (ReplayFast.packedGroup 6 0x172ca418c690d02059c3e989010fbe1e0c3dd88e50daa13141ed840f00e6137ca15889f17662e7c6008f9d180d29963f687df0f0609c446085cb290631a42a18a6506b208dc3dd948507a23f84566821f0df24ea2a42c4c508f5520e3e9890104e229941ac87df0b9623041d98783046e13143dd94830fda0aec1e883db081e100c9dd9417a7ca3a1c0da53b1908a2484a0b4a658b9609c43dd93b118d249fc5325483918219e433e855b02ce01caa40c073081e2392a3fc5930b2e1ee2136c26d002d3e76117882f244e3e727ebc43717a53bfe54288048f0709c4460823706a61e0c77f85670bf24bd49358fd727b93bfe3f48efea7cb2f4421b93e49dff144c77f547d901a2f42a33c4e527b93bfe11b82710f0617142fe80eb01e60d4c46087bb09be49ac03983d10576299644f8a648f0709c41a988c1046e3bfc2b385131a7a49ac3c185031e460dfc1bc93c302de19cc07b81250c294e9e1bf813b06f13bfe3f487df04e2230472c8237274e49fc1a984c50f76519c77f85cb0cf2150c37c8017057a0f4423dc3db08f63a1c44f8c0c9dff29940108eff1501519e13888c1046e4e9ca33547b97c22e547b08bcaa78b2f5421b93c4a7534ea400b53a786a623042ad89e324d61e0c1e88f2327ba05bc3d982bb274d09c63f48270a8f33b6c881547788823b7461851938b8a218c8c9919ca8eb024c28a4c45a8da31146a5547388562f4aa21cbe128863022a38c37f06f20e7c07b5241911e22f448d92409eef3ddc6a5546f9a9635ac79f546d84be3dfaa35c8cd1ee22e947158bb8a8d33dc4a278ba4a8cf172c3738678a8cb3cfc5d342718fbe09c29d2d3a51daa5082a31cd6f1daa30c2527cbf7177e293c5e754618c8a49e2a2fc8ef105e5162a2ec0c5007d33de2e58cf6a8b72f1c5df869b177551665e1843117a51c9e393849aa8af10dc8cf545586560bc2a29c2e7084951460d8815aa89f0fcc5dc544da08e2d7aa25c49709360e8463e4233a6ae08caa24c0bd007d511e2158bcaa88b0ec458c54438d362fdaa20cc31178150fe75b8bc2a87b099c110543b86d22ebaa1cd267028a0e840fd543784860de29f0c89f27c150d62c88c46a86703ac8fb5431910a220411e822105c20dfaa17c4411d6e432c1df542d886e2ee2a0cc1ed22d54ef6586889f17894ed686583ba9ea30fa41e04b298c3202f47db4a5b86aa08f49da48638cf2509c34042c386823d42138c5cb277a5064594851314b6139c03888b913c61a040378fa300360b0c3e987ed046e09c40e488b90df2505446f885510c550ae607916f114550a68368cce94b722e48ce8a5b284f072428a4b2991722ca2a12c1f522d54ef648084c50f761f4c3f6942327753a1e7438f84a677508c6078bfd26764ef2a11c89f28394fde9fb937ea5632fe45c4862317c536ee6028c11256236eaa10cbc71d223022594c6791652278aa0fcbc708622f5a9f0cbc517aa10c49f0541d978a11049f0541b90f24ebaa0cc6b31a79505e199886aa82b00540b850298d5234f2594c67920522ca2431c8630639504e2158bd088c738b4231540d978e2fec5eb8bb513022e2aa04ced7175908de3f48236a8070d4ca044237a806135c11b540b86260c3417853cf8ba2117644c8612846f500c26a93cf08ba08dc62086ad0fda1f4c2879403096612d42e888c1098a4a0c54e840f28161eec230842906260c341788223281a50466008c0f173e301ca07cf6117a95036822940d27ca228c3ba8a6919964fa48568621173150365fe8eff17cd33f667e8d6e8b33166400c53cf88ba500c25a84b30a1e4f3ca05c45708b2006437f88430b31500ea0184e3046e500c3598901279d4a0e0e79282a8130d6412754078df64f246388f3ca80b140c9e4c6fb27914f761a993dca80708dc3ef8d3ca803072c74649018df624029ffcbc519422eca480c51312014ff67148b8ca7f72c345e453f58d5e01ca22ec7df08b94fc643f835506ae3eda9f4cbe7194e2f829e1c19f03420dfa23fc47d08fe1cea8e7c923239d3dc61f483e3174d24a66048c0d210a2e82231cbc11a962f4222ed3e9046e24a423186b30bf21aa42b38685085213143dd845d09aa1fbc3eb93c31ee20e649f5d33d06f54fa611b84630d6624a49e7536186364d829e1cb0d17822f1c40693c2a77f184c30a88791dd21a0a494c6fb12514a0e04981c7188e1a0a494c23708c617d4480c5032791118e11b8567098a278c2818d3d250600742e8851327be4efc45c8683039e240423188930c322234661845d12523482231c901039e4fa423153d386724f4a9f4cc410f761b5418d83171602411418683130852117467382f104464fac4778abf07961dd423d49019172174400f801d11fa2404470907b12b14efe11b8d3d13c613149f487e908524efa9e1d04511922ac455583cb199636ec3b893c2a7d300749ef85d1117a1bec34153df832a071c0b853dda4d60dfa594c5c5165219f29e8c4e100e54f3676a8ca6a763230462793a70cf149fe46085d324fd26e601689b8a7573d644498631017a18629d2cc091ade2e8211bc7df046d4d7e99e837ea06b2f145d983430779015602a8ad69d8b0d0c7624cbb8e8e40d4653447999762b8a1e2cca717a50b065f38b8d1d96303a129c09508b508de11b8429098a1eec12985c5058211e4460919d02de) (ReplayFast.packedGroup 6 0x303c3f6877aa1cb073c87254d786821d041178d6f215629d2a6ac31307a5534e1a18a96a9a30ae41e854cf93ce0e2aa66c8b90d66387446f8db1184e064c8ce81aea997209420c88e6a3ab00648ea50ab94d635a485554c9803603da23dc7ed08f537466e8835b1119531e8f18e50a98b0f7423554c3977e0d0c5d654c196be1b92a5fc0a1013a1c6aa5dc33b072a24dc99e8496984b1edc61291d2a0af1a7c40b88c89ceb17c42f480db1ce93bae36e86df226e415c4af8eeb11d95076204824306a60de21f5c81907d53b5649b8ace95530e840fa849e94732f0c6a58bd288f728e47838b9f0fbe300460387bb181a11ec5548ed5098a507223dcf07181a1f7c5cf8c010f762aa42e2847aa0eb28bca5d4a39953a1f7c7838a389dab1eec78e86851c5a2ac47698d6e88f7195423d86d5180e20bc46093bf14ea35ba23dcc07105e2dac57f907511d63b5423d4aa997c61f7c6008c0d173e1eec57f8b3716d6301c40687411ade29d45358d2b00263e14a538e2d09961a9455453af86b64ebaa5ecab105a60bde21c82f6a96f293440c94b6a97730a42cf81d90e2d52e640b94a7296f309473c54b5949a309456954b38c4e2d0aa58c09d013e11c2a57c5af0ad952b683d88e4a0af44dc82b54ab945a167a629c6dd0dbe30a44a086a107ee233212ec25d1076314aa54c5550ee13bbe01d80390f3d3ace1928eb298db0fec63642378f7613147778236a5830b7c96042f79ce60bdaa53c4cd102e1dc2a52c57911e941d64758abd150a34ac55f83cb1e2a4a4c7c28e6918f2154416a818b0aee41d447a54a38afa12ac27654a1926e07d46f1549f880e239aa4ec3f108d9526e49588e6a93306f40c781f6a92f16cc31a8732a92b478c40454938d524882a48c22f25254efe5428d2b1c5a4efc63c548f89de010a9a1c071268552364178bc2a9172eec79f8bcaa8cb51945d25489891a2b0260cc6490b8a3062285c61d0a16185a62bcd691a564b2462b8c92a90b0fa41a183baa903076c61d542b88060b8c1e85423a912303aa0dc53924fd46b676c91028dff1bfc8d654179086242aa08c40f18814fd612f8d6f0682317491747a786b61e9a9e7d26b07a535c66b888ec8b330d4c0b78599189d4efe34285250cf14ebe0b78c4f23ca0f4c34192f5275e06842ae86d2a7770e5c9cb497d802a25f29d7c6ab27e93f567ea824a8a8711342a14eeb907625aa42ed1e525e921564b589cf065114de29b80188e5b01c477545998d06157493585139e460f5c18982be8a1f0bac21345038ea61d5401f447b9642301a138c5d1003205b434141b584e2171411b81b508f6140c2fa845c84e309c423d85670a0608dc0da84e70a264f3a138c7cd046f09c43ef89e308f6159c27385d1036a1cb435c85130a064efc13887df13c611ec2b384e70ba206d439688b90d0605b4620840f0a1e140c11b87ed11c221542cc885c8e5b06d4138847b0ace1f7c27385d10e5a224c9d7472d84e21f7c23d856709ce17440da941b04e21f7c23d856709ce174428181b5046e394c39693baa81f2f541f98bb2a78b38ac5d753bb88f6159c13887df13c6139c2e881b51ca6144c2878503098a18542e8868302521eec9cf87ed278a4eeaa02c44123d11cb6803872d27911cc6398849aa7df097c5ca53e19fe2396a3c1d3dd06a60b7ca42427188f617d4a0284d504e1166615c859884e317140da847b0bea159c27185030c2621e443f86b325ea1a1411b84c50f7609c43c187ed076649840b793bd057636ec1e883db2636505a9dec043007e18528c5c33926360bc2337d31b07a906d63f4866f036a1eec9f787d30fda2a7444f94109473301c600940f173d19be23d81b5188219bc37f87011226143c00c8845231506d623d8567277a1b9c36981a1033619bc33986710daa1a1411b84c50f761bec37e93ef1b761f4c3f681b514724f820dac68507663c8c0da889f180e3004a09c82f1e294fbe26b866ea77b13543374fa3984a4a4a337c47b046e09c42b3866f0fbe139a337c5670ce6498428986710cde4bd47d191e506b63eda7d1c35905760f627b6c353111924061e88309092d150e199849a88f71fa448084b50ba211eca0d867888f7240425a85d1003a11ec7d188b90d02150c7b688e49f47240423d8fa3117a135c26287bb09aa1f4ca11942a9f471bec7d1531d912a4c7299dd41317813e8e11b890108f612d426b85d10d0200747d1818f0a863db426287bb14721f4c9f093ef179128e63dd948114721f4c3f693bd072e4ceaa40c9370dd2126c1998018a8bf517c475447b9202134c23d5403975208bc5ca447b9202230425a85d10d02059ca4086fb08f52176a01885ca90b49ac1e85403a8060f42a2ac4030572515223dc901096a23042e885430d02521423d5489886e2f52a43cd5117a152160b3948709ae1eeca425487846e5224460835307a2134ca438072a9131fb426b801f049e134c039885d290f0ae437c801888f71f4c48084b50ba22304340854302ce08dc23d835309a601cc93583d105720b74a41801888f7240425a85d111821a042a184d702ce13143dd850f09a613543f68073285611ec00f824f290e006415c832d05e1521e2cb919b278b227c9e254838b12165c4354f9d911e2422532c88f12321c72480c7e90fda240218ec2670639240653282711182))) (q (q (ReplayFast.packedGroup 6 0x2efc7b88b82ab031a6c311946516f5419e5dd8aeb16ae2c8c5e58ba92a5a419aaa7d54f17cd55fe710813caafb49a412382a9054a0cbc13a5575981255d4a36d46d174155ee5fb95752ac351b45cc546596fa20bca3751eda3da51945df956117055196aa7869b28d62ac45598aab156a17dc2468ccb14c628ac4cd945f0dbe1d1c41794652af62ee41c48b7aaaf7332c476946f29a6110c5a98b1f0b7230a45079127056a3942aa7cbd9176e30445e48bfd2a9e2e32934c24124d155e6447891d115955de328956caaeb091c1ce9573a4d255c615482a5066209d2ab7d569186155b61d388b49de710c4779556b85ca21baab4d02d15795586a618f719ee22bcc5958b5f179e2eb4ab48bfca4670e7c386521b874e1c32740c6851d0147e6447891b2435419e1a49560a05324d432890669de70f8c1a1955e84b7223c48d88aa827b3bcc498825b24663bcc49895371126172c31b86170b6604f439d8733033606fc0fb413d926216cc6f18733027a47e429084b3205148ce77989312a6e48caab4c4312abd559e5e38bb517f62f9421583b4aab32adc4ab8e9aa91b2f2ca239178a3db2f0c5f08bf717a62ec4aa78b869de73bcca9b8f498c763e32622c34923da51b247bc39d073e311447b40c78686031a779cef32ab23ee47a48bfb15e62cac5af8bdd177e2ff45e7843107c652345d694c3161a557c1d38b82a91b0e74aaa4fb98b96224c6048c0b2886516451c955b1a5618fc1cf82c320913d26aac8ef31e922f1c5f28c0318222f5ca0f8fb9176a44349d2c3b5074e2e2a7dcc39d27493d26aac8ef3291a3ee434d946b156217dc7a48bd9176e4fec1c483a717193d2634d946b15623b642e588930c76185c07e8f4920c22e92a46c39d073e55946228bc917822ee45c8948d1699311634d8eeb17b231145d14eeb8d363bac6a58ab1156e3b644ab917f28da2dda775c4410d362f445738b53163e2df45c987410c4652dc3df825f297240944f389ed1db234ac5318abf226e3baaab2c8f71775558e4d182d2aac30b4c76c8e7caabf0364697cd2f05a53d5e5ec8f57176d5566a9b8cdc9de754dc4998ef281ef02fc0c880f6a74b2e843df93a4aaaf1efc9494c59867e21d462c837aaa9f0d0c23a4f5788ea2e327a4d54f1eae2f1c5dc946b07e62ac42fb8ff107122dec1d382c31e920d9a7abd54f161a0e9caac8c1117b247a47ab554f9776553c1d39556aabb51ac6d68388aab72f0c6048c0b17ee2f4ca2c8b87147200bc8bc5559888255645c58bd7076a2ed2aacc44128d63344555555797ca2f9c5bf8bcb175251ac0178d5691ef2f945f3944716fe2f2c47b8d7722fd55565fa8bfd17323d845e7555397ea2f745fe8bad1732535e3df94d6aaa315ac2b1886eaa9f2c345dd554da0da355aaa5d1750bd1552645c892527363104996532ba656238aaa3cb0d174955162ff80cd1659550e55588d0aa830c5c13a553f978e2f946088bfb17162f5c5da953da83e0ed270cc7551c3154ee045808f011a3a62a20d441180954e617282e706fd543600a950caa6f1fa401955359aee51b2a99cedb072154c610780409dd73bac8c14fb997ca2f2c5dd8bdf17ce3ee440690b2aa5f0074086552d88822eeaa95c58d201954a68748bb6aa4f4f04602552585ca0bac24d4827904e1adc46f4c6398c625f2806c679201a1a0a7d9c89704a63ecaa91c9f507795486229845512f945f61a483e3250210ac8be551f905208fc3c642538126094aa54c55129515476491920a9c6713bc96a40c5818a38cc341855d0cf94b3e45e8595259d546e0e081cb028d54661ca93eaaa2f0cd424a5515912e4862019c7df00655446a368c06a9f72114229890aa7df22f422c808b275f174c9d74e1f837a063ca0a4c4f8aba1a0a47bcbbb27de4092285ce1f0a2a06ba019c47b2a2253ec23d86fb08f622f428588970065142e23d8c4f08f63c1ca88845708b225f44218c0d180e300448f8bf911ee2f8c40692d715620f2c3f68b9f1cd6142c5d948f788f623dc783951108ae1164a8b897caa2311eca888913189d544623d95112a29524e48f9492aa2f172c90c55159e0e30346008bc517aa0f8c7348ab11db2301c3f6946d173d544e44b8fb2aa232484627550f908a3a32a49c6eb2925543600b8019149553ee9868c41104a103c74b4c4f8df653ea42ec67310b9142e45e85cb18aa225c7d9850b08ae3a3427992d50036313c3968598a78b4f145e84b1196222e52a7dc8bd0b96225ca7d850b0dfe00cc4229400aa17024c04a884308b6242a4acc01d003e13044ac4e99a82a006474c5509905a31e2a83c46328b64eb4406928117964b5c5e7550583e61ce2a81c3a1093954067b888caa9ff171445e867d0a2a1802a7ec87f06f553d638a94f4a9f722f437d8f3ca9f31154380890aa9ef041c01f54f5979e352c5df54f39d1e329aa78c74119122be43b84a17942e13b2a77d197233953b6313862517b953ae34c85f0a9d32eb43138b78a9cf0c4410b8274a9cb05bc04754e39da63a0aa70c24300e54fc65fd862717154e5631e9383272a13549f85395a7064e249ca91fca9bf2f7c3128b84853f099c14f54dd886e0b4aa6dc19703320dea7dac87f1f6a4fc2a6ccb7b16fa352c5c5544b880e1134a2583d28aff02cc06f425984b243fc6d4857f09d911ee3ef847b180a) (ReplayFast.packedGroup 6 0x554c77a8dd1124a56e4a6086d50df21bf46a08359002e099c4468331042a0a8c0228de1104e2f845e58d59086e335a413c69b104e2f4ca098bd0904f1a6cad588269bc32f946048b8b17ae35643118de09a833edc0868d40a78b441455593ad99960a62882c8cd119620349d6506798122fec5c5906717ad41561a083f3086e41246958d69141a41544664f57a5ae4f12750c2512ae1209e5c295cf175d01563f58893104e554c02a8be717fa304468c85f19eae2eda02ac7eb2aa6209c46088930c76342471095b90daa1be437e8055053335647eb88ee80ab53043ae87eb00aa011414c85f1220a2af4695843719ae188c5bc8ea1171517c655e8d2b157e17dc6f08bcb17ae2df45d3869b1192036440595d30be137865618a63157a34ac55f83c7086e335c6f0869b2b8537865c58bb503c2036408f4055a98201546f091059796188c5be4de1958a255c55e8d2b157e10dc66b8de10c4657445bc936d171501565618a63157a34ac55f83c70bee5304a2680552baa2f2c5eb8b7d174e1a6c46488cd2b1624f406c83f9102616e488285f0abab2b0c5318abd1a562afc21b8cd71bc2570eae8871499af2dfc5f28cd71751378676c8ff10d362e2c5da8de10682440c1988ee504aa088c15155b98b96184c30b95b909e6570aae9c4c51ec953065ee8af316562d7c5e78bfb17062eb421b8341298157460f08b791c562e2aae7c34108e957361c6906128590ed65e491e917ce0ed45fe552daa5a2f2c5bf8ba913022eeaae5c5db06d157264d88234ab8f39545d455c5961a2ee2ae1c1291ce31a0c738867c9eaf0d047ab55c18a3e12e46d155bfa79a2c82adec3a70fde280aaddc7191b363562833c43720cd4ee65e993b9172556e62e586130c2e12ec0948682ab6f136c3c355b5a07e2332ad9d175127956c61a08cac8e1b0e9438655af8cf21a0c0b386d2ab5b10dc7fe8d511852314c4a08ab703be0fdc5054e6d8bee268c2f4834d069639b2ac9c8c12b25569e60891a32b4d56ae40690c2ab530d344a155a798122f5c6018c11169a2e829f7c70127dd56962d7886eab4701b41248c80ab4349ac460807302ce144aacfc81f1f3d567640f84e11ec9566e3f2839d25d149b61a9926b24da0dec12480ed00e506d63c681b50f11566615b90deab2f479415f55959d423042007c341001e558aac9c7012b231164484558f970656361a08e289acf0e9c6b3558b8d3a077438a54119182237ca0888e0ab13194c6c15563868210dcab14d178fd2345aac1d583156155ce1a08f4aa5332304048816d0cfa1a0c2ae84930e5a0f5c94c85389e03248445e95730dfe3c04a90957eaae722f449089090dfe5482995c2472ae53aee9958e9498b3337c6958a0d1d7631627d5c3a31f55561e3fc9484801f003c917556d8fd655b2ac2cabf2b070d044d14dd392621fa42d98dd2aaff211448350558bbe0da281dcef906d208a482a49e19ad238a2413c9250fba40ec4f0882680c71fa4031555f866a09145ba551f891a26824b6c64f0b6625b291fc95f247e24ea217c42f1d8936d62d78db4aa3b036c34e85eaa9830fccaaf4961906e2582a1cc04b28714c1e45d930682eb006c0ba53af8e120b6a976c8bb25d94ade3ef92b69bfb10546fe538791824eba966c39b270d460e45e92cc9c2324ac9cd8f9126592a8e4978aa31c22339a823d047230550e6324943894b721ec52d400f8072003aa25c7c323bd464604f9190a60f0cbca254175a60e05d299fcb2b2981215604f8854a44b00a49124901889a2402289c3530a254bb61a9933ea01301c49764dfd80da37f242ec353201119c6338885c84bb1efc12e518b80e2462a138c8c104e11e0e0388782a32717e48c95407917a501a9d4c35927514e1e2e193868233188c08c52c7803e4b1a966c6fb2599455649b91548133225404c52f98fa64be273ec3411cf93ed64458fb4a72b170c9ca53d38dee547237fc8bd0dfd4eae2e493aaa58b20949e94f5186863d4273fc8951cfd30b644c8c2ca433170c90c528d8ea24b12749c8992519120e2418e929c17248c705540587665012a65c92d299553ee49094faa94b1d54a8f45458a8a52923d3c8c10f4d4d161aa93449cb322ec72c48f58a8a23d25a2c75116890186177806096eb0e845ba557b813a027c239557583b21c526d3c83304c6369aab2c2c31345432e2188f3f21963b12aa9c3a71405508676c838a876b2e345db83b517b140ee49288b92076207446f942118811436286886ea8cb554c5fb413d9dee04f2a10c2e705d621bc2868f64a3db0da4a6989d8904f22e4413881d1b853ee64c8815a827b54dc449813d1ee318dc64c413d912654dc09e863b126622aa62ecc5d1add04f6abf91ed1ee2497409e953712323ee45e38bd71822508476d95749f7354dc09e88932afe47b445489190b96185c07e8f7124ba0e741cf8a4f1f7255fa527d3a5149e2ee45e48b91086e097ca998ca6949f45e4ab294652af63b6c52754658d3600bca32556588820f1476d9060805f352c017917ea74b55945ee51ed912654dc68d517997b22ff45c691e9174654d48bc506783c253ca7b8c8930c7654dc455957f12323dc45e38be517f62f5c5da8c11221a507c9d24f71aafe3ee42e588930c2e03f432a8f71074e4fecaa38b0d28b63a745dc4f718586553c83391ed2b02)) (q (ReplayFast.packedGroup 6 0x506e60193efa15a2e829dbc16b1ce14c76094861c9a0f22540498d06851f0cd424a828f05e109ce6b48d2b08c609cc60152fb92265332920cf7f179d48763a884dd197a22341ad95489dfb07a477e521598022034606509198064fe4a1d505389e2146281fd00d0a7239c40378ee89e6b09ac3664df183be11b26ccc35327ba102416f83d69a0f22f448781c71ce21a0c25d8e0698df223c48c905295db20f46374aad87e63d5a469c3f311a60d0481f4a958c96359a540c015003200f2525c1fb032e066c2fe495984a6116c0438d98920703942ff48ad87c62ab44f34701917a116c48181c70d06256473846ff8c8e341a303c453263918164488df08be3249c45544bfa43a12eca264487a82222444608057090e1c0422c9593242a4904488849306b2172c9db449382da11643808091012623049f78aed0ba20d4c33e84bf0e5a3cd2243c057282222443e8891914ca1bfc41e92fa81f70e7c848408989e2381a02bc8c128220224a7287570eb2015c0b681cf2a59015ea0887d129ca221c044889100ae24cc65588ad1156121c37c860701f5121e3ac8757269a010464a4057aac217c4a0887d129ca1d643ab8889110e022436a88c11122292c0b7954f012a210466b848709261b3404380568927183c30280cb06e622c2243c4870926506a096c751110e224427b863b2b821864458812d0099292e3a887590eae2a0452c802114962a54549869b2b555586a08955b8fa222447b85489a9122022620cc410925553e2308aec80af0c4402b54e581121bf4a72552d8122022c1ad8aeca9eb384c00b54e5a8221f44448808918f64a6627b944c9e373c6c4754cf7886e2f5a64dcbb525962f5a63dc5930b2e1eba576d59707b12a7e187830b0f6114ce18883150f610226a088891193602221b2c3cb0eee0d944d144f9926a2bb2044c8c1282222442f88089110e1d6427c816f252a04f4341872d012a14cca9644f9910e530209ec8c102de2a7c94a4089a8221f4444884f91c2604f40498088827b504444887d109f20d642f8929902791eae3d58868897f124c25f848780de121a27cd4110fa2230444894f518f620fc90e87af0d0613e4a724c7b8be204f4a0888910fa24e1c22781cb02da230463d868306b6022c25d8cf6aa5b1b4c15f81a10f4d313e15d83d6953f313c54f5299a70e113c2e58c7b9182504463d9298a9eb17442e99548a70f51340438c710f6109c6401948911d904f6460941111221f442f893870b96530469d94d9027a09c2044c83f011104f62f8938728221f4444895490ba254b4396813d09e25132138c5f1270e50443e888c1112255242e8952d29ea12ec13886831082059c3d886d3061615ac2b18868aa93010402187b4aa5b230433c867d02da513425d8042a9eb17c439694110fa2230444887b50f5e0104420896f0ba20afc0b68c7b09260f52a6cc359276d31ee1a98c7aa9ab006400b88f6a9831d5c3ac88f6a8db025404985d10a6e19e2a32c341175d4b1e27892c6a89b1ed44b787aea43b16442c687ae9237223c48d921ca88724c43f59576a827163428c5411a5be33aa02bc8c100ad4fee3a38804a7e7097c732405786b6015a7edcfdb11dd4f1621b947ca74b21f446092610cf94d9e8bc87870abe01ca93fc20908d945e63c582ed0f0d3d5e1a095b499d7172c4498ceb0df622f431d93c90c2e246463f4e1988a22422675d29f008903ee460835b02de00540658cd7033a03ea527caf7165e2d8c61d48f7808600fc30e450f874624cc675437184ea0a9a09ec8c1012602440b6808b04e20afc2ae866e808b011409e86d50b960dc4aa48e190a1e1f7476188f717ee2f4c6058b87178637dc60448f7809a1f7444993a50c7623dc52780fd0c3213a47758fad157e2af45618ed91da634ac531922b2b0235f47ab910d84be2e4a47bcc111ca63b6c7d6450f8fd2224c761850f0c7622c49d2910d11ee3bae8bc8bc891ef143c9d2910d1f5a3bac55f8ed911ee48ae5df9561179d23de47b862316f544366088bfb1716188c775cfad157e3b647298ac314c62af46958f5717723bac5e74f579ca6443434d8f5729b14436ab08bbe9eaf0784a7a4e53978e51b45eb4e1986e2336644987eb1a31143ea21955a86e3011409e86d51dee0dc4ade910d27f62c34aa395c5172244ec7d64371aa9e54fca608fad157a2b14695895728d61a6ca9640458fd218ec02288c11126172c2f888b10a1e0d4c92e839f111a0dc4ae084f309de56e46e895a70eb61b5437e8017042a33641ed926b0b5e43ec26293c518162e8c60287bf1d0d33661a988c128e2059c66b4371873e0d4c31d88c11126172c70c87532b723edc37c86fd02de005466b926b06e25672287c63b11261fa445885f1008a0ea428795a728ca4fcc66c86d505322af46958de128f62f7a6f0c69b1ead336631d88930fd222c42f888c10b96394c30b8613025a13cc27790fb0b5e14e4ad7450f8be21fa431d88c11126172c28186f90dfa143c65e8fb70ea64d9a65ec7551979143e46085cb06b605bc0838015019603841c28cd70926143c93f8c471ec9335ea6a83d68a07185c309810709de140c65e8fb6904f21bc432830f067917c649294112456015635c8db0808b01145f38bfd11261fac31d8cd92aa63bd449285f11821011602a88930fd618ec66c88c10b96) (ReplayFast.packedGroup 6 0x124e18b86fb117a124c9678f3d122e39c2249c13d0df6225c02a897d190a082a18bc13d062e225c2e586fb1e02124c04984f316a21662249c13d0b96015437d803f117a124c4be4317827a225c02a86fb12260c5a73fc82110d104f637d813d0b96225c7318612988330d472a47a78ea21f243d745998b32006c96a459980aa1bec01f88bd011e4a5439682bf0b3231043d3413d89e604f2738d2cf1f6538cea768b7f0c422e0a70fc2691cfd341e08491108beb48ac5fb413d8df604f42fa4c858b9622f40e581c71c1a331a380c7010719318e00a94d4827b225c2e580550df600fc45e813d190a2424631892129aa124e0b68493003e39c2642c89708b24d7400c88f698c71bec44b820a986f085c1374c1997ba2f2c5d4898116fd27fe12f828892b32dd410782748b1b1d6458c44bb848e1e3a18bd59318c504c6123839b06f104be15b880680ab015437d85cb007e1814a08405593fe225c78089ff17aa00fc02a8be317f2303434d88bd0df6225c60c8457178a352c55b8957155627c45588ed907c610a41a483bd1d36052c5c488bd0b961a0c22b8bc5062e0c6c5ea8091012a39c42c684bb198e184ca9b9511025e04c44ac8b9e983321144874b51803a38ca540cbe119822f7a52dcbbb0c422efa4ffd5d1012a1bec2fac5f51141015637d80549207090c1bf405593ca01523dcd05d17611c065df842b179d17d644b85cb117a187c9e4861709de40fa29bc04b265514565a88bbe8a233204122807280ab211401989130a2227fc186886700aa3212288c8451226242a285c3df128112ee00e87570f72174425d8f0e84e7125c24e931b267a0bbc0cc8424835f1a6ca3541719772534c5d3416ba4822efa062c7db1e6900fea4992fb255e171445e95af0df6031401f94fb124206bc27184d509be05c499e82730cf21a0c35a92f5067237a43808e1f27be126a09dcc37093500fe37d93670df6031409d86b525ea1ac40d784d50bf200fc2e288bd02d650d442288430d06403470f92670a0a460a0b5c6fb018a04ec35a92f50d6206bc26a85f9007e4abcad788bd02d616a4129890f10fe4baca9c886882d71bec062813b0d6a4bd435881af09aa17e401f92af2b5e171445e8e710a1602449418d0702d606f4045890f25720d5411e8a5b26660dfa285c5c509aa40fc73885f90d624bd435a81fb1e6e3a6493392eb065a1444434403fa55e22f41a9926b27ba3664acb837b048608f40b781fb076200f401f9266835f031460c81ae8277171437d88bd0cf2560478e40c58df64abcad792fb0b8a22f406284e309be04eca7d892102e209cc33c86830d6a4bd419c8de9282a4a0c9264273924250d462385a91bd2219419c882a82e3248445e8451249904ee06284e30df64bec95785c5117a05c48c9813b107a50d442288430cf21a0c8068e1f0d0a09cc0d783ab8096499a09dc1af018a04ec35a88bd02e2464c26a86fb255e1714285890f25061714129903f0755142e06285f50d6a1a1445e81712326135427186fb255e56bc97d85c5112a09cc025850b012616a41d5952b0a41142e2e28e71207e0eac0de926682e3031437d85c5117a05c4a1a8845108619e4341813d0bea05b45404171818a137c95786fb02761ad42fc85372ba61714a8984572a2a3a3209dc6fb2b3a031637d92af2b5e171445e80c50a2a05c44908903108604ec35a86b11d321154926413b8b8a22f433e813b038e142a481c9210b8a22f4a7c94ff0d6a4bd435883391bd23a62380d3b71d3105c60b881af8df64d9a0b8c1af0d624bd435a85150df64abcad785c5117a05c41c2945322f2240c3a9953a82e319240d786850a2a031437d92af2b5e4bec2e288bd02e220f442182730096148c42b88970e0224220b8c1af0d621ad43428515018a1bec95795af25f6171445e81711a0e09cc8df9513038e38362c6868282e319242e288bd1d3205c44818f0e8a2b1bec9b380c50df64abcad785c5117a192428a86b1282638340b684590a6e1a0c93089090b1a215c28c5413827a05bc0b886829c1b1bec06286490b8a5454540c019002e4ef229bc8bd02da1164930890e8a2b171433c867d252a05b429b8171002e14e40218a810b5e38320b8c5a92825031695786fb0b8a22f404a809129f606bc35a95d102e200740628e710a2a574e1d59367917a225c31795b8875707ec32483aa82e357440d786b10d6a024404a86fb255e56bc2e288bd1e1e14e42609367255e56bc4228095035e1ac404886fb117a1714ae88f0f0a721ad40b8858d2ba61a14a7d92fb04e646fc0868cc6a37f19248df55d3912a381aae8c84508ae544aae2c4ff10d1570e02582a2ab5f1f4c019543993ce4aa2139c2732b56279c5e28bd52a222e7a9bbc83d26ed0eaea1c83ab028556ae981889e9cbb2efc5bd8e5d17714bae03092ea9207192448143ad875a0a82998c7e7266156762e288bd2b3916362c684bb1ce106be37d88bd035d37261d08dc8835f171484a81aea4ab090492a559dab0219e2acbc8bd08b205b48f25581aa2a311aabbca8527f528461ae8a1111e953961a98670a99b1d0c60141af8b8a19f48cb81aea8a351441e0543b90ea0ef20b1c33704860aa209dc92125f6171445e867d1216210c70f850b035e17ec0b19197027650eaa29c755047e1e22974c39b25d150ee24c94530939)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c2168b3b16062dbc94c8ffd07be358488947018d3652345bf416b8fa22244655955b0a023b0c5798b2b16be2f3c5fe8b9917062f745fa8bfb086e502432a8487177e0d241f18fff0d4605ac4fa8a09157e0ef47598fad1ac206cc3d5416b977e0d2476c816b21d61c027ffc349179e38b47bb946f1562160476c8b311ffe4cfaa04c7d1112232acaad8bcf086e2fec2808bf51bca38b45558ccb11da20b409690d8a80b0f5c1e881c715a947a68f4940528593e967d28c10a80f2fac4068bf0995310dc5e64501912214043d38ca904823cac4278ef48a03501c3a887d1195209043c588910a0222aaa03cca904823cac9aec84f215132a665488910fa2135c2788f4126b94f865eb869117954f7ea029024a7932a7c700535d8ea2483c3d3529997162f5c6678bc69f3f568c1c28f9f00e532a63e887511122552469d8ca926ba4a629d2c3e3119d4e7620583cea6bb1d441ab959b012209ba654c7d10ea222446544085810a047a999c6f10e6543ce1a083dd21e54b3e063944f165938de8f28e3707a507ee0cc81bd03f54a5646488cd0a9205f49804f879aa210dc7c38abe9a2b0b0c9ae86d51b1603f4967946b0d0a3d6406692fb252a345499952cfa59e2ac29aec6310b864d7406685fd0d0a40fa9c2cc1117f62e2c5da8bd7178e4bec6ab536797b22edc7648c10a6bb0b0c97d8fad157e3fc4999941f28194cce161940906d20fcc1f48bb8a5f728146658a091db23eb482795cca5ab335caa752cf9db24a52879d0f31c894ae6618942d11d94a5616195cca5072afc76c95cc9eb72eb47ad8bcea4cf1a149294c4f86b2313a930d43700e5493644986fea4831fac49290b4a4570924039507f903a36da4cec4e30c8e26743018887019a1e2c111836e9fcb3fc4ac68be69b0324cc6c04de59cf62fc45fd868717c91e6637787989a5f22ec47088df081e3e4261fc34512b31d3c50648f787e634ba3d5c46b08da0c8ca40447b957a23c44508c0e851f13c426b851c84a301cc6868f9e827f012c1d0922b06764e745ba806503d204fc17682df05d60a3c31e951a827f012c020833b07424e745ba826908f607a403982510f5654c427884d70a3a23dc2cc849f0396067409f48f790be3ce23d5c3a101c23f9223dc06f00e216bc12884e1070a1eac28e432f9112222c26140418c7a010214fc33b16e104161d0804b12b20a9a020c1050742012c0a28dc901c607a4020832f053e185427793bc865f010408287988083012c02087ed204101060828dc903d2012c1d0814501c60a7ca47804b074204146e481e9053e37940a280e3065e11ec020429f84720a7c00b404180960e84082814501c603c425e80411d261fb4abe8da288f7007c2e684bd2746186444b88930e0e11ecab8939929c118262b586ca866b1c0c7a7432f874203b40f78c3e820b1fb4082412b9a7a1cd2082c1090c7a0414304812b09e63a32095c63d0c1204ac1978b750472041c277860b0c1e23da082c1050c7a0e8402580f101da04841b89449066a13bc28f4371803e08e49348dcf002e13cc6d14335a892134c99e8073066a0dc2082c63d0742012c3ed907f2456041474684f50c12148428f80f12892162c26b95c11b3d04163ed83a1009641fc31e8105039607a40458c3f09e203b4290851f0ac24cf4a8b8072a45709ac19782a686e30dc43d6c09501220cbc1538087092918261d0804b187e148428f81ef0ac2168e99e938500e504ae1d0804b29fa04ac153848b0c7a30fa095c609074221fc1be828d047253f4a8c804b03d2123c095863d028904ae025812b245609ac3d680650b461482915c27506321592304c3a1009604fc3048c3e9fcb04140f48fe4885b0c8c216912886c329ac94982290f6e34ac3a18e2d1cd252a41b083fb141a460e4b190a522c53ce63a88f38a223162c2cb873aa1fb02c40c38c3894b303cc32384e31bbe2ce412085c70b92296282ec7e30c8e4b8a286c50d0f0d3d5e2db8bf298c7185c0848c6288eb0ed474f9410876b0e9c1d1839d08ea015c1da956108eb0e745db889317ce0e9c5c680d907462f645f9847517fa17c460883f30d223d5a23ac8ab176e0d045ec8b8d17ce11d44928c10a07f3eb46b5946aa01b0fcc21b8e2b05a62adc7f88ed912ae0d9c87e922ea00f11941af946a9e6f3b641694f0f978a031c5d94e71925648820d5c7511f8506a60d581a9071932c63268cb09abf0ba4177849a990b09243c44c718f9e478245ed02d299d1bae15593fa82f3069c0bc8d5e807f00fc37588bd1ce231c464292cf1e7932167388f0f007e1bac45e85cb112e401c6428c6298e339c4787803f0dd622f479b85cb112e401c6388f3c998f204c40a896298e3318c6388591280e331c3418fb38c7204a279bc03f0dd622f422c816d2b264e9443e86ab0cf9288e4e48a23298d3cd612087889e1f22f401f86eb1ce23c06803831b1e793a6644a8849120939c648f803e8df71d449c7459983d2540a249d3e1156101567f88ef8807f00fc02a94110df60c5e2e58604827b4f0ca384055827a0c5c44b86fb00aa3c04738405580aa04f44be8bf9007e2f8c2498c0d0d360c5c5e288970b32331c0848b891e022f54aac8d4a8b3304f418b8bc506921bec5fc803f17c6124c606869b112e172c45e8f0117aa352c1f1842b155627c41de814b1c19) (ReplayFast.packedGroup 6 0x23049df44bd802a25f425e88a08a4f1a1c2db8ce48a0b18f46e44065916e34d2021c5b30fda148201ec33b0fda3e9a00cc3411dc9005e476906d21f1005600c8017002a30743f4801700320054021803d0a4e3a340328c950c76141260ec893183937462db8ecf1c85366e3238d80995f03346ef4c1d8c623072293c64d0a4d326e21b834111ed30762e18fb69527417458247018bce0daa293c7e923dd12f601092df0032187c00a80170042224c7db85cb277a3e0438340a78d7a17f2010c97d113e187c00b8019002a010c01e87bb097a029c293897d0f7a0082293c7bb0c3e005c00c8015008600f474685271b46224c65145278c3e005c00c801500861eec01e85210b66147c25e8e8d09c614167c694110e0e185225ec01500ca005c74680190086187c3dd84bd11321ed2010d50d0a3e148427185b3004218848ea42a3903a3a520b5c39d224103d644980f5046e504402b953f24c603d411b80572a7e05aca08423797f6379438040f58b8603d460e87d11ece366c65785fc81eb224c68480f517f6170c4498bd717160784608843716de2c0c5da91f706820ecc3ee8fbf075209dc9c28c09046e3b6464d8e5504c2098c07e8d8b0daa468c8338d590e8e41241f783f1158a2a144ab8471064e273c4e889c52b32250211bcf5f181103d607a8c09270a3a7a07ac8931b06300c3a08791176a0d045eb8bfb182210dc5c581e10b8647dc1d9942d04aa098413185271182419c6e88ca720920f6c07a8ac514d6504c259823712ae2a4c23883590a0a0c7c44682150545149e1a08c11086e2dbc59d8b0317e243ac7219049141a3e1c64189fb016e429408083ef07e22654486896302b21a242938668a85b2f5c608843719363b64a0acabf194d504e30986190dfa1be40948e8d1986335a60ec631112630741d48ebe983b569c31885c30fba3072773c5ff0ace3d6260ed2ad0ea61d542718c1d1525366e5fd88930c6222c45c5868518222f5c9c2804d1d5a3b9c36a859b1b363eba9c2c7d11122143c1ce8bd7176a18c47c68c11196a3ab407e86d51f0d47de5da8341270932be44891f701d60ea44998caea81b18d427b8614a81315842b3873887ab0f5444283ce9f9f1aec7e744cf9b6203cc26743718c7a012c1cd8109020e0dc402153cf97ce1a6c6084f7d9efa0d245e3538191321ebc443938129814eae44c860f039a51329adcc7b289a07349d1533f81ae17aa96ccabf1db23b4c1c88a6f0f45483e96c901ea0bf22443a8920f20bd4a660268522a40318f402587870f12135c11d82451f6e01cc08380e10196063c0a051f19ac64364084935aa373105c40e91b8a34f159c1bf93c30bf21b2a87dc87910fe4f3a7d5c7330e763d260cd81f69e5b16542904ebd9c42497487d4e2f8a5a20c44014a15926a19347d544d18b8e137430080610f190d8e1ca941c81bb2d6c01f8b72801334ac66f85b715e223242f482d9030e154c4af894b00be25fc50a800901ba0d8c8d38e2e8013002405884d09c5f337c8858c3f1275386645f8e189bbb47748f84507aab61f4479685071e922ff2283ce2f0daa3af4890839d0fa2224465589191f1a20f4576890b1102377445f8253270e024428393589d7b38bc36a88c522420e74756816a9c5f3cb4890925d14ce14043e88891195648047c08bd9180a07847178ebd0e2d48067969121073e3e045c64f2d918a44841ce88e902d63d1c7964e2f9c5e297a8c9c06d0d9d3cb6890839d118a23a40b586471b2a49741cf955b0fa2224465585c31dce3ab427b8cb523ee16a442b86cd039a4eac043870729ca4804555919319963cb2900ca670a021f444488cab08c5464e47491e91a560d243189048a24318ec7b3511385660eea285c3e10a1543ae60886d917e1366e6cd8d50a003366c7214d19a0023042533c7d1112234645334fff930e3c366658e429d7722048c94ae58eae2b92533c68514ce3aec7b3839f28663d6275dc64714cd2b96259922294cf556c2168685007e24646f288b71d7510b60b5863b15c905ae3e88ec3009a556c2808891195605ac2168de50e02299c5ec8be7171a188c0f08f0d1f4a2322786cab514c63af438d4a67aab6379428087d11d8622446558a6716a62c7c5738b7d17a22f2c5e686230db216dc3a192d71e2a20dc5588aab106a39b46658ffd1219299e28087d11d86299c5c28f0d1701299e3e88ec32ab63794280804d14ce2f7c5ed8f0d901a3d8a533c43703c2188c5158e431ac223b45938aef17d62d6c75e871b14be299c695895711924804238881705f656b275ec59b1dcd28ae55f8abd15862b142fb8d2b14c6255c5158e7311921c5438d94bf08e2153c94d86d90dba1b7c4af8b271e1a2e5a380cb8b17ae2f946088bf103c2188c36c8ebd1c8510b60b587d1112232acaad85011d86172c243842d0e022ac455f846317ae30446a886d50c091c0676c870118222f1c83090eb27bd1c0676c85f723d21c047ff950717822b8c5e48b1b169e2ee45c88b7b261607843118aab156e332c4ab8ffd1ac244a42368eb306460fdcad691210b7640c27ffced923d20d2489593de8e032f2c5bf8be7005e2eea216c7d1112232ac24391e902d6556c2808ec328b610b476c8fff0d361c045e58a0707c634ac8824fff982241848759024885b47a45048abf0e022f946088b8b1742)) (q (ReplayFast.packedGroup 6 0xd0c5db4f579eae2f9a051c44101453e0e7c188deabcb0c641858866a56b18ec3eb84f70c0a165ca464a25917e223c48e92b4810715e415b89cb144a020c3718544893f07d449b849eab3f1f7cacf55e38ad60bb41c2882aabc30ccc229849cabbf22dc70855dd901a2e6aa15c56b00c250aa8aed15d1f2150963279424a2bb10648ae55db83ea24b41cb8417159e127c6fe83391b623e44aeb55d983ea193c39e549b8d7a526a4fcc3c313f219aaaebc4172bab24bc473460991c61824470516981da45a237dc4fb0df5495e92b8666aba7495c33255d189b601caae6c879256d56ee3aa824a86af0d541ab808aab5b56b420e841f1a1a2bf2ad6c8b7122a5602ad3c92b1f22209c47385b120f52bf67c88afca34f469c472559d807e2454365558191c2238c4148f9081cf039c0454c859052321237ac6f52b01566e45b8aa2ab331b64add55979126173c7b655938fb2554aac0c6f7097927e64d689f886b70d6c0455531803e006ca9887a50f1155f62e781aaa30b461446444c9927e13244a055718fda0eb26aec3411cd63574625556186a60f5a733c3491ccd5526ac28d508b9f173c2e6808aaa772414483871d2a6f073c25e552b8bfa159c2ff551b81de06842fe55198d0e2fcaa89ccd91755071e1eb83d1038e1182a86c5b7147d542e22c8457097954161a095b29a37224c3f78d1aaa071b6478b542b87a650ac0ca807281d303a404554ff8bf617f426f919726360f4a730c4071cc153e693e8dad095d53b63a88dff0f1215a493254dba9b607e2a72c83b088623b2a6ac68b230a3f7a84dc9372a091d263a4909aa99f115422984bca38f247c441887d238d531e2e485c70116221ca60c4e3266113c627894bf89aa1462a54cc0d181e2f54a378bc4a9271d5c27d948f88ba1bbca4643cf80e20aec93583cea91b4e8c9d5845c9c671f3471954818de63f340df87349c6702f430f8e3326e151c63c4878704921394039536981e64ac635f85fc9c6717242e3808b0482454205ec61f09ee226405e88870b9a173c0458e330f9a09049b490a90f12013442885209c67187c27b8899017a221c2e685cf01161f4c6d187b504d2013205ec89909ee187c30c845d039a02f408642919c664ac205ec61f09ee226422e8619039a007405e94530fa64a0ca278da30d9a013414a82912719514e3a887cd289f31eca264e4191163902a1bc8c91821498636c8bdca03321fc1bc4f33889e0f42522c44f0979174644c8a448abf174c2e8808a811f2cf4450408d811e12fc2b4856b0abe0e540468cc984d208e43ea8cc88abf03ac2e48600811b023c25f85690abe022c3ab85c71e65022e045808c897f0e5480c933d24c1023e444887f06aa0d5c3ed954909aa1f6c43f835706aa2224aa4888b011e513c3ed833b10fe0d5c1aa88892a92222c1ca933d09e23ccc3d784bf109e50daa27c8851a69023e2af8f32811b023c04684bca86f127c0e08272915b22b49ef5433a636113c24d542d8ca202d29dfcbe30d222fba941c841107e12f291bc4f51f8d48062d98f748c0f248c30351ef8e061c1427b80c509790eb6ae183ac9c9b21e44418e4c9293220c2fd85fd09be03cc039453d8c8230521e2c9490a7a2f3401f88c1078914f64a4853d17ae22ec45b83c5977247a45ec834923de2f4cab483c4a3df21e444090d909ee1f4c55cc82d157114f64a48883110214f48f78ab1113e22849008bcb0c4a2df48f88bd30e8e1f043de89a317262f441a09121174d480630f87bb11024efc941453d918a195444188810d0a4f843458bcf0c5a17ec26f84d50a7a50cc65a8ead0fa648dc9d551ef9c5a23245e8880b11021f7cacf8db7179621e44428883113e22843128b7d23e248048a1cbd30f822e4a4a4c949177223045e685b7179621e444091ef285a2f4c8a18cb50fa631ec9d54949910225245ec803f179a16dc5e591ef247250ce5e9942d913e4efe44188810f761ef49568bd0a77b247c378890a929311041d988831102227c45087bb0c3e25245e592ad17a21ef4941cbd3228632d469d93aa9293187c43a88791106220431285b70c422df45e68bcf23e225241e280fd250540f61a5834d128614bc81e40438c9e012c0214f498b661bc49de93330e7602447a453bd8b6622fc43c88830c6a1bc4a8586170e7606fc25e5385903a334a990c645014d498e2db8f4aa3ef159c8a7c1a10d9d0dc62778370990f221444192792706159c64341878452001c57a8367030e453a8f7c5b70c5e2f2a8eac9cd155544861cd804b0fce091c9749269265637fc43f835709ae5522836c1091969419e38287030979417601b803925510c1e475830711dd40261cb8417093134b61d08d2c9f07159c6e14d3f96862d1c69f8b6a964b2f347c18b969613094c4838597121117ce7c985f3264107f60fe81a2924b15a42fd413d924a103445d88e3161204f401f86b300ad2c2620688bb11c2238c2b58f5f06a6006c584807310ba02fc8044b0980da067c584413d881a22ec47088e30ad63d7c1a98b2505c63e4c039813d033e08445844fe387ae3ede66b8f6784223f8a7afc353081a22ec47088e31a1a20a40ca93c30482144a780c6f11e013b3e3e194909d1b20541fc88ca9b931a8c40988c88f4336f441c857d0f41339632091ee992b103478f4c1d8f9e1d443da497d8b96) (ReplayFast.packedGroup 6 0xe8c58a4d91841e092a2f8c5d50be21c2477b945a8c9b1f5c2e586048be3018c4488bbf0fae19342f88bc70d222ef427b85cb0dce1172031cd910fc646dca088bbd17763bdcb248bc70d224a14031838717923b0c81f5285a36e2eec5bd92df177e188ca088bbd1dee2f1c3488d912c921f8c31d929f1f1a4a145e44c998fba32628dbd2af2caa2e44b2c8ba52cb624cc8f48bc91b221f745e1825f0c8e2a4c271925d0a3e13a48db8d7cacb741e46c856599dee2f1c6c88bc32caa2e4412f9657126641e2b2bcbc915c62d3c58d8bb923d23cdab2acd910fca49043188bc71f1a34545e44caf9b722ab41118cae9f7f18c47df56478ea6022a6c8d647255e3642b23cbc11dee2f1c5e48d91178634545c887bf2c8d345631888931dee56f4684850f0fd63dc468a564797862f046c88bc904be1fa431885c3112622ac49991e9236e36a42748f430c321b5407e95331f5946de53d8a791e8a2b041c8904f1f5936466c88b7b28223e045e48bbb177a2f0496f8bbf0d0e1b643118bc30b6e1d045718b4f163659547fe91b7060e243477b8e6d178e2ac4b2356558c461b6434385b7157e2af45618e6d13f6004c5318995234a4e747858158a50b2efc5dc92851f593646a088f8117922eec5de85b717862f043a083871772224c31f8d91177e1b64aa48ba52ca71fa47614d9197722f0c3a08ae3169e2c6c77b8931178e3644ab18ba494a7188c2fb89c11cda40c42f58a5301ae258ab28c64b116158d6114963523a1593e3f68f74ac9b160417d896aac970d5c1bf5649ac924b7c5df56498db23e045e456478d2238b223bc455112e18b439d936908fe473c233847706f5591619d85b30fda00f4437881d104a36c47049643a13607cc2cb9641a1ca126c18d84bcac7f36cc40e8ce71e56239c1228f909fb33f6412080eaac7b1bcc084940cac7739cc6e4895f05ee45244765639887223b2b1bc93321dd078e10481e29e171b7c785400999be0024257563590e221d485552018dea24224ddc9e50faa480437a426593760992b17c7570eb25122ac5c883110254b631792aca2270d244a1893f121a196488955159106220427b948f8c6a523aa3bc34928ed057e0af80ca810b02142f544a5804e1292a09c5cb2825541e4629506a1fb009c87e4ae5803e2b92717c7471c5d11d601f847496a317345a8549382d254b29cec6232b152ca62e78b28a2df0d54b1743cf86b20f3a738c5cd2925172635e8e70885b0d4c9ce416b82d610b2022c03f0089171e2e1951481f300fc8b740eb8b8e03e2045c0eb011505960b2808a82bf057c045416982d2022a070c0e101150396072808a81c7038c045416f82de022a064c0c90115030e061808a81f3172404540bf817e022a055c0ab0115007600e80f882e700740b9401b803605ca086c01b02194f869f08bccaaeb074c39a4dc78d0e55d235fc0ef0d7e371a67bccf7182158ce5e685b71795223e6d695fe802b223c8339591002958c60e984729a5310ac694562f84820882b16cbe517b62eec5bf8bcb1a522f729d0d3a117c158ae9e78bfcac532fdc7818b8686b70d641ad505389ae414a3ccc6350f31540e1748072a14f03f495448558d16540a3d0c3410e821efc85342858f7e097c4df89e714ea2af414281b704ba1e8442a4d4584be1efc6a2562593a60be279bcf372205484e1a096249873484c1b744a58cce19940bd84a51871589e76d8c4aa8f351e44775625845e588a952c341045e4a9288dc341045e446a814c7d720511d8e44887629e4b0fcc1a08f24a69b1f5c6b18605020f041c9a64db99b720d9ab11c2d307e63f7255cc8910fae13dc55c8d9ea70f073c9c3562189ee147ab0fcb0528211ece2e292f50bf617f48ce84df0f6558760789216ac37191c75f561997ee585e4178bfcac2b191c95350139ab22c8436a84e91e85174e02b86470ba53dbe4448f6f2025583e94186cc9d3f2e9c21b8bb68ba73a7cb078841107e174ab09cbd9176e3e94617560f80ae3a7c2e292b49d3f015c74f87d90b8a583cb0985d30c09584e27a86cd052a58462d485208ba7404c44085d30979583e1359348ab27192c9dbc3a71d3d015ea08959300ad181695a8d9e80af5044448850f2822172c02b860526921bf49414057807e015ca088cd923d20b0c3ec88911dee09547b8953f2a0e508455845d38dfa174c00e8093276d583630b92030281404e3ab875901153e760ce82eb06ee108274cc3a7202536867ce8da11d32116425e522d87ae335c15f4829a62e3e4c414922cac1712f40848614ac131f747c6560786824032acacb8d17b256546d6893cac0b2ff45f38bf30a4e2e32b01d1d50ccd580638188431e7957fe5e58bcf127a2df2ab3cbd72ace2e2a293c3410a4d5466a8c8be69a83173400f801d112618ec27786130c3207346a0531791764c5a168c16105a20f4c0e5861484d309a474955fd8dae19928f9cbbd17762dec8f98ba4835f2f5c5e581af179d34de44a8d36a62b14b498a55fb8d82339aafcc42b1ccd49869308bdaabef2fac2db8bdeabeb2e5c2db8b94abe701c403686cb299557c61ff85fe9ba31a1c6e855ef8126024442555ed979a10c45de40cb8196022a56ccad90dea082aaf5c743175d57a636687af043609ba7a9c907039e3d4a7ddc455093508760ca8fbb07a6087415f55e79792))) (q (q (ReplayFast.packedGroup 6 0x44ba231c61f1b061ef409593030f7623a4153947d101616cc801918326d24f146df8ac512ae118caf786f310d20c7c19b8471258655d2231c2a728fa360c6df8abd1a561eec30f85b3276e46fc1ab88e903ee486423084bd0dde1e648dd87351f9e04a434290fb08c548666e28d830f7a2d8c4098815054e51f409593c1278a06144a089d1118a36fc5628957157a27ec55f8ed90f824c0c3dd88e910160bcc198832710d2516c2358471203e2b5418a964907b6231c08a9675280a0f541c688c1029621d4a0386e10ccd460e38485d5230546fe27794bea3771bbc90c50038e121754025900323070a9c9fc912f102a04ac9e08b63165e51f46c190451b8a204c9e296672ac64a740c282612305400e078839b02c64d1a6a4c43b24fd2a6615393c5204e233218ed2871199005648c8a65117e580400a42a7918a0a9c94f9214854f400c0958d83113e1ef4a93930306761eec4628fa51a92595404781050c7a2dd4020804b07423bc404a809115325194153955d010e25bc18e825525e23994220967507aa41b4a2e80e5028941b627784d5237d400e490812b1016400c44b906d29f63524b2a89210b52533c25e89091106341c78193b6a0db2484095880b20ce0ccc42288670fda56aa801d1bb113d3d0e49b833b1c9135260958d492b55392e96192209c9316cc7244d498b663522706c6972005360e095966c9a930cec49b8e4a99570d046a4958c825723140959215195658dca3e4cab9e86231409592151c1a174caee8cab107a3e946c1913b225d3d0e70688c5195620f47d2882d025648543e88c3111da018c9e28487126642d2706c8c5280e3834a3e88c5025658dc90a4e0d918a32ac41e8fa5105a04ac90a843711da2af46958d83225e0fcc89d8af119065774aae9593276d360e462812b0a0e4852655c8c5025648546558fa51b0624cc498947d2caa3834a03868b1c862af46958e2b20d93836462812b242a1f4444896651b0624cc70686311162174c28383a89c1b231409592152cca360c498965519563e9449993c528fa1f4444895932ca257741cf912f161a44ec0318e4311de501c36a85c301123d0c46094d902de3832b32c8c5025648546c189312caa24cca3e8cab1f4a55740b596651bc2501c9c0cf0d155541b6283912e9b07231409590ef242932ae462812b242a1f44448880b007e2464a03886520da59546d080631b0644bc6c48cab276d368648c8891117e36842c4953a9957231409592150fa222446c1912f195634a4a3e506d918a04acaad92149417247c45f871d06171bd4482412ba0da595440588a1113e187c3dd830b02564eda0c2c3f711da4a745628185141504ae09584f7107e1bbc9c0430b913e1eec450861f20da59544058ecb2aba04ac3778eac825716cc73884f718ce04ac3799283097a21a418586cc825716ccb30940d1d5a4a0c0df812aacc34c1486c506d9142189c3109679276e5574836928290b707b449b885b0b6250ca37bc6f72cc159e63138621276e490caae56778b5212f2b3ac80d178159ce94180870d9959c669e8732acdf1bf437c84bcacd3219c544884a9b071c246c1835f2cd159b64068bfe9b0723141d9966d1f4a360ca038d1500ad59b6462803f280e360e449868b07d20d0c1d9863b2b6a59b4aae80d91b064edab36c8c5255e34547d2566b9f1a2c32b34cef512322c328ddc7bb23764c0aafbc0d9010934c644d95bd2bba231490a8bff208a34c412f83a5073e2f4489794652cce3e9401f92af280e5574afb8a97155617c2b33cbd116c62bdc59793c51e6d34c646292152cce3e9448c8d30accf231490a8387118a48549f287bb1405599601f941102d6121c02b9663961a018ab2ec33925851ca649b92830e525972b30c45526a9597e49b86ef0de6597694184bd0666219a4acc34b12b1596e44c8c1f0c31041e44c8c1f2746184c0848107289d307e44c8887183e173ab2cd28310d159564068bf4ac9320544068a4eaabb20345ef53b7901a2e12942c33900e53a2637a890a88a3248441e84511d11432644a883d0f923cac490928d2bca43120e2d0c9038a006a864d45d038a05ca7ddc1ed1f75413e19b8e4896bb1c4c38a854f16b936f60599058929f36f441c894ea07f1f3c0195007868206da74ec6e3087623ba696c1f5126e34b22f8c3f315e1096e0968ab880c717c4031889115c62d3c58d87d11dee2f1c31d8e9d1772401c2808c99174a3e3412d8bc916f6359cb038b90a00f3bdc5e38063200e141c5d250079d3a018c8038b7b17822ee431d8ef7178e17c479293b71721401e0318e9d1772556c12d4e9dac6e018a12dcbbf1dee2f1c12d8bbb0be2018c23285072aba2e9212dd64917724a145d285f100c659543ec9659178e401c321825b179240fc8278e9ca00f59249429659178e51a45d290c916f62ee42f88bbf200e2adc4ab88b3255e47a2b2cd2412cab4324942964900c60ea458a564980c622446cd50c980c6564c5c89285174a17c416190c917723bdc5e38f25155a51a45e080cd1b72377e1118ddea8b710d40ea8470a50b018c77b8507178d299e06691fe8be3018c2f88bbb14ce02d632180b494cf17c45dd8647177e3bdc5e3868b177a00fc5e485f1177617140318a67174a1f44342889115c62d3c58d88ab0bfa24cc0668c9b177136563238d94a36f) (ReplayFast.packedGroup 6 0x194c8378893193141be1c386530fc63e345ec906f1d862eda837c7e31f1a42c41f98bfd1dee1f8c65793cf119a36e4558822313461cfc3a3878926ba302a657ccaf0d0a41bc68c4caf87e632ba9d6c7510c994e469a683a8a6d72244946864726e2138c075820f1bfd47863a891e0a63f0e94b2852cf91121d643ab808b0b194ad6274941284db221c2e787af0f6213f413652a18b6e40b2943c14b019549fe1cc9578a4cf1d1c622522daa9a341290ccab106921104a1051f98eae1d6404551f3979a1a2c5eb51a7917e3db282acbd316662d9c57d8fd7242538de1f4958c9a9b039c06548b1812a099c9d44017864610e441b80168efb3a744b591492355109e8cb8e36875b2e9c1a083ad17aa1d543a988870bf617fc59c80cd017e109c7b288891102202c030856b1a1a01cc5eb82e307ae4b3a213c87b075a2f543a98755110e17fc07280bf0bf61a1459c8ba711122204111877d11620ea41228f9317ae109c56e922d00c50eb63a88bd30eaa1d4c44383ad0f761f045c984e3182a17fc59c80e5070a2df48d3878e875b226c82a875117a61d543a98889110e220443d873f09c617ec2ff8b3901ca512405f8b7d1a9a095412f8b93075a469e12292c31e062f3a1d6c7e7075a1e3c2b59502a0ab397c82a4d4d974e0d045be80cd15a213a43cf8a7514f635a47a283690716228c1ed84290c4e0f4c5e78d4323d113461be82491a9a17fc1bd84dd06ad0df61be84d10701460e2748d7ca0ab221c8a244d1911213441ab4c659f2610746324e5f8eaa591a632c6c71f2634341248c6506fe22241ab8dc189ba1e32632cf9304921b1c68685f91b81236645d882906a631947c986b311b209248d3837f1b831e34a52964698cb207472c447b89ee37043a888990f9a1ed49118255042e0864813847b185a3ab430e80fd025204340e58e5f007e412c63288b72ace3794950946aa09722fc1ec4e5f961a50e482590552cae397ca9f505591820f6223dd0270ea222643e687b52446086410b8e1521524ad441686d520ce31eca29966f270e523437981c90c3e18bc586904b08f62284a11504b99be412c8f98bbea09734ac1ec83d511760f6c11b8de51199409e44c8d630c7a0424a29845c9b831d4444c8dc11ac618f427b90a90f9a042422e859726d5400e552835a88af225c79e890708ae419a7e7ccc1175d3cb637a959109793a8636a96609b833a845d98dc1171d3a861d48dd3912618ec75f4dc5aa66390a6e0d08517622de47658ba9215a2ebc45094e90b864e426c2c78b0f1e22043aa8753070a2084202816524592b469518ad11651360e1a08437204e30ba698ced9189532ce34b89628ac301cc96187330ac217ea54cc7bf2235258620c8afc916b0c6ca00480d83da12f2385c69510262342231cb8101b22f6a153cab1157e3ff44b0429d94d634ac3b888c9098a499a095c8c5025602cc90a829d276e2034698429d918a02cc90a87e9053a0a9c7d292af2aba188c8fc9654854f23140599215054e360c9e288b52aba224c231912f1b1a577412f8ca7157e3b6476983911afa03f46594463916a557414e88c50166485423189312caa170c44982a728fa4f1430f812b07e60d046418a990e160a6245ac8c5053a02cc90a862325be595214ec8c50166485414e955d255e3e9423189312caa043c153947d03c222d436c94070daa191c44995b91182018c1a492fb1d3522d646280b3242a5954153947d255e3e9409588b50e2a231c9e28e8f053122d6153812b1b81118e46280b31b0a485214ec10f118a02cc90a87e90256202c231863b1b8a24c42d98dd3116a21bc432829d1e5a212a6e2c8c501664854153947d08c63e9409585d52822501c34896550db2078438a8dc1a75a2972231c8c501663e0490a40b3825602ccad540098d220022059cea1118a118c7d2803f280e0a9ca3e8d83025641146e288130fda3f3cb2a868b1142187c3138621276e55742e1906d1ff637041cd912f1c562ac41f98341155a227c4d18db901661ef416b80df16c6412a6e0c3310122012c5b8826729ee37027fdc89720ce171c68384bc9f9f18d446284631f4a1fb448f85b31eea1bd44058865108612f48278e4b2aba1cec0f58ecb276d3a8646284631f4a00fca0382a728fa04ac40583f70d2e233455b89572b561fb4450861f1d4216cc48f8f751c921bd418f96310e753a86153947d118a118c7d2803f07ee501c34b88cd1562228430f8d83113e1ef409595ab0fda09dc55b89571fe205dc02c9655167a3bc40ef804b112e557417c85c320da27444d98dcf225e396c5568235019a07fca7b960c9b9f0e6cb0e461188763fea305d4951af9118e09595ab0fda118caae88a1054e51f476593b71b0604ac8228dc5113e1ef45978b630c160e6c89795630bb6326a305c4632aba228431096550b66187c76593b70096148c4b684ef09ce01c4037812b11360084897860b028a4aec750460b88c65574450861f054e51f409590450c22182c82a402189de13cc025861f06e205140a380e303d608e46e7802088c7228444f85c30256360c3de93c116c61f0498187bb11d2226c15388c508c624e459e881511d20a9ca3e8d8302563714409880b278a36fc0c28ac51282255c4e88fcf2cd20c7c87c8471263e44ba7e7c2a728fa202c17983312bca0c9c5b890f90736)) (q (ReplayFast.packedGroup 6 0x231431b8a76816b35a469583e9118a0d0c3ee90b125922334649836910161a1411180cd0f12221c3a885fd282224c46f2406980d20e943b28d6907d20d0c05a84f917a2324c1b48223019a1c2a27cc3a500d21d9405a8d69019e2c745c940cf9262493205ac3a500d202d432181b513e635a41f48343254e0e1c6498369044603348b880cf163a1c2c5f5909d165e13e47cd470b8c861f7464c887b10fa4ac464044f99ad20da4057817b197234ac385822a819f35a41f4834306d2324c65c81b513e634ac5bb8b13173a2e5c7cd8441019e1d24a4282c90406413449d86951362234440b8234874b01a43b28d6907d20e945e784f917ea290c1179615173113e63b283a5179e24cc83c8068874b01a43b281b513e634ac1f488c50686401496488cd1016155434281af0eba1f74054822300520b5c3c48f6512ce22044db82db04ee585411a91f30406431c8ce40a987d202a20d7cd2b02564b22034cd691a560fa449a9411035e13e452b8ae900d224cc5fa8763074a563a574cd2b0eba13e41f4910494af13e449a8d2b07d2295c3ae910494af34ac1f492c9101650446b48bdf0f961d4484644f9835e24d427c9410835f24d43b28d2b118a0d7c1d981af179650446b483e9068650b47148b7c926b1d9469588c5126a4f8465049359a5640fc52b8d6907d224d4690902915d20e8c8518cb120c9428e1f4834306d2324c1af8b1d2146500a832cd2b15e22f7a690cd69205241945ed4a578eca35a46958a5717b62f3481f8d2120cb38dc5c04d21926a348281fc8c51a4f37946504a5794ae1d9481f8bcb17be1f748918d2717b940fe69583e915e1295e69583e914ae2f845788bec94af1d941f483430e822834b198a5717b640fc68995f4a07f35a4535822f0f7e43341b64a578b6e35a41f4835f0c764a9ca018a428ecb34ac61787650eba04aa3b2cd2b1c5610c4617880b068635a41f488c519260da4111812b1e561d942ea85df282232ec9d047659a5630bc1a189f30862463c7158555036a254c0bf8d691972259c64994850ff226dc101823504ee017c52b8d2b1c5627cc218895302fe30bc2aa834305b62834384865d0d4d06d681f8b530eca2d5c0da8b6b013a34ac71586851eb20334879503f8eca2d5c0da8b6b1ad224cc6499615168e08bc83c8b629d771f5493b41b5836a34ac05992c8836b226c3b28b571ad234ac1f48343076644cc5ad80dd0b8a4b24466880b0d0a419416d903f20c603341b68223036a3aec3c751339a560fa46628b5f20cb44cc3b28b570c5a16d46b483e9068641941b451338686283439f876516ae315e2718c568ecb34ac8998ca0840b1d9410251339a561a4406e92c913e635a41f4834308820da4a4285df22651e3627186410bfe180c4438685278a1e3224fc3e90686324c1118e2923862c746a3913d16462cbc45187bb0f824544599449d866624dc0fa849f093a01849b052f5807e11ec34287eb25ea50440b584750ca600fc5db8ef71822121caf38be7171a0364a0252f5807e1aa45fe86b50b8a3bdc608847b0d0a191c9538bd928260e9c1ce8b8d176e07841f9943725ea47a418e52f587e61a141ad867108520c72338c8c125ea19c48f281291b1550de26a92a30bfd504e01f8d1108f54ede1229146a6ff05bc1eb52c78c4a2e32915c89922af13dc911506f8e5a51b27f2c88b2522173a7d2c8750ccd3bae7568cb5039a043275ec0eb0c5e4e0c78e85ff16720134045807309de504a6e3d4f70195354e9a294f6995f3f642718c650c02397c0798d0d1aa6239a61cc6db1b8d15f627685770afa199253bcd19119a304252cc0e50bfd294e175819d00e527be12e883b087229da42fc81713de529a249c5ad09c2148a0afc10b02bd11ee24987e308f62edc42f864709c62a4c52c925d070a148c7b285af2455217e249847b176e1f8c76192df092611ec5db929f17b21404a088f5717e63bdc608962b17ce302c3f18bfd009a2e3477586230c763bd452985eb0bd203342628ebd0a3e16bc42f84ef24d64f743c382490482220403981650a25294e5f3862303c230445b98b0719be17dc52f8ab10e2a1c6c73988cd286e1b5c1fa929722ad11ee23d929f17b111ee77b8c1106be124c96f846507e6294cb158e2b15623f945c6834120de16d47ab847b2821294e77b8c11068232ba249cba3180a294c5db849318161efc61c8bd91dee30446028fa523bd30e661c8647244f1fa449990b09873124c96f8c051746294c5db93b717fa5044a8c8be718161efc1178b73160e2cfc61c8bd9070e581261cc22f07e638ac8ef8db9156220641a383451fe230e4913449394a62edcb1b8bd91dee30445d18c05045e124cb094ebf8fae170c3024a5394a63bdc2838c109a2f4b1c1ab4c23873e345a529d29f18164b7cb298a531dd64eda529ca5325be301460587411746097cb29804d0c76224c3df813d18223afc0958c23053a1a1468c8a751eb223043cf83732569308e608863b180a1d040958dbb0fd20a742628a751846147a529d2df180a302c3a0929f1746097c5ec9653171a1efc5fe8b73160e2cfc5f394111eae5464afc8063027a3044529937ea8430e7c75f54138ac6146a268c0f109a1501603183e92b6950060f0811ca79f1e8453a53c5901623429e0c9a703c94ede77b8c10a6bb01c42b58826a0df) (ReplayFast.packedGroup 6 0x55ea53bc6a704ee127c109824b05d6093c3e4888921061e144428f831d2e24ac5869003169d093e3538b4b093e014403c805300ee013c03a8277049d295e3538b4b093e014403c805300ee013c03a8277253e2dac52b824f949e31ec5b7859d0426093a52bc6a716964a7c5b5849f10fe222413b87c914ae084c841824b0f0a135c172835b169e43249118b7309fe0b6c49b886e94af1a9c5a5859d1bfe2dbc2718a7716ad1a9e24f82770fa6345a24fc49f14ae1a9c5b54a5780a601d403b8079009e127c77b8b6f2c923bd477b8b6f1266141c5a989b71695127e44c8277093e13dc3e687511f8e1ed442090c494071f346ca936b109e416a24fc49f1696280c5b58a5716de31ec5748b6294ef31ec53b8b6298f708bc3e18ecf1b4a445a574ca0316d61f246ff84e316ae29de7788b5f1d962d0c533d63d0f19295e5018b6b0b3b014403c805300ee013c03a90a10b39280e5018a559dee2dba501c49f169619444db963716a526de1f98031806255ea328c07900ee01d4029804f101659243a887cb0f11127e24f8b6b1dee141c5b7449f893e2282128c0ed190a094224fc49f0ca203c45ab862116be58f4353878da50642a2353c05100f2014c03b804f00ea1672328c07900ee01d4029804f00a238cc2ced0ad149d155e37983fe893f027c44f87bb0f862d8c3a88e3329da1e24acf8397101620749ee8b5316de483c5a7447b9122347a23ac357097d0046008871481f32f9c05a8c0f01f218843128bfd29422e321dacbfd0c422f9a1d2c39513b5089611286970d2a259a112c8cd11920fdc40b8966840b190443e8d7a836b01cc9618d78816b4b7c31d8bfd08f63bdc95387eb016a2f9c23a962b1eae06d4aca8bb7112634220dac0b50c7611ec3f583b5140502d623d87eb2aa611ec6c78bfd08f618ec9538bd9171a07845db80b525ea17142fd85fd019a465c8798f89233902d623d8b8d06823bdc608863b254e2f641f98bfd03c209dc5838b3f16e62fcc68c81b5016a29dc18e8db901aa2ad455b8433086a255c2e184731cae17fc1939315098a273c4e8896b128216744098556836b033405acef71a3211ec31d92a717b2304405a8aad176d02d66c7847a81530fa41a1835f1a5635a44db80a90446127c05a8ba3161a2c741b48c05019a06d4873878d17cd06d61af89b7093e02d458687091ad20fa41a1836901522e8c112907d167e00a40da8d2b259223342aa894b14aa0e9435380d314cd02d64db80b5093e303c13b8a57040a295c13b89b7093e02a401481b513e634ac1f4834317fa331496488cd05ae15544a589970ca22ba4003820328a1315e7a18061187f19048b54a579ad234ac1f48ff71199194605489f3290a080c574449f9ad234ac1f488cd1fee34ac96483e9119a155405482d7005206d44f983431296258c4cb89b5093e0b6c13b8a570ca22ba4003820307760f04222815a95d302a469592c905ae0fa44668555036a00a48ad4a578006456224fc70914ad08161a181b5015200a469583e9119a4b242aa8205141a16d416b87091ad20da42ef91630ca2127c5914a57815234ac96482d707d223342aa8029036a27cc6b483430882254c1b48ff714ae177c5744651815234ac96482d707d223342aa8029036a19446594c2ba7a21e3a533c0270d46177c533896295d319748b14a579a564b244f98343141a1104ac346519a560fa44668697259215540da89f3068619441028a0c874b06d469583e92592233434b83a5198d26de01f81b51ad234ac1f483432592233465c8c9306d23fdc66389b714ae2ba45938af116452ba61a183a517b6177c0698a67a16e283252bc003187e0e942ef8bda936f06bc4db8a57126a127e69592c90baa20541f48e69119a1a142aa8709036a35a41a18cb919260da47fb9163019a331c84e85fd136a187c32283a500062c3c24f8234874b15540da89f307d20d0c1d286511419295e69583e9119a1a140d7803f016a35a41a193bf14ce0da24dbca57136e34ac1f492c913e60d0c50687f92651295e4db8d2b07d223349648555007e06d41a18ae7163e2f3450683a58e9e20541d249b79a560fa44668685035e247c01f89f3118a0d0c4db93e1179a19741de86f10c5a350c21493330e6e4ef42d581bf2a1d26de69583e9119a4b242aa81af0e1206d44f98d69068626dc71d8cb906d23fdc16b85df22c6258c5918650936f34ac1f488cd0d0a06bc48f86f10c5a350c39b81bf24ea47fa4d8cbdf0d222faa49ad24f01d5242631c8e4c8ecb2cdc57f8c2a8ec7241c48284530de91c2e43d88811211190e3f09276835f06bc01f80b51ad234ac1f488c506864b24466880b0d0a379459a90230e16324c11186428e1700fc69583e9119a06bc59a88c51bca0fa46958cc515e62cac4668697259215540da89f31ad20d0c64982d712c61944506873f18ad0e964f9909d0ff20e92328c65d214a080c7a846439e562fb481685b5227d0e9682683c0835f1d740d740b5816a06ba102c2d726ae0812034c3a500d234ac1f4864317e62bc45f34643874a34ac462891b1a4d0e9605a8069007e11ec2e98069007e4bd46b483e9068650442e28edf00d217546fa40b5874a00fc03480b522e635a41f488c50686191c5f3962b0ca24ff227ccc7b270d0e961f48069016a0e9448d88c522e6191c6f243a59a56)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c0188a4f113e1ef45b3830b04aa32e421b8a09140a3b6466583911a42354252ac895141527fe91a805100a601d403b8079009e00c4527889f1256093c5a38cb116a61ef45b3830b04aa2d3c4dd8f7f16e63b645048cb88c1b0144029807500ee01e40278031149e227c3de8b67105a20f4306485b905a42a2328c5cf014313dc8134031849e2d1c04f8a5516ae216c5a980a11016207440f838516de00c490783f3169e2d2c12380f327b9028642d8b530142093c5a387e10616095404f809d0ca22dcc4ff842908e2282476c8f7f22062d3c5a58cf31415194642d8b53049e2d1c3f0807900ee01d4029804f00a234b465c8b4b140a4784665865093ff247caf28e890dea20f43858da504e9216e1278b47014224dc4ff80a114aa2d5c1278b470fc2216c4108385258630fe0f98c3e95b32144731873c90b724dc1278b4706760c2c12a9277151221bc416896f10b651dc5a74a558142093c5a387e1061601e403b807500a6013c02888a10c4a2d0c4b684f716aa340c5a98ad910f644845a58a551a5b0c2c12a8cb9086e46b45044d03867600f418c810493ff2d8c5b940a196be028411dcef116ad02865af80a116a608ec5b9824f168e1f842e1889713fe10ac5a788bf197a22841278b470c3e189c5a184e320da29624ffc30b04aa093c5a3809f013a11c45048ed922060e2c4508b4b067e189c12392d3168508ee1858255049e2d1c65c843714123b64881922f1de22d2c19f8b57048e228496994b281432d7c1278b470fc201e403b807500a6027402780a100a208ec4908b731de22d5c2e1862f09c654b49719371182a17fc3aa875316aa1a14a24882f1a06367211dc24f168e2d7c11d83851de22d5c3d4c62f09c6531c59c423b96be093c5a3833b1a5a2dbc3f0830b151249dcaf2896f13fe37546ca887b0f521e2411d82749bab221c2e78da5841e1e224ffd3732cde43945b98b5b07b627fa6cacd071af73c0c5a14d2d849e2d1c3f0881d238a34b42b18e171102237a696c30b049e2d1c19d8a8924ee25bc8e28ce711c237b4872888310f237ba610c5ab18421cca693c5ab097933be35d91a89973027c04e843708e12ba6632860109ca137483d964a8617226c1278b4715d22d9c1858e932692221c3ac87572506042c65a8d6305222282306ccef16e50c2e1278b4715d22d9c185928326910c2e1278b4715d22d9c306830b16e632e449b8b5319de20b49a44cb9849e2d1c5748b670c1a0c2c5b985b3197220b46778b531a3307b468c88a09a431b5468fc0fd2819346630f86f30e7533be21b8cef296132e61278b4715d24d245b3430b8b661f6c48f8f11107a3dd4440830a96c71fb42d98f750dea00f47a1833b108612f40f68fbb00c21ce2574c60d049e2d1c57487ed15b22d7c1278b471de2228444f8b570c3e189c3de8b430b862d8c659d06d255a138c3aa8a5895b32d4c56c8b73086e52c471c8a0495b32d4c1278b470fda16cc6598b6f12562b647ba8a0b08b61bd40e086351e9932ce1278b471966281c5028d2b1996228430f8dbf16e6247c7ba8a0b0dea2d3c39986851a95282e45f891f14161c744218f2c9967027c04e8471203e10a421b8b4f16e622fc48f871d240131eea638c1495d3093c5a3829f1686228444f861f15d218943de8b5f16ae2d8c7a185c310424b0c60a4b718fce091c1bc88891baa0d5a306ca550c1a2d3c44c807500ee014403c804f00a62d542208b7116a652c444f8a09140a3b646658f7f0f2e30c25b8c07500ee014403c804f00a622645aa8c7b16ae093c5a3833b114218945b84c7b849e2d1c03c807700ea014c02780510c5e31ea658cf432c8a208c6734a77905a00f2306c8a114ee10a443d824f168e01e403b807500a6013c028861f19622d5c310862516be2d0c44c889716aa2dcc3f685b312da18349cf8b532962227c5048a050f7a3b646658b6311da44843cb9103169532c644c861f049e2d1c03c807700ea014c027805116aa31ee52b8cc1149d2ba61278ae9168d2dc65a183a116e129de03c807700ea014c027805114ee22645aa88a114aa505430f824f168e1fb443d809d1fe2227c3de8b6325c62d5c310862516be2d0c91a912118f62dbc5a58b5307e63b242f2831c9317101c43c887f131650ac4704c7b849e34b45a34a7794ee228452a843716a6093c5a38b570c4218945af8d2d168529de1278b471142295421b8b5314ee2d7c574c62716860a7e1d0829e94ef093c5a388a10c3e295421b8b5310f221fc43e8205097e34b47a1942b29fd295e3f392e294ab225c5b9499d957a329a2cec99d0b3927fe04e80a10db21a2c78988cc936f1f846d9499da5a608e4075459d81e24b4c1219346849f16745b5807500ee014403c804f00a6093c8428b548137026c04e8b570b6e1a1c31195f68b3b167452a46a787e655ea2cec59d253e2d4a2cec59d2af652c41f18b4f086e00545b9459d94122814665859d0f7618ec7c68b7300ea01dc0288079009e014c12786519b7e2d522cec9c100ea01dc0288079009e014c1278b55013e026c4ff449f9c561a143ee92df133a50446f2424f893e0cfc3538b4b14ae2d4c1278b6b1dee2dbc1f989b72af6194450482231fb9093e3538b4b14ae2d4c1278a770b3a3cac5b7880b136d29de3538b4b14ae2d4c24f833f044629dc5b783f313fa) (ReplayFast.packedGroup 6 0x2cdc23d8b0f1e062cac01d8b330166227c45087bb0c3e17f40b4c8991dd613dc7388b2881670a1c32a8035166e11ec5878f03165600ec5998039006e1a1435d92c3048602cc1c8838f1d0a10a421b833f16362cfc93593dd117e4a2479187570eb205a489240b3806a2cdc01d8b3313ce34ac46488a11c6602ca1ccc5c3050f2c8c01a8b37050e0e62306c6f32505159619d87d52c7d11ee01d807b16650a1e01d8b33050e01ec5894287964600d459b803b16660a1c3e18b2f08f63bc45338b2a88f700d459b82870f7609dc01d8b33161e01347818b2b08ef16cc225c4f71b950e667658b0e86170ce47c842cfaa621ed2144c7511a2e567cad193ba850f00d448842738de24c1491c411d898a18f406e407d89ee1f6c60f8c2c80f71f6c27b863d020d00d601d8b3321de3bdc01a8b3b00762ccc48c89330a0e2cfc58f8b1700f62c9c03e85d3162501f648c8b3f12662c7c01d8b330a0e2c5c03d8b270b961f4413b939119b901ee4988b2b006e1b647c3403580f62c9c01d8b330f96224403e8b170682047459f905d13da3b644c68abf006a22ac4998931163e390c595411d80763a2c599407d80761404599407b80764eb459940359c4200ec59987cb007200d401b861f0c6e18c431f88a916562c8c5878c13023a03640f08b1708f62c7a01dc03b073201f403d8b2f0f7e346c589407d8e8e01f47778a7b1e8a417203ec03b0732346c58b8eef14f62c4c01d8f45138600e401a8037071e0e4414383490446018c6f38b1f086e005459f407b80760e6485e403b966e0e6401c803b06162cfc23b8b0f0c1a11943a3807b16260e8419d807d13d629e43d1879f105a1eec3de927710da1594597881d0b52533c139407d873200e401b905d071e2c5c1a4891d163501ee03e8039006a01ec01b87c11dde29ec4e18f4505120a1c1678329139e28041c8838f0692112a306c477161e2cdc3bc8b2b19822cbc77888a10c1a227a3bccb1f166e0c2c59f8897073200e401b803b0de2282c58d842b07221de44f58b3b14f2293a23bcb3706162cfc44b8477163e3c0c5958a0b163610ac59b89ff006e2cdc1cc830b167e00e41c889eb14f211dc44b803b0de2282c58d87791676293e923882d1afd1de601b8b3700720e4476c8a0913ce34ac58f8d4b11420f8c342861f0ef211b223bc39906162cfc01f8b27112e00e401b874713fe1bc45058b1b149e10a4a6796012452471c2d583911cce221459d89e70b6e02a45918477162d293e44b8a0b16361d1c01c803700764ef441687a314f63d145b449ff9e062caa493c703282d247644b88bf08020d4c70c890120cd0c2e185908516250c2e01c8cc1165e00dc1858391255210dc48e8b16861700ec01c830a923b1a9c58f4399873224723c5c78b0f1e22243aa8753070a039c1bf46a7872a2dc424fc7e1048e249a1ccc6a7093e2c5c1cc8b370f761f043de8b13165e091c1ca8b71124f4cf440f90108d4f249c5918b1f007200dc01d89ff0d4e2cfa4ffc399166e247c7788b2a924f0e6459b8cc1124e2cba4bec62f2289249e24f8b1707322cdc2e1889f11421eec30f92ad114f138c72f85fe893f127c59f891f114e2caa48ec3991223227c59b48a787322cdc6608b2f1e06228444f8ef1161e183630f87bb0f822c8c58985c31965127e01d8039061641721ccc919167e0e64597893312622c7c595882f1dee2cec3a0803900761e8c53a8a7915823cfc47580630daa1b644be8b26873318341cc8ef7126600e401d8d7d162e2c7c59d83f30f2229d46958d69093d0e661cc860d92322cfa1ccc39912622caa1ccc8930f22183459394110732229cb0f4399807200dc01d8fbf07322c7c353c43707220c2e18589ea8c1b00e401b860d16461f747df8399163e10dc6e2460d8fc600d401b8ec3161e188c7108399163e3ffca004005848e00143c7458ba28e09147c9430b94f235f2127c7550ea6296211dc61f01bb1f343a8889909ee367c3da85191bfe083c2c585cf2919027e1a595a8813b1f4c44a93c91c0222041868d36813718e48e7407988a6220c43e89212afd01de04881c680eb1fb493b40539dee2fba028c6a3205d0096018802521ae0122027c031004a00d461d4031809e00c45b5824f168e01441ce83a716962d0c0298b6f248250445ad809b16be249c68d4053849e2d1c0188b6b00a20e745a58341074e2d0c0298b5307e61a9c5048a071fe234ac1b48e29019a2d5c7948f5880a7093c5a380311a262daa027c04f00a3093c5a380311a222daa027c04f049e2d1c0188b6b013e02741ce83a316962d4c21b834108e2282476c912b2205013e1278b4700622dac3ec889116e6037448d8b5f009e2dbc4888e991d462d0c5a590b50135013e0278b5316e600c45b5891b16be03743458c6f00622dac1278b47073a2d2c45786a6809f2dcc0188b6b123a00c45b58891049e2d1c3ec8ea316962dcc48d8b5f01ba1bfc04d8d3e80630c2c5af823b00a2014c03a807700f2013c0188a4f113e1ef45b3830b16be13dc3dd824f168e18bc0838d7a86170144029807500ee01e40278031149e227c3de8b67049e2d1c2d9830b16a624dc01e8d1925050c2e4ff8b6f00a2014c03a807700f2013c0188a4f113e16cc3de8b670f76027c306830b16e6247c52a8865169e202c907430b80a2014c03a807700f2)) (q (ReplayFast.packedGroup 6 0xc018918892c7000c0188b6492bf00c48b144c7800600c426349518006411a4a6c003006240da4a3c003128d0036001800c928b000c4a2493f800624fa4a5c031000641ca4a1c003006241da4a0c003128524ee001893a923b000c0188c28921b000c018890c922300c4001896a91ff000c018894c90c7000c01889648ef300c44a546378062259a02fc03100bd183e01889628b1300c44a045738062257a269c03116c1130600180311c4d12760188c5a891f0bb4932447b8062000c5d7946515ee2f445cd900d180510565d88b9d20aa30221c0c38118010e663e995148703301c3a0820e865f193c92d420f841e301a195d2c30c822522184d2c323fd083e5e28bd5188a2e7a0f4c40d23d618220b4c3491789048ea1f8c0a82431fb428c40f9910248e201dc7570eb2042a019c397006600d60fa863d007645aa019c89f006a4cf40209395093a00cc20a80f909c21b2431e87bb0b5e0e14acf85190ada1d4c279853e81f30f6c6f2863d0b5e56ac27b87d31122146444384c52472436423d882d2506042430a86d511d63fd46dd4035872e03e401a84ef02d101e649095e0806b0e5c07c9019070201e401a863d0c32048c090816986ae0de20a1c77f20cd0486269851b0ab20cbc1bc40f9806a01c4020839701f2093409087532b3d04861ab863681f301e4019804106aa0904107821501f20484ad5413383920f52090c63d09ee22649d1947f1602223408488ff0e0d03e612080790c7a0104090887901f2184a090c07900820e5c70288992b5501e60198041072e21f444585cf06f2090403c8120824f2484b0081688243083c09095ab09ee4d92090c63d0212185407cc4f72b5501e62e7820f10fa221c090807901f2073c24c849510b24364ad5412190fa221c0f480f900f301e483340f98e0e51fcad54035872e00d444585cf06f208f49dd4035806618f41cb8f07006a03e4090814303d21c1c8108127026653f430c4143824203e401980350c7a0e5c18481430c3203b443f8879203201cc17282df047a125445481cf02e60cac3834309824203e40198f07006a12749ca86c90c7a01041cb81090e0e40842c48597024614641c0839900e60c240d1926909ae51721ccc39707020b9496e886886570f5c9ea412181f218f402083971f6a11741bc93bb049256aa07cc0331e0e00d431e8041072e13dc27784f301f20cac0f780730242185ca7e83992031048609094f7047a0e02195c39710c503e61cb87070c1e07a40e78143092a03b49424035872e03e48338453091e07bc039832b0069123e8338453072e248424c4309a556093207cc8970c7a3d3c68384f302d100d649084968067226cad7863d093a00fc2478779267a00cc48885cb272a0e5c01a88a9123a12f4184833f10fe3ed430c86d501fa0ccc24a8429071a3b6455f88ef01f10c261cb848f0ef24cf431e849d0066244401a88a9123a12f418485cb272a0104448857309822204ad195aa8ae74d0403944c180da1cb42b98681188e13049a195aa923b172c31e93950df23ed430993bb10f241ba01ac779267a01041cb835524d200d4ad5491182121bf430a40338c7a01041cb889b09ee13bc019886390c622a23bcc48f0ef122a607194f702851de602085cb113656bc3bc88918c7a47c427b8aa527461d64a7b47798b5e226cad7863d00820e5c3bc8143112214642778d532b55224602084e12b551de644d95af2b5601c403783852b3e13843e5878e891f127444d8041072e56bc3bc84f709de123c0718863a4d256aa247c4ef06ae0e5c9f581e909e612f419984ef06ae13dc44d95af03de01041cb85af06f6123c43783852b5503e607c88a08ef356bc44881e90b9618f41cb87790666218c2d785210a32049c09985690c3221bc24794fc90c707bc2e5863d272a0e5c99e86d300e6218c1c094fd1c4a08f430c81271dd253dc80b851e90c7172c31e81330242147c30c887b10f2568c4f18862912307a42e5889111521de6b3784bd0b521de2454c8c106a610041cb844d19ae49cc15c82bd2b420dec0b785af02663b049cc489191820d4c20084ef09e612f42268cd724e60af40b747798b9618f422e86150066049c290449d953a105c31e939500820e5c3bc892d2be612744428e252776208c2d788e70ace224480493611922073c72648918c7a07a409981210a363f3427987068f970854071875304991de620b88b7093918de071837a893b24b48dc8dfd0c110a1e324828688f72af4695889f119a4912184c44d24e60c2424a4287850e47f21ccc23d01c508ee1ab888b0c9208ea143c357111608ee0788950807716cc9cf849d006f1bbc37984bc806b1d6444c84f71b9a1ed2001c037162600d459582870c82000c58f803b16660cec49b85b3007a4a0c0f68c570073439439d4035806e2c4c01a8039166d05a6a7d84bc816724bc658403988f63c0c5874003800600de1438035166e00ec59988a1215a2cbc271823a80070a1c0018b3b006a2cdc589847b161e3c0c59586bd00762ccc44f88a10f76187c0b48e0e80072c4c23d8b0f006a2cdc01d8b33007200dc7818b2b00062c9c01f8b3f086e0e4476c8abf1aa21b5403e4003806200d459b8b1308f62c3c1cc8003158e02cc58b905d06820fcc4f38d2b1ad223346178e5b1ff2227c34a82d70ed639da059c287006a) (ReplayFast.packedGroup 6 0x5126c4cead113213dc37e944e9a230b7c7c946c58d8e36c20bac6c51f261acc45d841102ea313a5adc4e31b6e221c1274acba2a634d2538c8870bf928ae3f685af0a4528964168daa940705040c780ca9237012c1cd91691b9d13d627a96108fbb1f4c41e809d26b10e8e50183a3172e1f745f58ef717e2246c5d58a25179a501c8ef4a2592362eac1d18b970fba2fac1178ef717e224cc5018743292229a45388c8d19d2324c0318451144a38fc5f6491b9266246c3f4927e92372f343f48a2b17da3bdc5f889331232246c5f483a3172e224c6c48b81159600540314acbaa6a3a6a515cef70a0e2fc2501c7dd074624cc5cb8beb12321efc860493380a64b7c5f4405392622f6c4498d9b016a226c0298bf112662eac5e687dd17d60e8c5cb8aef19522d92499cbcd016a226c0298bf10a0e2fb41d18b970fba3d845f549319136014c05a8bf10baa1c246f287dd17d60e8c5cb8aef253e2f345ad8bab02d63d845f645018f7e42ac14243a38746226c02943a38a020e8c6f2891b016a2fc45ed889315de1fac49894431d462e045d580d90c764a9c5a38bcc8dff2574486450191261bfc44985011b1a2eaa280c3a30d0a2bbc9208f5917e203344998bcd168e14021d1c89307462f6c37f8a0317560e8c5ed8ef70fd624cc48c893117e22f3405a8be907e638ac55b8957142a2e0465488b2942b224c1d3965094070e8c6c78bda87470e8cade8b8087470e8ca8947e5a57e23b21d1c89315de03641d1862317d21fbc48d8a15159602d45e68b4717e10e8e44d83a300a62fc21d1c0d90fca17ac43a8d11074656d41f98bcc8fcb224c2fb8ab10a1e38ac5e647dda17a1f744998bcc8fbb42f42318501923202d2231c46511262bbc77b8bf108c62e5c65487dd0a022eac89d8b6111da0954416928c8fbb1f743f28463172e3bdc5f88bed1d86377a3f2d0bd12621f945018a2b0fc9377e6ef8baa9e0f2b347ea4ddf88ca2bbc654825f16c128ae5f684651952170c3188463172e097c44994151db23b4c1c880fd230618623f2cef711d22e045f481e117e22f6c6f295cf0c462eac0b58bed08c63bdc5f88465195228ac65344639dee2fc4232889315de56243f28bab19520d045a38b5f019a377c23147e58fca0e7466e4ef586a6494220fc19f083e0dea779cce72ba93bbe67393b29dbf43647568cb50fa620fc9d544cf899e526a564cac901453b3e41188e69d831f7cac54ea985660abc5b44e998c8e220c44087e3255937de6048bf7170e37dc5e94e938b26119a73bcb7d17062e1c7268b809ceb1a8438a44d18c960e7c2684e6d943e15ca2c5c7e70b15398e3f38feb0b171ea4686858a8be717cc075439381e60e4a2e3c7030b8d393612f88aa9c7301c48c94e2786aa1d644464e259b4a41ea70cc08b0bf9134607884d1268a03aa702c50b0779380647282f11f2537fe2e1952c9bfb137c83d4df5a81653426f8c0f107361924025938925e605126f7c6c51046137ca574de797f21b5436c8df31d522fba1bec0f10736091c1be4dcd8d0a47fa583c4e5160d22ae7218edb245d0a6e271856b0ac60a6c8a340f5912622ac4988f8d01e9372e0368e7f05ca32026e2d4f7028136ee443932501d5369636291bc9b2b22046db4d7f9f260bac6bdc7df228d354e07781a29a7f07346614d2d8c5e383a690c7530eaa038a68dd4c720c52c1e40f878e816f0d0441c883b15622aac76c8ccb113e3c0c80387970f26243495489a3130a02dc08149bd937a2c1a68cc2390749344e55f8a1107961dda663c12b1191180e324860299733f4c6064cb3997a524a658c8c10ea61d549bf4c9b80aa2afa648c169152d057e442888302bd316e40a88130ae5315e8448b6898a719b43348a590d1a183a189c4bd010e0c4c8b74c3ba9ee185a614cfb90ae51e863d089e698270fc46f84b3f94a22ac455f86670cca3adc59f4b7385a63b640074b6f868255a24d8c93b0ae511ee53a8a791a562b047398e9d082b24442b94225936211ea04fc41517fd000e001809e806300c4112476580621d925b6c00300625372004c003006200220f3c0030062079a5aec00300622d723bec00300621df2153c00300620a9a5b5c0030062444a5b4c03100064c525b3c03100065932142c00305091296001803109492d96018800324252d8600180311e6d2d7e01880032c452d6e00180312c0d2d5e00180312c75020e001803101052d4e01880032079142e018850a899300c400184c8830f00c40c3422b8062000c1154b4f800600c487e4b4b800600c49084b47800600c464d48f7800600c447b47ab800600c43d54b43800600c48064b3f80624a521b0c03100060d820bcc003006205e2119c03104652cee0188cc6966f000c018923e9667000c81d4b2f800639b2595c0310006558a007c0030062003a593c00300623bca591c031000653c21fec03107f92c7e001803129792c6e0019224962f000c01890748dcb00c400186e485ef000c01882f6962700c40018c52961f00c40018e748cb300c400186589603000c018904c85a700c400182d295f3000c0189148829b00c4001814c958f00c49804a9d80624bfa52cc0032149293e0019190845b000c018822c9403000c0188af8909b00c442649ff800600c45b649ed8006449a4e1c003217525ae01890ce92cf00c4001910e92cb))) (q (q (ReplayFast.packedGroup 6 0x532c87a8aca892b12544308498884f0d1c0ac43ff816a4b7c02983f300ae0ffc2e1842687ff02d496f805307e6015c1ff8427a8222dfc9308d7487ff4b7c44987ef016a014c1f9835f07fe562c0958d8287ff02d446288930fde34546a0835b084e10a49e3845f07fe1eccadc86d51fb6202c9db812a87ff12f4383861707fe04a42fe85ff23ee335a029d2df06be015c44988c5179e2f2c5e98647255e02d42bd95891a2a3374029457b86be015c5e586470fd22f4c1d68bd10b864abc5c987bf18c1014e1af80571796191c3f483ad11264abcb0d80b5179e0ea46a08d1506b6014a213c5c3084e17f42ff86710ace1b3c0ca8c5080a70d0402b8bcb06be014c66343ad8b86138c1d6952c80a7170c05a8893155634ac66590491ab23f1421486d500a619c42bd4cdd8b861a148f98f1d0bfa2304a774ca594ea2af48094c6197262f4c12f80b511264ee46b786d514f6185c7a290a696e3075421d94f2967f10dc5a38b73019a16d42fe4933886e2d82498c003146116363ac875701c6163200ec01d29ed015e96f805689130d04244484f825655ca3ebc02b004e17ba37fc6ff008d19365bb8d291725015e7c080568aeb48347154285815e05ec0ac422582b6057e4c9891c825b15d438b405782be015c09687e9016a1754a0883a30db218ec91382251d860a6436c85b70d362afc55e8ed91a5627ec4648af10cca199c16c854902fa0a145e995b1174d0a161f9843715be2e3c5d88c4b050a183a112c8c50c760894913805702be04b449980b50baa50441d186d90d3619340318fad23d237dc7bb8349157e34c45c9464d8db216dc34d83b305322af469589fb11922bc4332866704b60b642a4817d15ae2ddc3078e77050b14bc001425b9586298c55f85f70b6e188c6bb85e9194a3ad42a98ac6844b18ec0af8057025a1754a0883a3016a231412d8285253e0892142c8931ee60e745e8425b82be04b431d80b50baa50441d1889304b636041ce8bd284b7057c02b812d050a18ec05a85d528220e8c36c85b70d36224c3a0825b06be3dcc1ce8ae716fa2e4c59f8623296e17dc02885eb165e035c307439d82563d8a1c3c06914bd096e3a0815f025a02d42ea941107464a7c34d825b16e10a163f480b50baa50441d188c5070e3b0c04f82250e821b642db839d11de3a7c142958315e10a163a083f307f22e4c1a0822f141a0a121cec69b111d04b602b812d0ea21f5c44990bd09ee42a482f87b5109e54c2096c7d700ae057c05a85d5025a193484f83a3105a04ac42a405782be0e7434d8057111f2af4034cd2b198d015e034863b02be02d42ea8057090e0e8c36c888e84b716dc34d825b2a0a2df2447d2a7053101a62ea8057090e0e8c2db8c6106be0e740af80b50d36224c03d825b0a1e223c6f0405798c20e740af80b50baa018c0348abd19ba1b6402b893099bb18ec05a92a71f5931861ce85d500ae1fbc67083a3112656240af80b50d3633645b8c6d916f22e9c8008eb4873b057c05a85d51126486c287893318c201141d1889324361a6c36c8e43157a2b0c6958a6315e23ad41ed8b79073a2dc2630c8930a1e33645d3493382be02d42ea869b008a0e8c2db86d904b62df4aff862301b228f41a094f9199656cc23dc7f111d5096e34d93811c5507f65b88f4109c24cf20afc7e919ba18ec7c680b5253e2f3c57985d5112610dc12d8bad02d649741ce941117ee2e6497383a31cf624cc439815f110e07f45fa910925b223b20fec5d50eba1efc4f78b4d296a570442f883909d211ec6d4415f8fd2337412d8bad073a18ec7c685d502d62fdc94f955512660d2403188c50baa1fa431d8f8d04b62eb40b594110d9239ec05a929f179e10dcad1959f24d601cc0af880b2c3235c20afcec319ba1e1c3c484d704820dd40b2959702be07f2499c5d50fd218ec7c6825b175a05ac66e839d25ce2fdc05a929f179e10dcb0b8e6484b71fa431d8f8d016a4a7c5e7843715e61754449835f168e0d045b08c612b12096c973460586a20ee449f88f30dc62472231c52f0a520abc4d843179dee03d211bc941139103d611b955b0c0a2e2c23180f517f608dc7c086d5062e43aa231c2370b6a4d3207acf371f0230445eb80f5046e05ac5da84631b35181679b8f8117f62f5c07a823702d62ed45f2860512663794875950c9e6f58dc11bc893243e03d4a088f8117f643ac5f289330b6e30246088cad068218ec3f48893176a3dcc76182369b375334aa44d77957a27ec55f85f70d2617ac0bd866690c7218c0f240f59aee224c3238d9b0fd203d2796caf90ae515d62ba8f29922252aa431c86313513c4e713808a9e23017c51a4ea38e824f3c71e4d77912656243f48ba10c96118c6018f8111264c7cb288cf7073e2ed42e187a1269a30223d0c3410f42312a302cbd71f0230446bb8be4846f224c7b88f8101ea18c4a088236808b1f8c2e580450ea21812231c8930fc63dc47c0863b244e33dc07a84630b863a6e2718ab9849e4ab2231c89324662ed41a0958917423e046088bfb0c76489c5eb8be5161a2f1c243846321d639342db954918121cfc55c4d77890e54f40314c379c8a35dc7424311862230da2e6c7530b9a225c8d34e3f8ea612d43c3435586aa4a426efc9c71239373e2cd856c928f034c06d89b084cb251c132459988aa16626c7c0e529ee) (ReplayFast.packedGroup 6 0xfd41f98bab14ce2e047658bdb1e6e2e5c2a8833110161c922a8cbdb07462fbc3848aef11921a144af8feb0aae15445f592f717d92d86465846b10160c7c392c8670e4a21a24b6c763179a25b45d58ad982f248d45de496d87462fbc3b18bcd12561bc45f981330daa38446a888bb157e2ef476c8f7f113e09540c7896d13722faa428ca851011063e1d18bef0f861ef45cb934917d904ce2cb885102661bc45f941338266063c5cb496d972e1d8c1d18bef0f761f0c3e08beb17da16cc40e90a12ad6209a0c7c3a317de227c3e08f6082671d8c5e6896d105a1b540998bbd11d657b45628957031e2fc41f190b308d6202c18f8e48831f1d8c5e68133177a05e45d5818f137338444409384831f04cc5de83a317de2fac3b18bcd02f22eac44f87bd1be23842099c96d0daa20b43b18bcd07462fbc65488f1157e361c3dd8ac512ae2af45428d2b1fe2165c0c7923517e222844dc8beb280e39a43a1880525060f6c155813293731e44577875d0ea210b45d58e3306a64ba2216c3f316c20d044dc418f87462fbc4748bed10960c3c18a889f0ec62f341d18bef105a1ef45f592351c922fc440583851ae230bc3428bab15b2063c216496d87462fbc44f896d17d61ef47b0c60d17d925b61d18bef12562fc4450889f0e3e00dc4208bed0f822e5c7f58bdb0c4a2e04533896d1755214618d9536904721444298937104636c467386c32c851d8e3b18f6110a2214c49b83a317de227c450861f1eca1cf4888873b00c259027b2cf610ec60e8c5f781f303da0e149418f4c9ec324dc3b183a317de3d0c5cb8d870f822fb494181ed1ec247244504f6187462fbc7a18b971b0e1f045f687bb2cbd3d5e49b900b1de526de19d89b69ea30d0491d4a458b661f7c4324727889a2912229c9370b5616c425e933d29f6114c19987269e9b2fac3de8bec9e6f0e8c5f787c10f862fb45ad8bea9e4f0cec1ca84969cef0594530476387462fbc44f83a317de1d8c19d8b970f821f0c5f690a917d51d8e3dd8fa68c0f2254491860727a61d8c42384bc83fb0e540fe4df187322fb22abcead196a155c8ff44d981d613644534cff84720ddc07585fc850f07d43228cef267a0a1a61bc0411237192448d8df0964b091c69891208a6f0ecc5f989e9123e1822180c435123909ee1cd87e70a6d05e61d18bef04f62fcc1d984652bda275479f83dd1e423584112846d02f22282112c3dd068628245038ff113e60da41dd8ec5060206cc057817b044905e61d18bef04f62fcc1d984652bda27546b08f3f07ba082461b8179140e11ac17d81e682f30f741a18d6913e60da41dd8ec5022e0c040bc49d587ba0d0c55f8abd158a3fc44f989571c760da444f83bb1d8a11b4035846b0502060417a81a713a909ee1d9827b0daa2c943788be884f70ecc13d81d307462fbc450861f186e2fa448f8cfe986f1c3c592427b87462fbc44f87bb07660d7c2328e4521e630dc5048a07019a03f47f88ed9015238ec7bf8bf10446095413d88b7122627945cb8bed0f7a2fac40e878f256e55c426b888711121d543858331240e032a681c9cf064d2c961d18bef177a0f7423288a11e06227c778861f17021eec5ed85c3164a27646658f2117e63fec422924317da1ef474d8bea964b170c1a183a317de0da4066914517d62c943de807b17d925b61d18bef15de228444f87bb00f62fb44b684f31cee2fcc73d8bcd1a060a7a73dcb6d1fe23b6476485db001d39de2d9891f0de2593c6f181eb0979299e1d18bef113e1eec5338b97009601ec1cd8bed26561ef45f54a6787462fbc44f90ad0f822fac5338bec9c3358f4941476789961d9c0018a969b0f0e8c44f8bee89f3302c01f8bec81331f343a8889509f242a404c81cb04d213dc2e7861c94c30f541e9887914c12d6e3e687511bfd2c168cb8a5307ad298629982be942b1d54a60495181d617ec2fe84df01d201ca453c0eb1c311e8619d8497159e49dc0e092828e3b2254946451f809a224c3f18b051d32191c27192270a3e0ea42e184ef114e4e3a30dc3850435145e3f58a14870729845588abf1b0e1c4c46488cd12a2153c563421b8c922d6a10cc9a31295083e57f8bb307d223445588aab134627c42de85bf077a52140aa82b516d5073e30d8bc50d8a3e4c17382eb039e2f5421593351a6e301c5d9820f108a35ec5d98bd51802094c5cf957104ea086c10c8b0a84a742fca88420fa646219c43587df0a2e1fb460087a1173d073e7c982eb05ce4cd430d84290d8a2f145ea82530e3a12f479381cf13ca0e0c6038747178a399c10782552ae10e0e2da889707051c762148bb3108a4d8443387ed0fbe1f4c28b8b9f1802420460387a10b6a311230dd3112619182644b96010e3a12f4833959083d34cb401f8f5f081a0d4c74b86090c3607a49e1839b2581378627b93769b3720b4941901b0daa24226c0c81d21421f2412495a69aef4a845f14c9d993a29626bac26308660e2a698cd212719338621b87111c8e3542388cac512ae2284388846c99bb04ac617424b8496451a66dc339286532c63aa8889159a092c6588e3898c31f7c27186410b6631442918245009931463ef84e30c8216cc9618c7b25312b2e7818bf6955303b46908c808d1f14a4347866490c30e8466d47ef8b6645ac3f4d2c51f2119c619d8aa88af707d435e864519de)) (q (ReplayFast.packedGroup 6 0x14c82284871fde2f6c5758be1172a2f7c42a87bf1c7a51ec5ee8a751ae60d845d44053827a05ac05f80e9019e490407a812b0c62170c82288930a1e145c68480152a5202d474f80531ae209c405b86850a4a23045508680827b03a492080f50c6205ac449850f0a2e0642074d2df052612045e58487016e2f7405f8ef7002a03d41ce80b4817f4a7c07480bf02d618ec09e8ef719b203d402b8ba9032300541ff413d9c4203a405f8487016e05ac1d4813d25be03d46f2805715d62f845ca8bdd1796005405a8fef10aa49847e28e4d102a3c6c55e887506960d341fb89fb07461992074c8930e1a02fc07488930c7e359c243889b24663bdc07a8de500ae2bac5ca8ba917960d045a1801512bd03a6449863f193102fe44980bf003e1d4c26e80e909a22a543f1908281d302fc26e87530b86224c3188b390bfe4a8c74c8f6c817f170c44980bf1d3232f2029c16b016a18c42e1889301d2360c02940e9aa5221545d640bf8b8602fca24897c817f02fc1ad86310b86362c065808b01d2039483c8a9309c61f8c77b8e990e4606443d9851f104225b20c8cc151c721b3c14d8925049502fe2e18191017e25f20c8c1910b86224c65e88c1038a006c0e48d8a8b270d04599416b8e3e05ac2c985d3110e2c54b1b93908e3f3afc0b545d3827a141e28380f48b2705ac8db87d902d6564c2c990b514ca3afc7758b5b1d5a32d46a08881111200ec2e9962f28ba2f34aa78f5919ae1c7c8a74a6582d61f6448c90b48b2749040b5c16b0527015c18b416b862e58dc0b588bf11261f4441e8aed12322994a9d8da126b231bc436859305261b320b5c8c52c6e2f2c24380b7016a556c5ee8de51c862af4695816b1c562ea2153cf1529220f2c15344c9899224725f7cbcb1752571c60984691166037c4bdc97b02052fb64c18d3297d30c449be83d4924b15ac4924bcd81d618c47734191832206547ac4baba08a04ac5fa8bf717322e5e3df829d19492e061a181551346548a574c1d9087611b2527c02700520dba525c063178926c672f817892bf02d460743a38a5e14a44d8424f9142189c03d8b8c837b41b41ad80e529ee0eac06581bd1495063e19b82f08313153438a857303120fc41b441798c022ba42728785295904ce2c4928e816f05e45d58a4f17e2063c5e683f307462fbc4af813317d22284670813317d20e8c5f78627170205e45d58a4f17e2093c0c78bcd12be38ac44f8f37172e01ec5f980b717d92fce0bc8bab031e2f345278bf107e60e8c5f7895f02662fa46548bbd99c24a72527c3a317de04cc5f48ef11e06227c5ed8b811e6e2e5c03d8e631e9915462a6857282f305e45c0813317d20e8c7818bee88d302c460d417987462fbc0998be921a205e45de835327164e0c2b3926b1c3e2e5c79b8d8682f32fcc5f8818f179a0e8c5f7813317d205e45d585510c42189c5ed8b810b8630dc9c48b9718ca42ba163c431149e11a44c98589058e4602388c4310e22391c7904bf3831e2f344af843107462fbc0998be917d70f8c8cf88ef0e223dda4afc24f0b862fcc5f5895f17560e8c5f7813317d23c0c5c080f122be22823c0ce5f0f02519a7b2cc651fd509463a881ab0f9a09447f241e9922607a25f9c13317d22fcc5ed83a3223d3d8627984bc97e70e8c5f78bf31f11387e078867e97e7257c5d583a317de04cc5f48c371f7127a63ac8e1e92bf257c5f8818f179a05e44f48f6117e537063a98dc09ec3063c5e68179177a244c3044e9b868e25024afc24f17e60e8c5f7813317d2257c5f68f6117d615446c38f030b86187c3dd8e9b17013d861d18f6117dd257e0c78bcd118a0e8c5f7883d1eca2faca03944b11422e5c8f7895e9ecb2d6c127c3a317de04cc8688be8831f0e8c5f7824f17da3d940998fd3031e07341d1824f17da2fa45f787c90aa2361c7788fbf17b63cdc5cb4fd39b0e2fac0c78093074604cc1278bed17d22fbc3dd87c3172e04fc7dc418f874604cc1278bed17d22fbc0c78beb1b0e1f0c5cb807b1f71063e099818f0e0e165c1278bed012a226498c418f849e2fb483388492152093c5f6906710920e8c5f78beb215a361c5cb826b031d3efe30f84f72cb53ee67818b809f1342b45cb4f659142257e0998be907462fbc310895e9ec31ef46c34e69916e049a48bcd35110241fa2a5c8b7122e152a68fcb5129ed299e1008234849f347c5ed85c3074604cc5f48bef1142187c3138b811b0e299c3de8beb09c6093a6f8c8bf024d347e1d18bef02663bc45f44b6188020d4c1bf837b072a0932577caf91861049e44b8921024e419c4229204824f248444b920b024d2b66120903282eb1b1c0ba4a6787462fbc450889f0c3e1eec3de92ad17d526ce26a84c28ec7567c935453d82564a0229bc5b30c6a3eaa099c3a317de04cc5d588a107462fbc29e862514ce2e02099c13317e21d8c56c8bcc82671d8c5e68179177a14f40998aef0aa214dc21b8b6d1cf63b645f68d1f1ca91c964d982348a7b2f6c3928bed07462fbc44f87bd1e6e170c5f58b970a7a1ea41c2896d25852546075936f12a125b63f393b692bf3ab45ed47258e4a2f6a3eec5b3123e1f72392c1331d59155e075936f114d15461d188a117dd04ce4b68bf107462fbc3788bf30ec62f3401b81330daa361c3dd8ca91aa22afc55e8ac5079634ac4ab8b6107ee) (ReplayFast.packedGroup 6 0x170c4be4939917e4c4a38ec39b1649182645f860886b320f438e417586b205d2484c6f31211115e45f845692531d548b742698eb209a2044c8990111249e6d895e292331d4463848ad94b6292a44dd4e90751224e99c839e902f49141e747eb9fea257a3f1cb3d07390f161e284228fb3135c8e0467b8cf602da341c683016d1f4610d8ba88eeb086c2718649298e2ce41c240b191de2afc56283cb1fe23b4c4ab95ab08be1204211839f002a121c1ce83a91cd640e43df8c131d7208bc3ba8367101e43fcadf8573094602c449d47b390d2219419983fe8f5753dc61e40e1a9ee03823b2c89f0e471ef4b14471f84c2270a386c3dd2769005600a911484a70054129420f802a083a0e7c015039d1a2600a8d768ca700546f3464d802a32e2325c0151921191e00a944482d300540b4463f802a1d9231dc0152101008600a80208c630054a544291802a0a422fac0152ae1174e00a8f0e8b5b005486e458d802a48522a3c0152a21147e00a95208a2f0054a11450f802a503a283c015206913e600a89288583005416044d1802a4ffa264c0151e0912e600a8df2876300541d84487802a2e7a240c01517f1117e00a8afe884700545ea43af802a0eba1ffc01512710f3e00a8c0c875700545f143a9802a2eca1d3c01517110e7e00a8c06873b005460041b3847250f205cc6650cd606cc05c439188ca51a444f82c30f7a2f0499d808f21223a1418e80cd01fa074c1d54317802a1194a0788cd15623fc45d98c070e822bfc1a08ef9134608a4118831714b2077cb12438189e618f47a74373802a2f8c2db81af802a0e0201fcd2b007e02dca348cc5177e06bc5d64317802a16f42df85b710ea2bfc232940f17663c9472d8b33045208c40f0829d94b2589207ac0f527150a6e6048cf518050a6600a8c0d1802503c7434293802a303463a8c00850316b428e4279868e0e8a070c0e10195092e9de89270467211425e4215802a2bfc5e2815702a60e8a0c8c0150b8617fc1bd837f0972085412194f7076103ee20482b92ac103d69c185671c3e4b4c966926b084503a6602806397fa257c44f877b0f7a093c6054045869247d200acf81008a005403188930c764a9c7b992df161902d66a381c480af2c040ea404581f602d46378ef701ea03a401f80b70d16015c022801500c608cc5d48bcb01522b744f38a0703223dfc80f83a704f22e52119d2af016b0054031804525be2c3496f80b51dee03d402b801500c60114074889304662ea45e580a90862281c7578c19016e172c31f8488846702d400a8ef71a2a03d207dc0151dee03d402280e90466092c05a80fb0a2e0b0c31892fb07fe3b5a07dd2df0496011407d424ba55e08ce77b80f500ae011407492df002a018c44d8ba9282237945e58d4b016e2ac47f8823312be064432989191dee03d402b801500c65824ab68b1117bd08ce36c8f76808b224c611804482d700fc05b404599b205ac96f8ef70a3e01140c8416b82d603a400a806304662f4c5c38ef701ea04ac96d8d2909f108ce1258233016d092e0b592df002a018c449803f19d63bdc2e280b51b1a191c07a812b23d20d248248d2b105e3994940910c8467336432a816b1dee0644957801523d24b7c05a80f500c60d2407480b70db237dc7d696270c9908261ab8fb509de34fc65141d598a61a2433441c5900a3aa4401419181ea015c96f801500c6511cb16413d91121632074c0e925be2f3c09e8b99021e2bcc00a80631dee03d402b83e317ba4abc05a843103222fdc28f92e706922aec97d8bf51cca0c9423688ad1072075440b87aa832304f46e980e9021e0ea40b5cef70a0d04f618b92df002a015c5ee86310fd63e3468a80b481d33bdc07440fb802a598a074d2df170603d409e80e917ee03ec02b8bdd0c96005403187d12cd504f696f95bd170503a696f80f50f220054074813793ce17d2074d2df1706015c5ee864b002a018c44980a928422eb2067c155077d02fe1a481d7020210fc0aa838f1db225c204fc13729b5014e6ef82b6802b05ac44980bf208a014c77b801501ea02d409580cf0b8618c494f809f17a2549c9f28b9b17fe10dc3dd825f1ae223b46c18d231ee21a1455f8baf073e2cd47ac8ed311820dcc95a87a2813f4a7c0678631017e3bdc07a812b002a02d4029816b112603a409e8bd3013e3f5c41b883506a606443dd8f711d862eac5c38f6303c202dc46087b32b720b1420486d52cde35448618cd715861a8434f814b16aa04044bb419180a6005405a816b01d22abc94f813d17a620d441b8fd71dee02fc04f89bd01ea033c31885c302564114449829d13ce281c55e904926163acc14c834d0daa362c07e83910322313455988c90d0a3d64929927901e6119c09484df0aae117c1e7807283231dcc3b8827908e2060c10484c8827b005405a882f01d34a7c06780bf1dee03d40958015016a014c0b5904501d204f45cb8b92827b03a477b80f5019e18c405f812b02d6005405a8053208a10dc5a68d7111da09c456d8685157e2af42a39253167e0f2c6958a85098a232c56988050eee062c101823281d33bdc07a929f019e18c42e180bf025605ac00a80b500a641145e9809f173a3f5c6b888ed0d0a2afc55e8ac524a649e41e5829d12ae13145c3877725be0a048948baa819f02fc77b80f50256015c0b58015016a)))) (q (q (q (ReplayFast.packedGroup 6 0x257c211843109021b6422f880f10220d3c0588a8513f60ecc3ae858d0e86202c4048c0705660ad4342868d00ae07544728589094205541db891d041615bc83d853f1bdd0d3e4fd89f30db220d441b87f50fe6235c3468589123a05543368875078502c6058875d0b1a23544418a8513f605044af842308620ecc24086d910221d0c22f88f1158a255c1a78809056a07541db8c0104150d3e4fd89f30282257c211843109021b64408874308be1fec606908908ae197c1e18351069e0e8a22bc48112be1b64211843113e630344fd83b3019f199c5f8901a8163108c0a0895f0eba1634408880f0e86120422f880b016222ec25c88b9149610c406788e70d0a115c4f989fb150a235c60387fb20a2303643a86630785301e4048665056a16f402b48d7906a20dc3f9866902aa054c20a40cf92be108c45d8a4b117212e4441848107b6235c105830d08622044407845f13e615f42b980cf180e23c2067c7f5019e2be2603cac512ae30069c48bf9999e0e9a483c46f05660c9a2bec9fb13e642240a9943a8417257c2118a4b0862204440787430902117c1d483430416115c4f983bb1d8a1fd432e901a88af257c2118a4b061a1202207c4fd0da1082e218820b061b2af468240b188461d742c6814112be204440787430902117c40588e1266a237c1ed83a90d0a1acc7c986d905ce103c525843104162af4478882d0161082e1a189f313f60eec76284c1056a16f458040b192be219c3e987ed016105063ae858d101622dc48981410756019470e81cf1d2905060b5875d0b1a244c45b880b0baa16dc22b861f0522225c09386092c02050479e890714ca419c043830d1bc2219c3f681ae828322dc48996010c12049c44b8845107a419c25e81af0416341c084804b0382173c74a8e97028e05040d0839b2575115e240816b0d0e1d742db858d122622dc408880f0e86117c22b882d108a20f4421839f097a225c38281270c12082c2118a4b02d210a4506954b10ee268c53a8769099626bc5288dab1fa215f45808e051431115e48988b708ae1b5479e4bf3810e378222bc48102d61a1c2db8913116e2044407874308be202c44b812708ae241c5328a4b08b62f8c9b08a5f212d2fc6525834f04292f8e4fd8be30a5e19925f1c9fb141a46941a78b0095fb247c7444583922634da22ac5831d69026e22a889515fa2eb45058ba5123e20f404d8ba70fba1f4c2d989bb10ca21b45da880b063e483a5eac07b16f12bf622a883d07521c244508ef11136490c5d4445588aa0ea4410cfcf17611e760ef801088ab2ec422a8bd515fa2f8c30d8ba88d7f1d1c011879c8c37208435f861a9043318462888211af52f8e04d8bb528d21d1c0b582c317552bf65ea891f174a1d1c0b5809b174e22dc40e8f1f15fa3b1c1738ba90b6e31147248b8e97b7207478f8d7f05452f561d48bad113e1f044508ef1171e226c3ba8ba8979b27ec4ac902d178b0d341d180b8976721ec6db49239226182222acbb107522ecc3e08b8f114211545d48ef1175a1f4644b8a0a88ab187c3ba8a571416226a04dc09b075211545d788a1113e42b444d87bd171e169e03d8bb088ab1154440812688ab1f7c04d83a911422eb41d486211bfe2ea219acbad0752226c31087d08137026c5888b8e81370ea404d8bb312461f045d885b3013a1bd49aa409b8de211548bd86350f32169c279809b25c20cd25d9c89f07512eae2db920d15e12e7e1a191ec972f1f4c2e78890827b1d4409e4b898c3e108c03d84f716fa307cb2d862708ba07345e7803716e709acb074b55917238425a9c1f10d5e1cd258ac34916a5061e3df818680030d1400048c38c6a2d5205cc87501711e863ea87a0841318bc10442898f9a0a2210ec06d043905e67ec81789053226458a46cf917620a232ac6550d9d1c1e32a88c28da3195438346cb8caa1b42364c6550d95006e32a801a82e719540b946818caa1b2229dc6550a7514fe32a853e816f1a0405b46798cf202da33ec67d016d05be0b780b68d631ac405b46b58d6a02da35cc6b9016d19de33b80b68ce719cc05b416782ce02da0b6c16d016d19d633a80b68d671acc05b45358a6a02da35bc6b7016d1bf637e80b68ddb1bb405b46e98dd202da373c6e7016d1abe35780b68d5b1ab405b46ab8d5602da354c6a9016d1be637c80b68abf157c05b45cb8b9602da2e2c5c5016d22e645c80b69183230405b4b5390ea2d4a5b1c7bf1d45096621b8b72830f002c12c402187360082000c001030d2d5648f8f488a0718f4281429b85360f3a1d6c62f07591e861ca87a09377247c4dd4209847608225a5cd89210d224603d889085131c74144421d834208725a1c633190d2cfe047839c967b2a041d54b35a8360f3a070c5cf01c106d632081b48df7226437d45118fc214420bccc6502f11a3e2db868e928f01c47774519804e251a03bcf3300ed0cbe19785188ac7158c9ae48d9881a2362115c02904552cce497915c827f1f6c09f402b80562d2a592c0711b311dee3bd895e87031c0c1c044f58fa613d2189c75506252c563ab9362962324845b148b1812222c257fc5c31ff52bb64918fba957718bc8df426d90fa09b2550c751259d1afe32486be952b1f348294a93907e48da532c8b71ea5296e3f3955e8b470e542d1428f8f9a0a3a4bec755266125de9f883ce92e3) (ReplayFast.packedGroup 6 0x238446f86b719cd07e606d85f71fe217bc3b79106829b257c408880f0e86117c4058441029a0ea40fc83bf0fea406c47989c3157e15cc7f890e6877f07e41d484410e86117c1df842711e620b441a8837081e121c117844307ce32fc88344438b1215cc48e89c3134621dc4fa8f4522020f0a213cabf157a43dc4f9801312760eec1f38572877f11041d984230e1a3eb20fcc3a908820ecc3a1845f000e0ad411490510b6e07e41df840f08463eb41ee8c9a881f24b475d43bf890e095c5a0902483f320b494188f3034a2afc55e8ff113e6441c61483c2829b204440787431016053415a9051088212042db88b904f23adc2118abf157a2b0c76c89f314c64c2c1dd848707b623943428eb500f60e9a0a6c441101607e441a88370fea414422f85b70b7616e44e188b9128215cc13c814d08460f84a1741f98baa120422f81f9203623cc45c85b513862b0c13c857314c6108c44c90e31c4e2e5c14843519016203c408875d0b1a050400080b112be1d0c240845f073e00540fc88b90146110455f8abd158a406c76989f312ae0efc1af827908462d34207835113da270c4e8857307c2077c48383ba86a30ad41a8440f8ed63f4458d43bf8e86028c55f90f71fe2110480d8ac51022203c22f83a9077e270c28c857307ce01fa1dfc743056a08a41a8c26113310d3e4cc8a7a84f324b464b41f98b6e1a1c4d1901b14a2110c2228c570cc902c61d9816881031a7499f40018eba00042c680b1010104b64d783c281630eac69a88811dbe0eaa040c75d0b1a0eac0008141101602c4040895f073e34d445d8a4b097224b44738f93067204b404896690f761fb45648486825b24b44738f9306721b1c1cf8d35025a025454487bb1176292c25c8c8f1592126c24b8487074207e2096c92d11ce3e4c1cf8d351176292c25c812c841705a4835412d90f2220c3178fcd0c2604b424387bf159104b64418075209e25bc27f829f2be102c63ae858d0756000469a88b9125a050440580b111ce3e4c19c948321ca1b42058c75d0b1a0eac00080819b4a339a000c75d0b1a0eac0a0895f1016108c00088b90b8a1acc47283db0102292c21880b1073e329c55e89f3041618042fe812d016e052c6fe85068417108c52583db0b8a06ec0a785fb12be10c41cf8ca7158a255c240864917f102c645c86b311ca1714058819d0376053c2fd820b0cfa3ba431988990c3a465c27d8f128417292c1ed842312be120436a8633074e50a47d641bb8cf2509c05b414f98d2311ca3a867c8163257c21188b90d6623941ed85c50c0217f40968a4b086202c2096c8b918d2156ca1a867d295a40740c98f5c81631acc2e288b9016e194c0a5930911dd020645c86b311ca3694208407f982e0ea202bc6491af10006211875d0b1a0eac0a0895f1022203c240845f10161b6402b80b1025a020421c88f1157e2af45618ac51db227ec531895700fe06ec0a782f3097a257c36c8423087223c41d58ac512ae2afc7f88a4b11761d0c1d380011cb210341a992bd1f260b7c03b41bb8902257c36c8423087223c455e89fb158a255c5618a63157e3b647f88a4b0e8606ec1d383ab12be4f1c0008e59081a0d4c95e8d110b0d000636c842308be0ea4aa480011826296430741bb8102108c240845f029f07847d7813308da11c40be8fa51fd901fe4af86d9087223c455e8a8513f62afc525845f0d0a1a3472c87790c1e0ea44cb868d0e8601fc32d874504f2268a03fc07f10120ac452c81d5084e268a096c0b10eba16341d58057149622ec240814112be1b64408880f0e86117c405812d0a5a23ac55f8abd1fe22a14404814f0d0a1a344728e590c6e0f6c1d489cb056e0d141018366829f292c296856f11761b644758abd13f62a143328669101216d40a582ab1b4a104429d83d711120d6c27789b2825b02c41d58057149612040a0895f0db2108c3ae858d1022203c22f880b025a0e7c6ac8ac3158a298c4ab820b16ba0c346ce81330b3e28b451889111442053c315843b020206ea186c1df03b21052105c8bb0846117c342868d11ca16241ed8ae9123904b63ae858d00ae292c240814112be1b642118811101e202c096820b03be0c3421d88ff146a12044af859f1b390c36211848103be257c36c845f11e22af45618ac513f6298c5ae87170c3e3ca4240895f0db206940a781bb0cce03f42da88990c2e103c30c420b901604b436c842308be162448e843b11e22b0c5318b16825b22ec36c842308be1a1434688e50b120f6c48e843b03b23a3c47840b18eba16341d58057149622ec240814112be1b642118811101e117c4058835106e1fcc058812d041619a4342868d11de23942c48ac507b624744ab8ae88417120421189fb157a390a096c7f312be20dc24086d90846117c21d8af90ae61a340ef866913f6297c55e812c81631fcc0a0895f106e005441a875d0b1a0eac02b8a4b1022203c28b814b117612044af86d90756202c4778abf157a2b0c5628ff113f6298c4ab80b11cb23e4c59280cfa3f23b7a058c6d90846117c1d48c130162162445983db11ca1a1458b40b18db2000460985890c1e247452c8ae91d4a199202bc4810282257c211830d0282257c21184310766120436c875d0b1a2044407874308be202c4f989fb069e02c402b87fb181a033c342865f11ca0f6c1df40578282)) (q (ReplayFast.packedGroup 6 0x19d6a6483548cd322ec34088c084f300041ce816906820ea46eb848708021194405866904f20f3a334c68505220eac000834107520d341a58349074e0cfc1ce848108be231440a88130d0205ac4af81ab073e005412f824d0dbe1b742618ca70852111c79185718c7e03dc250835502dd130e43a8abf157a17dc7698d2b0bd617a46be88cd09462d3a126c8131ab23c6c5618ac714c64e720c6c60102e7397c6db415d8c3e44c414841418a4a19e2096c8750db2495c47540b182de19d43a9888c8003202c3ae858d0162292c45d812d000224b464b813986820ea2000c12d06820002061c35f0846117c47686111ac223bc315815f106e0c3436c8573132625ac32f80db07e205740c68a068003202c40788110eba16340a08001016204b428b84230baa21d419f8a4b12be0ea472c868502e6093408893c3019a04e41489271299217aca2480c3147a332c65388ef073e107e36a85d082730444066880b1cb21a142068875067e17543ae848107364e9c09c848706960d3420f801f1a7a130c55f8ca71c8603ec1cf44c38bee3b4c2f787691ade0e7c3e99620883f0334240845f01c6128449f815f157e17dc76985eb0bde1da42e7815102f5057e476883702bd093652583a9081a0cfc45d8375010a0b7c20f819502961a1421188bb12be120412680730d6e1b6492c8e42849b108c4af878304861184179824c883f065400d823d05631adc039424d869a0d2c0ca868510ea1d742ea848108be093403886c90ce619d433b816f0942000c49f860f02be077c55f8ac50bee255c2368b4f0bde2d4427784c510f6130a0b9c0b114961d742c6880b1cb21a142068141000204b428b85d5067e22ec1bc837b083e021416f80f7056201cc35b81730036038a16fcfb72ac10ac61a6834b067e0dec0668379084621d44af848108be090c16f823d090e071c07182f3094224fc0af8abf0bee3b4c2f78769172e05ee6b7839e82bf18446b0891c810b02447b38076809f10ec21c8a3f009e1b6436e815f02b9013e06c81e1087610e451f893d010a1b74523804f07e225a2096c75d0b1a00040a0895f101604b41cf81590cd200040bd814112be04b400a839f01621d742c68811101e120440582b10dba23cc55f8abd1db23b4c542838b12be120436e85b90b7600541cf8a4b08be097c1308487138625042b989c90d3a478c63585770ae22c843dd86c70846077c6ce46c7925a3fa419d93072cd10ac62dc85bb0e860564408848108be0ac436f88f3157a2a1436382611282288a363c4810dbe3b7447942b182b2117c54e93cd0b72203c3a18d7d1d061dac2768a19143a283c4f688ff0a620ac46358999151505ee0a0895f025a0e7c3ae858d016200043a1880b13462afc653895f14960e7c65686d5085205ec336c437084505ee4af839f02b222ec4968fe9080e0974730898b07a61ae435b816d00e60aec5a8816e82b3120436c8320825b1d742c680b1149622ec00085d50282257c3a18481025a1b642db889902b20a440a888871116173c3e984f700f63f1c54987b529ea20b4188901b00ee101c28b4159890216dc3a191750d0e16dc4af86d91022203c3a1845f0bd6268c52891a502f61de44cb85b71346294455f8665234a1fcc0578159036223ca096c75d0b1a02c45258141101603ec096866989fa145a07dc5cb113222ec72c83531c4e223435c86b70eae01cc0b78b2501f658bc21385d0825b1d74000858d0162292c0a0895f1022203c240880b075204b45048abf09fa197e21183a908be23b46b0862b106e0c34a4e85728c57184457c88ec89fb24b41df412d8b960544408880f08be202c2fb8ff1029a0e9c06c84fd084604b412e44fd81b2436c7728af50ae61dbc4e185ec84bb24b4a4f41f99fe2268c2ef8af5138505462ea8291029b1f4c448412d8d0a3fc42fb9230823312041d385d101fa0462058c75d000205044af858d1022203c3a1848108be202c058814d0daa12e436c86df0dba18ac1d4825d088205447f884fd03f2247415989a30e8616ec2dc865f00be1de451389971ca2056c0968a8a8cbf16e42dd874307ce441c1dd822913ee00342468a271ca107e67f8896b0b1207e4883822913d913f67f88743106e268c87b85bb0cd105461d485cb08be27d45438151077619b41f38f2c82a322641d485cb0766120422f82b3056a24744f6896b0b12036c1f385070296054433e86830c7e1adc250853909fa31248e6425d875212044af86dd0dbe1d0c1cf80150cbe24b412e8abf1d2119b61e1880902961494341425d8e86257c00a865f073e3fc476989a321ee16ec33482f304ba121c19d87ed2cd119a622f891d0c7e162411491068cbf108c79f843107ba2afc55e89a321ee27cc2dd865f077518ae4af84810dba1b7c36c84b901621d0c22f8279084610c429d839f002a329c55f8abd134643dc4f98a850b7618ac32fc2b3056a18fa315c3bb1ca20f84736453b92be108c21884810db2172c36e86df09721b543ae88991c4e14ec1ab84fb0c3a03f42c3882d11da2afc76c8e848b0f13ec25088990e86381c41487d504aa09bc2438e6705e635542dd863e8a77172c22bc5d106a322642e5888d0eae389ca7b945d2c5e19f432386b90d6e41ec4818072829b1d742c68141000202c40a683508887033494344278dfa1be425e43bf9172) (ReplayFast.packedGroup 6 0x205440987e10cee0eac14895cf0d360ea448c8247073e1e3c26286f98bd228f466f85f71996297c558899b05ee329a33bc001073a1f844058169027217361238cd30f021e3a261c001073a0f3c26185cd027118ae35c82b08b9b038c14883ab00020f3c06b81dd10ea0e744058919048e0e7c0b4895f1cb2044434280cd0a2e17ac6218ca681af038c19f8001073a202c0b48341117e0ea406b82470b9a0f3c46c8e59081a3d7c08893c32b3a03dca6480710a2517361a083a900020e7406b8247069a0d2c1a4816902d6038c0ee842310ea120422f880b0d161f84669878f098a1e041d582910df217a206bc00106820ea40b488bf069a0d2c1a481dd01c605ac211833f073a202c1d8853f079e131c240868b102620541d381e110ea21cc22f83ab05221be462c84af14be035c78880108a7f2364206850986f60de407b82de898f170c31784e31e3a495459c8c651d7a01c432a44c382d2236409c40e381c60eac00082bd873a202c10d4125917e03c458587811ea9038e0ee833f00020e7440585d50986187c263816b112e05a41a083a90e3a32542e686810fbe19dc304862b01c60494a7b83550eaa1d8a071c89701c63cbc2c788871e69038e2e688bf112e05ac47e90670e0614fc07182bd1251038e2e787ab01c61e0c065816500e61424b06462ba4d249b4454858f00de480a263c95f101600041ce84c30c3e0b3c00a839f03ba21cc19f84c710f605a428b8341194e0ea455f871d1da6121c3158e3d0f761e24ad1959f048201cc0b280e0898f257c4058001073a130c30f82cf002a0e7c43984c70b9e163c36a88eb157e3b4c31587ab09d235f41a0825f07521c74243462b859e0e7c3a984d709de1f643c384870f7638f22c7c5cf0c2e341c68f44c780020e7440587df0eaa1e241208138859f1d443e688990ca242a427b82ce8987077419f8001073a120422f858f12be130c1e784c70aaa1a1c34e88b90b9606ac1cf82790a2e18aa386c16f07b118ae3868422898f000426183cf0b1e257c0ee8423067e0e74240862b098e145c3898a3d1996329c477839f09721b643a2c5cb03551c4e43a880b0bd2131479c839f0e1b329c56289571e1118ae0ee842310ea21cc19f8001073a12042a0854f0a92154c2f48a3d19be332c6398a5f0e2612e436c85cb03560e7c00a8ca71e7e20242148a4b055610441e844c792be108c240851708be206c13c8a8d151e077c3158a331586298c00840c392be21d4240845f06860d1c0618279157e17dca8e44c38b1e257c0ee842310ea0004240845f1016231440a88130d361c341d984c3068a0d1c7158ab115562ad42fb8ccb14c6547430880c3133610e426344c389021a6c4af833f073a0ea43a2839f002a145c261929d090e0f6c09844c392be145c1a5825f0986329a3a2cf2b04821942386c95f073a18c441690a90029163e0b4800109020774211858f06820ea40b5810f08be002452f85d5118a1a043438875067e0e7440583b306960d3437c84af0bd2033426292550b9a53dc2e780cb02ca22fc44b86090e1a23f4281470da4aa173c2e688bf02d61e0c039870d0daa1c0c389853f1b9d1c3645f88970a051be640a8a3d0bee27345588e7318b61b1e1d18991017119de44b92e5234e1f7c6ea458f80020e741e78139192a05a22b8c7512b3d09e602f8a91103507760ee8168849b22e40dd41dd86820ea4000839d03ba472c124839708020cfc1bd8dd70f96567c93641dd867e00041ce880b02d20d041d48401049a077434283830ae209e412082df01d61be213cc80b00020e740b48341075209340ee8c6507060cfc9e18dc104f219522b8c80b1b2909e64058001073a05a41a083a9049a077463283830d0a375c243840108ca01c42b38dbb24aa022c2ff861f04f21be428943838d621ad4039824923160aec9ee8dc1011507761268001073a05a41a083a908020d341a583a708ca0cfc240845f1016057472c83cf070605ac46085c512be15c40ee86a118b624ec250867707a602dc33e858f0e4d19de0b3816f0eaa09047f382bb231515c62e288c10daa19f433c87df02ce38fca38875502dd0776409800106820d2419f839d0902117c0d5839f002a356478d8ac3158e298c0ee8e7487070d041d4816910163964000839d02ba09346eb848708ca09e40938001073a11940b483410752375c243824d02ba202c72c83cf04f21204345881306920cfc22f895f0db2170c0d58571002a3c6c0be8ac684f30f3c240868b102620541a083a9069a0d2c1a4887508be202c44088bf12be1b641c18ed302f651c40bb83a3158e19948ea88cc82f71eec3e4817a849b00041a083a902d2119443a839d0902117c40583ab052209e472c83cf0d36093444088bf1182257c36c83830bee17a42628fc8849b0eac2408341075205a440582791cb20f3c34d8001073a375c243840108ca0cfc363824d0cee0dfc16f86f9829615c619f8481024e06ac4af8015025909361d5848106820ea44058e59079e1a6c4098815052200041a6834b06920e9c19f839d08be05ac4af81ab073e005412f824d09861b5436f86dd194e19f422385708d8f172c1a083a908023f9433bc3ab09020f3c34d82910752119443a845f019a03dc2f58d0f0bee257c36c838284f300041ce816906820ea4200866904f23f942e7819f2991))) (q (q (ReplayFast.packedGroup 6 0x23a41ce848108be202c2118283186223140618abf157a2b1487b89a313e62a144ab815b07b60f7416c83e111ca0ea435c86b7048e01cc0c782790556437a0adc4410b760eec1de82b3059a0ad44e18941139e2a344ca8327103611bc02d81d902b50a0e1e7869b0c6105661cf8159075504b600a839f009e04b412dc48711d2145c9f9422b91824c5c47086b7082104b60968a4b090e0e7c3a38015000e0eac027848104be0e0c2148449088e08ac6858f691d0616dc2dd85b90dba29d453d88c1123a243431f8d69150a3d1450789851ca20aac1018ef507524aa400c8102845704b41cf84870f76013c1c18447089210a412f8465000e0eac240845f1016096c1d48455079e1a6c115828301b60fecada42839026205462d8b3b0c6e24444ae89d70dba3c640238329195a2afc4b189c1050511560ac84fc845703643a388130d3656d4ad983fb0b7616e462d822b12223b946928f1884b71194525839f0e8e23a400383ab009e00041ce848108be202c1af840106a611541cb83a706ea0d541bf824904b63bd479191b91ece3e541e787b3102616bc039817702ce2b1c5d5425b94960e7c3a388bb04b50dd61cb837501ee1e244408c3288ab292c1a9840106be0e7c3a380070756013c000839d0902276c1bd8455074e03dc54d82df04b70f3c460869b0db23f1412d8baa88ab49b4690959e8707121c1cf825f06430054732412d890e0e7c00a804f0705030e25c83211171001e0278001073a030c096800714962d6c00a839f079e115435383a9095702a48694455890e0e0e22093f2831b11047bd400780020e745ad800682ff0d6c3e4875101c614440058e76800f04b40618001073a013c240801502fe001a060c7c71fa1001e46083cf1016001c10d84e30fbe36dc6bd862f12e2013406088890eaa397c055c7271e0d001e1cf87470766175422f880b0d4e1f841d4815d06b6001c00580ab02de0af455f8abd031a268a15ec8c10b8a23ac65386d5085219f41e986b1263506363a38813102a34ac542900518b61de44e285c1095a12ac305400b8eaa3de2003c3a9102620542ea845f101629d4695902d200a063462d80070016267a0c6ca79158223ac36f8f19194e29d454287470766063402984ad1011063646085c50e8e0ecc22f8a7514f234ac5428ac111d6329c78c86d50dbe014c4048e510a4a289c33c805f070640141d4405385fe014a0bfc39f079e0e74240880b0d163f1455e8d2b119a40b43a483db0b6a16fc0bf84e31b6e35ec31784c7196217ea0bfc39f1f8a2af46958abf1da61d1c1ce845f10161a9c3f083a9200a316c59d893b145207fc0ae817f04ee0e743e3862f14ae41a20bfd44912e105763a984dd0f0d04b60618001073a04b449686ce825b04b40008feb073904b65258001073a3194474858b1619038e3a887cf1f41030e00080c3057a0e9a06bc5c32129030e0c683cf00020e740278481021e030c1d488d918ca292c0ae81dd084610c40f094f3194e0f8456184c314c64a5a061c423090223a422a80c30a2e22ca061c18d079e05fc52588bb00020e7409684230902078422f880b01ae038c2a780c31f261acc2da86d91b3a00543a887c9113248748bc445580020e745028ccb0cda11520bfc001073a06341e7842309020784027880b1aae10c41ee8a07140a53cc4f98ccb073e170c1dd8751168a1f243fa87871a7623c426e85390ca504b62118001009e06342a483a90aaa12040f083cf073a117c40580d7025a09e416b89fd253504b6211868509020784474817f0d1a22e447285a108222d14096839e8b430ea45258d570862281c4f985068a9315541e78423073a120446c8a4b0862130c0bf818b2331130e22f84c305b209e2261c4230862117c13c8ccf059a49ba0c6c001073a120440584c30d0a1a2c2e285490752138c0c645498b8a4504211845f168d130e000839d009e202c0b9c9711b6e033472f83a90a1e56d2027c001073a202c027813902e625c222acca703bb2d6c1cf412d8a2e53ca071c3db07e641041e740d787de0fc413c40c3901615042a785550a92204c1e788bb0822239435986d90e2e40ac332404f81c60e9c0ee84230986035c24081e100020eac148812d07522c3406c80c3009e153c2aa85530b41030e16b82d91ab64a6a027c95f0902108cae7834710ea117c13c869d009e030a096c001073a038c14883ab0986035c0ee842309020e9c0f0887510161be41208249025a1d443e48787098a11541e783ff0d36209c2f4859b1b2d115643a833f09020c8c22a86851cb205a222ac4550bd10c8e25c957c825b038c14883ab074e077421184c3090e035c4af848103c221d4000845f073e04b4a798ca705b22afc55e8ac3158a17dc6958a6312ae4a5c23883230cee020413c46778d362c4c75a412d81ae257c00a839f00020e7437c82490482038c14883ab098607742118481074e078443a833f08be202c2148431149604b41e783ff0cee13143ef88270f0e166c2d788810ea65664935816f05bd04b672c8a9b0d0a052c0ca812d05611be6000839d01c60a440ee80d7090221d44058f2b0fbe0e7c1d583a70846257c0f0845f10161e3c3c484c5110219dc1e7851729e6329c1ed8abf1d02239233bc81510261a6c37c44c381ae257c07183a703ba108c43a8001073a120422f880b0986) (ReplayFast.packedGroup 6 0x27d438589050bde0ef445a8442851b108c1e783e3073e1d1c215895f002a329c70d8bab157a1a144f986e7077a052c33e4235848e121c1208249084605a452580b10756000440582bf0ea21f246c08f39079e08d41ab83e3051a21f42af92230d2213fc413891f17561fc431842bf884610ac1cf85470e8e311476c85b7157e05ac653895e851b0004129c399035508d63e48aa484431f842e641c3846a26d459d40a7884624ac9938ec70d7a526c91a895f1102220c3168d4f014e13947ce819d20f614448508c810752121c1cf87bb27e905ce214849b092e07d41d74159988e19ea058c00110161904058858d073a17244958ec70d7a526c91a85b31102220c4428d4f0e7a17f40ce8a4b09be13540e181b51de641ec52981f7209e0b84173842307520394243822110de21ac3d282528163186c000404f91ca3e74300400789023ad42114001800e257c0ac8e69000e257c0b981590002013c058839d0fbe0f3c0b583ab0b6e0e7c3a3880b051a0ea40938df11102292c325878907d227647e0428d90160e741cf8747051a1f7c1cb812711022214acf95a3272d0a363ef848102d60eac343829102d616dc093888104de1e1a135c6870b6e56ca0b9c00712be0564000839d101636540934159800e257c0008005009e202c0ac40e1a70613741ab85c30c664e0c93c85670caa4f0c0ca824101c105661ce816b090204c41e7868b02e504c645b89130546073c78f4005884602c41cf8747000e257c0b58001073a202c1d585b702620f3c45b891305463c7c0d086c90c12292c7c78c45090e1f8400241318002013c003895f016205641ce87df0752001c4af816b0162013c000839d102a12041d586870b6e108c1cf874708be202c4d58a0d175626b44f383db07c60fdc5258c5b06a609ac12381310f1e0a44137c4c52a9509ae1d586870b6e117c243825f117a35d421a891116d257f20acc16b0756108c1cf874707e62eaa058c001073a1d44003895f112a202c05887c91e560d6441e87870f4e13fc6e58869051a3642058c001073a001c4af880b014324643a888950f923cac1ac883d0f0e090413787a7153e5712003c001073a202c0588751000e0ea405082411bf504b63a887c915ca1e1a050c00101620e7409687510f9248aa04bc2cf0521001e0588001073a1f243a8804f000e04b40ac8a4b11320eac04b85b50b6e230455280a082ff0d6c46084bd29ea14cc3864097873a1f243a888990902025c36c8aa51182172c050c35b1119025e24383ab090205fc51e89d904d62afc55e89a313f61fdc05085550d3a025a050c39d0756120449e8665074e172c050426b873a216c475409788be202c342869b079e09e412e8097084505fe665847b152d056616d812d80020e74058812d1016001c027815908521f3c3a8844114961e1cacf84d7263605fa0acc80b073a030c1d5815909021a6c19d839d101624641d487cf0ea234ec25e885b102a09dc22f88ed253a2afc1ed83e907f63fc45258b3b089e26d477e83a70032299c732415986760e743e78751079e103c46e892d0f0e143441f8f8309fe220ca46412d816200041ce880b12320ea43e78751000e117c211812d02b222643d88255051a24cc85083ce82b30c7c211839d12320ea43c888e908be20b442c851711da2afc5628ff112ae10b423583cf07b60f7447088e70cd2292a096c80b00020e7405880c30f9e23a4027812d105a056443783ff2142088c7b3839d1016108c48c83a911d2145c4768e65157e09547f8836707b60f7452588bb038e21fc1ad84fb183905661ce8857105a108c48c83a90f9e1d44474845f0f0e1e2427f82230a2e39945af8255079e573460e412d92320ea43e7875111d221a4433851707fe002c3c384ff0f4e1b3443f8255064651e2061c7cf0ea2210413583310d9a21a427f87868163001c1d588e9009e00041ce848110160e7c00a812d02b2030c058818f079e0ffc34d82bf066211bc1b642bf89020eac4748015073e0e740ac818f079e130c3f0869b07fe2304b348337057e1154237c3db08dd130e1ce869b11d21d5466984ad8a1e11ba22ac8e908aa11be28b929c88ab143c1a981c686db1f84460886f2cd2219c18d831507aa0f440b388891c2e14420c7c5cb0e8e08ac3f0800b05061b542138d5906622af4542832906da1ae435b88db00e6091415c818e86db230482080b70822149471f855910120d6c43482ab06360f62194c67302de41043a995b708210a0e3f0800b11820a0c0b3816f0ea638fc3c385110ace19e2141c7e10cfa1a0c35c86b71c7e14e403380730b0a030619b8e7e8163202c000839d009e001c0968159018623041cf8747002a172c060840720821ae435b8073048a51544a3842705560aec0588429079a329c3418abd0a4a2142058c0b110f63332058c8c1199a222405883d2818300041ce804f000e04b40ac83ab073e030c6eb83a904ee005424083cf0e8e117c0608abd194e3c647fe844711fe244448e8a2718b631b41fd80db15622acc7f890f7134612341b689ed04063942060c813102a117c695902d18da316c59d8589138628a4060815b994e3c647fe84471239030655f8ed30181030e000839d009e001c0968159002a0e7c1d584811496030c6188abd1a56056c1e7869b0d4e13420adc80b09f9030e52582770e8e)) (q (ReplayFast.packedGroup 6 0x24dc095805510161f2439481ed04a6336c03942538ae204aa11ac001126e04ac22f880b105a00543e4872910ce21940d283390b622be4039817718b50636089895f01620eac348812b0b6e01541d9845f1016108c28b818d002a1fcc79c84c5046a316c73983f715620c742fb81810bdd08d641b8af90efa1b8cae9418d8a2e108c4af8691102a16dc22f880b031a4a74476839f07ee2afc55e8f3918b617dc76c89fb12b213144c885ef08d20e8c8b341938226257c09580b1075616dc02a800108be202c3f08193002a1fc43a88919018634ec1d484bd1656070c211419382561f84089895f01620eac34880550002202c0c987511232030c69d84bd095a070e3f08937067607b46d994328327044c05883ab0d2216dc02a83b30002202c1cf8f43031b257c40a845f0846145c94e88ed07ee2af462d8991179905f64168a44822701543e8800080cf1f7cad185b3104d0156000880b00aa044c2c68067126e16cc52293b1108612f40f68c9e80cf044c1e78813102a05a452580b10756117c4af844100ce1a4411a8abf03860fb46188eb71ac2316c41b86e31221019e4af8113079e163402a8169149602c4000880b00ce06343e4872903261d343a787f10ff21d443e4844118620eac22f880b157e2af42fb89f307860eec0be88c70f0e316c262893b015e17ba0c9c1a508be21dc4d189af157e0a3422083c3077605f45778c5a831b019c525895f088205a465d839e80cf257c08983cf0b1a0154000893702d2292c058880b0b6a019c440888510f20634129839f002a09e43ef8a45286a064a13cc80b0f0e1eec3f09463090d064e1cf86e71496257c220893707561e240c981f5059a1aac6d9867b0916124407b827906f60ea20c9c937281201cc19c952510ce0c6cb34418d80021b9c02a86af0b66426a033c00101620eac37388710b6a292c4af844102260f3c2c6805502d2117c405819300ce21ec44c839f002a0b5c33c867d0a4a052c0c682db02ee316c4e182b5078646d440442db859a292a0c6c55b0f0e1eec3f0818d090d0b3622082cc85af110435586af059b01cc28884871896279c4f580a914f20ea40bd95a280cf1b9c2da8937059a1a0c33e86ab0d5e01cc87883390c3a184c6f686390e5654bc033919a859b1b9c2da8937059a01bc0f986af0e6e19e431c90f12639064e1d586e70b6a292c22083cf07b60b5c0a581931dd20ef44fa8ed91da60b6c30e827907521bec24f839f1896121a16dc87b2b3e01cc28882eb05b50b5e3738a4b08820f3c341867d0d56068499e90f1084a0ea417580a913ce29d416b887b0a220b6e64082d982f6121a16bcf310c3909e6525814b1dd2254c30b89f50c723fc471b83a682270154000893702d2292c05883ab1016044c1ce863b04f20efa166cee919f509e640582cd0b6e09e2166c44112be258474b427993462afc43b89af1022203c22f880b04f20f0c1dd817d02aa0f6c2b98e9715de257a13cc28d1cd2257a089c8c500aa000449b8169149602c41d5845f10161d74acd83bf12be16dc22082d702260e9c0fa82cd04f215542a982d90ff20a364d18abf05190b6622085b708be0b641e1815702aa30c455f8abd0bee3b6487b89590bde0e3449f8bec85b327cc86942cd90160b1416c82cd1f220eec7ab89f30daa3fca089ca4b00aa0004acd895f0882202c49b88c5077e1d740b480b10756117c0898279058a0b641668f910776575c4fa83a91fe25632089c80b0002015416b8a4b2b36257c22080b1075624dc1df85b702d215542a98c31157e17dc76c85ef0bd2044c1c642d7ab36257c41680150f924552146c7f5186109e62db82790d26054c11a89f514a20f0c3fd866a846b16dc87b89a30e9e1fe43fb8b0113f1070e4fa8abf0519015611a83a91496108c21580b1075601542c683cf0eba02a45038abd05ae05ac2db80a913ce20543ae83dd0856117c881825506b20e7c2a3874704c2534c5cf89d901b6070c72d42d7879e108c22f895f05a6329c7f8842c80ab0004405892b00aa22e435688de80ab292c211823507520f74215816901620eac22f880b0b6e0b6c02a839f0e8e1a243258b81173e268c0228e6714ea276406680db13ea03f413182611df2141c1dd822305ae052c3fa82e7101e1dac28c85730f3613ac48842e7873a1f840058789110e22243a980ca85cb0b5c051828d0dc2203c48895c880ab0b6c13b80b1075616dc5258423046a0ea41ee842b02d2000422f87911376257c02a904329a6268c7338abd13b227d477c83bb05ae0bf4407828c80ab292c211823507520f7421581690c761fe485083bb044601544fa42db81620eac2db8a4b084608d41d483dd085605a424382bf24ce0e7c85082231df227644f8913929a50afe24383ab0b6e292c21183dd073a18ec95242359496108c215816901620eac000845f101608d42c6839d0c7624acaef8b551c22203c408895f0b6e268c50689f5157e279c14683db11ce3e4415f837327be095416d82e50b6638d216dc879110a22042db83790762366c6ec42bf866e3922146c3bd077605540a987f5056615cc47986e1122108d65258423085605a405883ab0002117c40582351e560e7c15f8747090e1f8466989b919e6002c3c78881110e22243a983cf098a0f8c146816b123e2c2434885b70432192c4d186d5147a) (ReplayFast.packedGroup 6 0x3aa191c9f3213a1a542df865d0c1e44644a043138d22498a188c4471076098c3f2401d8fda296c3ba807303de0072187c6491a9d0c2e52c918712810a3e31c830a827f04fc049828e861700dc63142fd859a01d216dc33b1b6224b416d42dd80961fb477682ed05510676114808282930e140f784050929007631e804b0a0a0b740a484bd003a06743d642dd82121412052c04b0fce029216dc41b10c108ce490833b24ee2a2411942d98ea234ea16bc8b70c0d007695d801c859b0a7c3f6833b0632041441f813e851f1fb419d80950b525964082428187b636e2129c7551e6908de4608678846b23040b7867c8423220c7584201883a0caa0c6c5b7086223cc55e89fb0d1e2f8a0b9c7c92ad63caa033ccd300cd01b6038806d0d9504d648f890a82271aac357807281632a8c44089370b661f7cacf886f06163bca02ac937136d0006000880b00aa044c09a8159016210043ef817301871aac3579285018505ce3ef8937118206ac2d98a4510de0c3c25e86e903261644248867924d2157a058c1350002015408988c102b22a8c1e7893702d6257c11a880b07520d0405886ab0d5e4c6c039833901861eec3e487e1073e121c12f817318bd030e49b8a8910de1c9c39840b18752044c0b5895f026a000402a88c102b22a8c1e78235102a0ecc05883ab08be202c0619425074e56344ef8a79091a06ac0e18729073e1d1c65585b50dce19f40c681291afa13a49a841c38fc20b620d5c9370dda07b492f41938b561ba439c40c3822605ac4af81930892111c21483a9026a000402a88c102b22a8c1e7893708be202c1ed83fb18b624442b780c303ea150c25e816d0dda0f4c445867c818724dc06184bd038607b41d78498818705ac1998497075e030c1b641939016000402a813502b2044c4608aa3079e0ea41a0816b12be08d440a80b10756117c0d5821107b60fec4768e6518b62afc76c8ed321ee0e3407e8193074e006407f82011275064e49b816b12be07d43388487070605ec394816d0dda064a108c34111822a8c1e78815101606acac681d1a84a0e9a0d5c8c102d6257c1d9845f13be27642468ccb186a23cc1c5838d0daa03f40c68a970e8e0e7c3e4872902da07b40c9c44f03a106362da88710b7616e433c85251012478c103823682b304d408980550002202c2c686ad04b904d609a811302d6145c4af805501620eac0008159246a0f3a0acc3a90682108c22f88151026143c1698933168e3fc487b802d01b62cda09ac11302d6145c211895f00aa02c41d5800108be202c1a981930b1a0f3c09a86850d561abc935807304923cac1bf839f002a033494e818d07ee21d462d871f1cc904d6405800100aa044c0c9858d02d60f3c1a985170846257c46080b10756117c09a85b50dce06ac33e8679073e00546538abf157a3b4c6958e7318b6270c0ff8fd102de1eec71f41359016000402a8113032616341a988c102b204d4066837f06aa092412982de82b3202c00080550226064c1e788150b1a05ac1a9851712be23041d980b10756117c1ed926b0b6208442708f3924aa15b40ac839f002a157c29a8cbb253a05bc1a586a507b219f462d8d65138a085e17982b6842349ac2d8816b12be230415583c902b2156c05b867b110e157c37686e90482085c9d441599e7215b41cf80150a4a1d1ca448ca6826b202c00080550226064c1e7858d02d6145c4af88c101620eac22f82110d4a2cec14082ab02b23ce492a839f002a157c3a38cbb194e000c55e84a1150a04d44048525016d05660b5828106a6145c460828f026a335c79193c71aca056209ac35311820f340b3816f02da1d54120835529923f8415d93a906f24e9c09a80730b4a1ba439a428f82d6257c460845f09421d4c25b84b50966000c66980b719760c440b6839f0f92583a140c35302d6145c4af88c108be0f4403b83d7278e0c4c0b784a1000632ec1cf87c91e7212ccb3942119016000402a8113032616341a988c102d6063410883d100ee0f5c9e3831304a7059c0b780730a6a16c426d856c84230634405800100aa044c0c9858d06a6230415582531e563ce410882df02ce57440b74253822605ac1e785170846257c05883ab08be094a0c6c80b000201540898193079e05ac2c683530a2e108c4af88c101620eac22f818d04920bc479582ab04a70e7c00a87471976329c94e834b069a2afc55e83f70bee2a1462d85ef1012287c49d852b11e9064e3568e588227015408983cf246a00020c6c2dd065a071a0b0c5430979044e05883ab0b6e01541d9800108be202c09588150d22044c4af8193090e063449b825318b62644140816103e607b4394839f04be2f3453a8d7d09d216cc437832f06724f420b0c18d000202c402a83b3075616dc09588150d22044c4af8193090e094c22f8c5b13220a0440582cd0e520584b1e83a682c324dc2d9886f06721ca4087804d051e0d6c2b8844f0ea24c6c039849902c20ebc1ba835514c10b361d985b70d22257c2438281126e0b3498d8543148a212c146c63522210a0622f87c902f60e7c5e68a7484a7044c0c68001032604ac405817704a60a3403982810fbe0b362d8893710de219419995ef097a165c2ca9409065d0a062d8893703da07d402687df09c2291443782810666165425e428d926e0ce413cc5b31e75094e0bb8001031a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f445dc8bcf161a227c78187bd015903a603780e500ae037c07481750baa053c0de8abf157a3fc44f98479113e3c0c0e6834308620f7471d8ec506d20eec101815722ee25e484e893a839b2f045bd90ad0f7a2e4403d8bc2837b039402b80df01d23eb20bacbaf174a2c34450889f11361ef42d3414fa9862fd45df8bad04220f747908abf158a3fc44ab83691142227c23687bd022e2fdc0a68b8281d31b5436c82ea81bf18bc02b86b3029d02b65be807b17a5015e2e180e501d2039402b848100de108c31d80df0db2354455f8ac51fe23b644ab86d900020ea4211845f0a2e304c1a08f872596552403580fd0b7e32d41cf801504c20e8c1384057917603946d28411015a228444f86270f760734072889f0f7656ac02b87651709015e317805702ea06f20e6cb4b196a3ab43ab875911120734a7b812925a902b603780e517ea0c3c0568abf1db2227c3de8bf7196a03f47ad40ad8daa02b2187c0e505d73ab4170cbf501df33045fb40df917601bc35980570c5e3c7420e85fc80af22ec32480570bfa1044077838c815b03940cc407f8db2108c525843107520f747d6807f245a2afc55e8ac51f0e3b642be8957015a037c876897a8423103c5e741999aa22f3a03fc42300fe3c344ec40a78b86225c31686f1014d039635e806f0332191449592350b9216cc39e81f103d636c4a4d830f04223b1c2108f5d05c20bac26a9321290621ac072896f27ad066635e8641125616cc8ec873d032e06648ca85fc883b465c05b440f97fa10c45df406f9c4a01ba1fbc8991c4d053e2e2814f0bf90f7e43f820880df01bc1ef80f10c9208ec70f92bd1eca0fdc7c985f3047a17fc26a94f7196a56aa1fbd38b07bf0f7c7b283f71f2617cc31785ff09aa0d5c0ee43f787be34b21f0c7bd180902de05b8c690cf90f7e2678f6500de033c1dbc89f07271c8c59f438d9b6223920ddcdb11cb1053e45c85c50376053c2fd420797ea08068568b9883bb0dfc11e837f0486191a0c8c4d900e505e67088201099d01be037937512bd029e7978c7f1e9d01be03786bd12563844441862d28c24da42d991d880df120405386b30db21a142118e43157a2b144ab8ac314c62a1455f8ed907963e4c20e86c5086e01bc31d8001073a117c0c883a702f207847d788bb11aa11b4238859b02d2292c18f886b16620f8441681c483234e0c2628777044608ec95e41798846120405386b31c862b144ab8ac314c62af45428f93083a1b643628685086e01bc1ce83a703c211c438a831f0c3e05e444c8cb51dbe08248fc819082f31074000839f002a4fec5a682ab090e090c70040a782f21204211843700de18ec000845f27160e9c0f080a7117622e425c816914963eb455f8abd15862b1476c8a8514c6255c1c68b3108da03f41ef83e11f9a071430f8af90aa1029e9c585c3090210dc0538e43194e19f41cf8129196905e62408423086e01bc31d800108be1b544778abf157a2b1476c89fb150a255c0bc88bb117205a452588ab27160e9c0f08b31199e11c41ef83e11fda2da44038207076e07520bcc423086e1b544778481014f2b144ab85c327160e9c0f0846d07b623941c98db080df31942119375103a257c0538e59090205a4037888111724e14455848704be0772037c81d18ca3f64a56817913622394037807106ee3f9a1f6c0f109be180a06fc46901bd0f3636d891c860310cc180409381263a4a1e4cead26f621248f743c3908a244c362886685e318bc2e18c1509c625c43f38e6314ae1ea44be8685000237fc1e783850ea6451c4b6944900e6185c2d78a2b0daa0a5caa88869105a23e478b895e857f000431f828d056a55dc53a428d88be24342698a1b09da1e8a11fc00108be200c231880484170eac2db800108be26844d1901b091a29442228805038a1a4c26041a58416292a0c6c4f70c6a226442087d30b660224062877f04da14843d5804c82e7038c49580a30daa525a071c18d073e3e4441286c11256069485087510f92038c79c823f02e6370c27f887924450696146818d073e1ab435e8f91104a24ac0d283a9083a0e6447041a5875616dc0b4863b152e27644d18a87073a292c000845f042a439c15f882d250606940e242bf904a24ac4339155066e0afa146cf91104a24ac69742158f761f5488d8486831b063491a8168831b1e4412e84231f2220bc3a386ad0d7a0eac2db82c50d0a00044d189f5150e4fec91a8001100614bc22f8a4b0862063415a86e3042909761cf828d000209746d881f3104618d43f7425d8166121c49595d711ce097405883a907b6292c51d839c851b0e7c1e180b3009a121c2d9892b105e23a4000874708be1ab435e8f912bf61fa41d58339104a57bc2db886f01621eec1ce828d0e5e0f2442582f306360c541788223191229a46658c8d18e62a5c59090ff10064fec717833f095218147308a4a87930e7400085950a36131467e8ee2851b16cc24d9361051a12f21e1c92b105e1d1c1e18ce70ce2121ca1285b31f220f2419c88250f7621ba1e4c57b075607d43568b330b6e0e5c77083a8878724ac2d886c12bb108565258001100a0acc401845f038a14b410a83e1225a18fa1d7c7e109750dd63a887cd22ad0db61d3852707510cbe44c935b0c250cb60958481073a3e8c73c42a18fda0a82195c357265e022a075c88b265e) (ReplayFast.packedGroup 6 0x145c07d88ef157e2b0c5628ff114c6255c03584451fe21204211845f03c2001c0fc818881f7145c2da84230daa05341d581190ba2261c07e8c408113071402783ab04ca16d43c8839d0c7600b4002895f084603ec52585170112354455f8ac3158a0f2c1e38ed914c6255c0a688750902108c22f83a703c2001c1c58ccf08e215342ef85dd0a16047c7718a7f04fa1f12044c517117216d402783ab12be00b4240842308be1b541a889e7157a09340af882d13da4c2c24387d501120d5c22b43518b6a2a140a6802d0902257c36f86dd0daa145c45c85b5009e0eac1fb839d0ba203f41a8812906ae1a0c2c38525202910963e9937884cb07141ce863b005a013c1d584810886071431d842512be108c6a880fb04c911160a683a6884b0714016839d0c76013c1d58481084a110e1d4895f0846145c1a08a0d152e281c55e8a3d13b201ac818865e884b0714016839d009e0eac07d853b14951076518801088231d0c38d81331022395c3b9440f81ae28321e2c353081a0e6c33f92ed06f203b435b94e085c32f2c7788bce838b00b402793ed005a013c0e28ef1005a013c0e28ecb215a0f1417041c597ba2a0478190ad03890f165c1807b17310b966608be081f7172c45c83f701f610346d8816710b908ae5e58621179d073603d8b84838b2dfc03d8b9482fb22ec20688e082e74c5c11586b91a1903966b495cb141901fe5dd8ba91fde10c44ea948a805b00b428b804f0756257c211845f1256000407180e5103a48d446f8a4b02d2220445c85b700fe0e7c00a874724ce069432589a3090e1b8c4ec8a8719a6071487383a880ff013c1d5892b103a038c46f88b90b6e239c1ed92351496108c22f90a1081e088c1d48a4313b227c44e694d300fe3e6c1dd874f0e9a055c157880116d61b844ff40e5805a013c4af80e5073e48d45258169083a1a2455e817281cb00b431d895f0002145c02783ab0846117c91a8a4b02d203942db8a0d152e21dc4d189e713b226bc54383991c220ea41ee90e71d8a01fcac681c502ae05c641a894c805b013c91a91e9082210740168bd917ce2f2460585b70692499c3a38a9710ee2e8c733804513b226bc13081710eba26e45db83dd1c7601fc7148b9f077634cc1578725130505c60278be71256301467a861f0c4a16cc3f68b8d0086012c27780210a46139c69e8424805b0734208841d246a47a4495804f02fa2b9c5e583c517722f4c2db8e112b020d24842882f0e8e40b40b88ba707b621dc4d18e67157a27648738b8106ce00b44d78a8704c60b940e2417d839a2074208841d246a47a44958709009e110c161889f0f7611142db817d1cca4ae455f8ff113461cfc3ca87890f722f0a222caeb17762f845d48fef27d20f748658c831cca2afca79815302aa055c130830b2781110e0e6881d13723844440889f0f763214ad341cd8822411420e923523d2013c22182c3039a2b9c5e58bd117722e9c5e985b729a620bc3de8e6714d2276480d87b71cde098c87386e10dc610520e6c2c3208a47a459e889f1d9616dc21081cd141a2a5caa483dd13ce2af44ec86e10dc60da495c80d31299110e2089045246a47a40278e1116aa220c43c8b3d1142227c76585b70c3e43840e64411a46a47a4495804f01ca10445ec8be7179216dc2228443180911163a180451cce03f412a87d309ee5034379960e882324ac2088443903a1f243a88f3907323e0a208c0e5009e1044161889f11421eec30f8443113e1eec44c84330b6e3b2c506873f1a761d0c5c284f72c7a5132221c2c31132279c55e904907164ae44438cf088672f7c8568b9500fa1834175442f905a3a82208c3991c21039644c892b11722d5435685cb0dce039433e842521e2104422e44259f1e3b3a210d24b175d107649586ad0dce525a208cfb30c39103e4dc8d8087b32f841e1cecb170d0e360258dc4862b172c3738612861f11c477d846c861b172c61642eb89ee031401b807c84cb2afc0b489a2849b145c476423589ee18d403e82690fb61bcc01b8e712cb603141ad945d062a2b541ec421b8dda12f2108c5b7099a4532098c8b90e89039637386ad0b9619e206fc685208101bea6480f710b9015e2af8234809f015c0278131009e015c5ad839f12be01bc1d4842301ca000400a874701be292c1a1843121963cfc1388abf161a268c29294c70b16346c331824c809f015c5ed804e83bf03344b841cf938a15ca027c05701ca01bc40e80df09c636dc10d8d7b1102221c027858b161a053e5df8f0316f5037e02b881d00de36dc10d8d7b111222ec4b88da51cc62b3458240d7868a3a6a03fc155085d015e03f8057116e244c70e81cf1d2a309c696407f80ae1754072806f02d6026c03f814f112e037c8228bd117820f745ff8bf515ee4cec8428b9b037a279c5038e8508d6227c59f80fd063e1eec57f8d1d0786244c7ba84ff01ad06f61ee83431ad227cc3a48a0d1c760da476283bb0b7e054c1018f03128a25fc2bf417589d228920a7c0df01ca015c2e188b71142227cad587650c3e1eec4898e1d15fe546c42283311b62219a074c1df1b79008e011826481bf015c056c8b7112a244c69b883d131e29945f9407f9272015a031c30d0e361c6434685890799015e02b8c0501ca018a02bc5c300ae039403785d5015a120403f80de815b015c03780e501d2)) (q (ReplayFast.packedGroup 6 0x11400388b70142013c03f95ad0522187c1d580dd073e1c74243816b0b6e108c93380e5149501fe02280a10c3e001c0b5804f116e0344096837300fe0a44025839b12264cb48b4817d0d9104b609680a081a302840278007112a02f427b883d13ca050c5cb40a1808a02841cf800702d602bc5258169009e0eac06895ad09021a1c2db84230e8e499caa58487098a20741d740a1800e0284068c045073a02b41cf8741000e05ac02783ab00fe120434385b7084622dc00080af149605a40d7864b1342552c51e8a5d091a132c2f58c391c5e0334489932d01a218f4025839b22d2485a068c42308be0e9c068849d2bf102b6056800682331b5c1e6411186a60ec428440df825251245928512808b228430f8007116e05ac02780452b5a0a4438e80dd022205cc2db862101be04da088c8a1009e001cad6811881bb1c7406e87cd09c2345c83d8250808b228430f8007116e05ac027807f052208ac088904502be22b40c785b70c420114afc80fd04aa4b9c3f6839b0096244c1528145028e0ddc6c9418f9142013c148861f000e22dc5f0908512262e54996939b0736012c8b4807302fb159c515415f914204b603f804f023303941484111809e2284115800702d60a4405788ad022216dc3108bf50e8657e412a8de0822301ec07dcbdf215a2e52072c007116e013c0f440df8a2a2fda050c81d014102de996840d06a605f46d893c3032a0b7a057c923000d01feaef8006805b227c7788bf50f7a2fda003c02d009e001c40e807f000a02bc04b839f0e8e03ec05b40c9961a292a05bc07f000e2074016804f015e025c1cf87470756257c00a842301922afc55e8ff101be0ea41a080e504b60f7405b8a4a81bf01fc016804f015e257c003881d012e00541cf829102221c740b4825a815f01fc016804f000a0eac2408007103a037c2db868712be1b64211845f0a2e23bc6e88abf157a2b0c26285f713f62a144ac8a631e7217ac8d2868f0cca30e41cf8015015e1294296852f0e8e201449f82ad1239037e03f8423000e20743ae802d0a2e032455f8abd1fe23b644f980df149605a408c83a9161a0f747628e7d06ce0da40a580fd04460334173411980fe257c02783ab01922afc06f81691496001c76981c3158a255c76c8abd0a2e00b42408423103a04b424381190a8d04b613b8919048e334c1cf80150e7e2224506815f15524b4206fc00700fe257c0648abf1db23fc42fb8abd0a2e013c1d5842302220ea496583411caa03f405b848704be0e7c85080df0446283400c85b51ac60e9a088c00700fe257c0648abf1da6070c5618a631172013c1d5802d0902108c40e83531cb2044434283a70a7e3ad41d886d50259032603f895f0846001c1268d51002a1b540644173972a040e8428be080ff01fc003881d005a013c4508291076a0b3c0c78aeb17ba2f2c5f093cb020605cc8428437157a2e540de871d1751063e31085b7179e58645fb8437113e23b43a387c1157e2e644d1871d06820cd20b9c3b505220b3c5758bdd17963fbc5f093cb02061b6444f87c1086e2afc55e8ac5172a3fc476c8a8512ae1c7419a92cb06825524609806b04c216fc64e83a313925252081cbdd1c862f2a03fc04f005a22841da8007103a0a441678173115a47a403f8621179e2fdc6df908513aa2e6438e8bac80ff2f2c5f0807f210a040a0b9c007103a00b402788a105220b3c0b986212c322fdc44f818f0f822e620b9c007103a00b402788a105220b3c7f78be1113e063c3e08b948223207472c86b90d6e01cc1248aa9022104c64e7830e8193172c40e87c91e7204c444c82d9188e032208cc7c90231037e438881d21423ce411184c523b617a41ed80de816f05cc2e588b9103a0a0c3f0800b084e0ca405b904119ae1ae435b88890a2102de45c83db11b63be405b908a825b207414187e10016157a064d0a104261d4445c881d0cf21a0c35c86b7019214440964189a00e1b9208ccd170261040e38e8b94800f00b402781c5000a18ec00380fb805a120402783ab0d0e16dc4af86d90846117c28b88ef20a2552455e8ac314960ea44fd8a850026256453188bb081a1a3c8d28665029614bc2969561127e0aac58b88371009022634385b712be1b64211845f0a2e23bc8288abf157a2b0c2fb8b2f13f6298c2f58995234a30e41424007838a257c1ce863b005a013c00283ab0902108c22f8007073e005407d86230a2e09340448b4d157e2af456285b90b7617641e58ed9150a255c3bb93fb04060b244f689411636260c4e48e552206040c87691e28113022408c40fb838a257c0038015073e0e7431d802d009e001407d804f075616ec43a895f005a1204211845f0a2e093412d8b4d157e2af45618ac507963b645428a6312ae4fec0af810f03120ea472a91031aea09844f6898313a2040c0ec830e831316ec22f835f078a292c15782b5163627b43bb8a2f099a17743ce802a82bf21d4211845f074e07847328d75061e09844f689d081f707144af8007002a18ec07d81198752257cac2824c81f7013c01681c512be001431d8007073e0054044c8b912be0e74211804f049a2d3455f8abd090e268c542833f02d24fec20683c505560f5c0b380f7037607741584007809e07141d5802d000e172c0a84007838a18ec016804f04ca02241d483ab10ea16d44af839d0846) (ReplayFast.packedGroup 6 0x276477281d08167028c01280b3019202dc0a18ba2819302cc0a18c04816f02cc05b8341009e050c5f340b781362eda059c00500ca24bc01288e901662e6c5c78b950e860d042db85b3016a2ddc0fa94250c9e02dcafd86c31f221fa46d883392222212c9b0849a816b189406c8fa8816702cc5ef8065210a2ffc05a80b78c9e02da05ac065004a01345c28ecd0f7611da059c065246a0b0c03280b3004a02d4027908517c2229430f80b7800a07d449794250b661f4c3f78f911046452a05ac74317522e940a385b70882399c12a8e19084902ce03292350586009402680650166013c8428be10b661f4c22540b397522de431288a480cb02cc05a800500ca24b46574065816a019405b80a280cb019400240b781f60e744af8005016602d401284871a6a220405b8a4b09021b640968ac9019104b63df80c881f702d400280b3082e009469a8881110a47f409680fb026f3c0c5bb40fb914242b43f140b58166055407d80b5014503ee00284171e3d02d607d895f01f602d40b48a4b09021b6408c8155000a02cc01291b9214221e409b40b5816a05560a180fb0c760e744af80fb07561204012848708be02cc05180b70d0e16dc36c8169149606944d189a1106e20d4528868f2112130433286670a5e055c0aa863f045a095c106413784820dd207dc005016603164508033052102de002892d117602da059c0050166019406280b3122e0012062c0c50752257c0598001073a009424380051a6a220445d8a4b08823574064cedf073d02ce0a180c512be02cc06480c507520d04240881d016a028c04b8a4b0db20462059c143018a257c1ce848107560324148861f07520094243863b29ae0e7c0a888990fa613dc44385b50166367c057882d0349032606480fb000a152c012881d026d03260628025019203ec05ac005125a207405a40fb828603144af839d07560ea42408025090e117c31d80fb1496028c22083410d0e16dc36c954b1356268c733894b12aa095c1f383e5221600aa07dc0c5073a18ec000848101460eac1d48025090e535c1cf822f0b6e0db410a80b3800a24b445d8025029a22645cb84f7110e222c70995e9016a34ec42980b2818b001407d89170189051e8478b8e818b001449680fb103a02d401288a105220cd40a182cf018a04ee8498b98826f3c7c67384190ace1f7c3c395bb0f1d03ee012800501f634d403288bb1142187c09b95470c4e04ec60293af178104ee0028d3511760b0c441888100ca009409d8ba30fd62f2411787431dbe29cc60589bf13ce29d45b18c4b060a3514418843f0dfd04ee9d790ad172104de00280fb1a6a2204012812d9732421476f8bf681f7028c012812d1142188407d412d804a2fd45cc8bad17ba0d04027c5b7045e1f0c3a1804f114504661cf80150e8e082a072c5bd0b7e24fc4a183a302320752062c0c51746302c1da8cf8818b4ebc5c888ad19f22f0a05ac9dd000902ce002840701ca1c9c80784bc814722e4002892d02590096002892d0286028c012881d01660bf4062813a8167001449687e1103a190c2b28136814700144968417072a3c9c56784830382364c6d8888511ce0de41218f910082536a012c143018a02cc051802517fa257c6028b8d2566302a051c005125a051a012c025016603141db4025800a24b40a38005004a031400a839f1a6a02cc0a183a7075222ec5258343097202d40518edb16610096002892d004a051e16d82fc804b050c06280b302762094002833b0fda24b46da8ce7004a22e431588e2828b0d0406c8cdf1ad256341b58af505aa1db44e194eb0ae504ee002833b0fda24b46da8ce700ea59a447395ef063604ea012c0b305220314012814517be33d45f04145818a02cc2db904504ee228c210814517ea2e14a32826a828b1ef45fb8019170d00960598024828739a40024137800a0cec49688232cd2471418d85b119ce1cc4779411b84ba001207fc8811dbd02d645c88bb08be0ea44af80010c760e9c25c8a4b088223cc55f8abd1fe22a1405a40c58faa001419d892d04d213dc6da85cf19ce03fc941886d018a59da07fcded21ca1742012c3a9075618ec24083a7068209aa00cc0d9068226ac43b95b312aa263467486990d3a17b400c82311402009407f811a825b0efc4128db10c5637e2059c0b300090396002840701bb1c9c24d40d18c82148a057c6d50db2172c30940ad8b8647e47e1407f87be12fa027ca9714d2276476840458b6a16dc3738c2c800f58bc5384005800e011400289131e3e0a8c40e81a1015a00140038f1f05460684022816b009e01fa056d2351eba09e2050d51f100901fe36489231f1d00160038045013605ac027807f015a117c21183ab090216dc34380050522248c31d8a4b058610ac1ee806301ba0864503870f1c89018e0a688872471001603f80ad09020e7402783ab0846001c022809b02d6034400280e513ce297c1cf86870b6e1d0422f83411aea268443b80af2a96123467484cd1c5e0284099806281cb02b400380d1008a026c0b5804f01bb0e7c1a0868881a3001c44a816b00fe02b4240804f07561a1c2db8423008a026c45b89130b0620f44f28a650daa28fc1d392f9110e0532057c0db07e24732056c04f00fe02b4016c02d1679028611883ef1df101fe0038915116e1bc499b8f01015e116c0e08d00808b))) (q (q (ReplayFast.packedGroup 6 0xfa45ac88d1074e2ac409f8ff1163a121a06dc0050f220f3c240869b07520e7422f80db090e0d0408f813f074e0364000863b198e04847a58ab10f8a16ec2dc8ff114fa2bd449d413f82f204fa090c005079e120434d839d000218ec19693f71e9616ec50040db873a08bc002895f08ca0f3c240869b073a117c000863b198e2ac45558ab5079617dc7f88ccb14c61ddc26584cd0d36036c1b585e11e95036e43a80d7127a54744d38a3103c60042057c00f01b62ea45ef8121052202bc5f3806305c902be17280050522187c5f28bdd15d61f4c448807b09ee22642e58b95015e1a2c3e182a6824316b406dc00f27c6003c06d80fb9142188407740db801e2284148862100f60802024c005225e2ed2022c0050531003e0228049001e0e741cf874107560ea406d80fb0f7e121c0ab8f430242202c2ec876d01c5055e00283a9079e108c287813906d256d44ec85d7152d04e62f285db0ae90486002800f008a0e7c1ce87bf090e16cc024861f0e820eac1d483cf126e3d0c19d817d10160e9c06c8121044604e42db85d70dce1ccc39d856b00c2044c35781ed05c6055c1f48a4b118205d423f8727089a0a843cc810d04e905d61e8866f10fe330c7e5415786d236bc46841398f7e121c3a0813882430dac66a877681f7001406d85b3001e0114024861f073a0e7c3a083ab07520f3c07d84c50bb2179c2f18a0d152e29d455589d91c560dac211822f090e00f40ba812081f7001406d80450092003c1ce839f07560ea407d8157090e0a640bec1791e85055e3a0822f22c246c453485db152d03ee00280db001e0114024861f073a0e7c1d583a9074e03648d88487053216cc3a089371e8600f4405882d23ae38c42db84e90dce048430a87330e7634f40df952e8093003c1ce804507560ea40248005068200041e7816b0d2216dc2d9839f0e8203ec0be80d902ae0e9c3dd87bf0c9e121c025826f0a4505f6002834102d616dc1e79175095d055e0b585b7073e1d04069916d164501260028045001e0e741cf874107560ea41e780db009220641fc823106ce277c4ec8ff1189a2a5c55887770bba2342024c0db001e01141ce83ab02ae01220bcc33b07420b720abc005073e1efc243895f0e820eac1d483cf027216dc0ab850f02f200045964179800a108c2db895f079e1c242ef8e2b15622aac28b8ed9199606dc6ba81e682af001437383cf126e3d0c01e94a1292e202c41683a70d0a03644648d71018e2ac45598ff1091a3c5463c93fb15ea06e42bc8052827300141d583a9079e2a5c55589d90206143c465876b06cd040e49b8f4310160c4c7a586e70d0a525a06dc00f0271013e1a2887500b631b435280db009e040a024c95f073e0e7409c800507520f3c6128005079e1d040af83a9023e117c02484230a1e055c2dd85b90c1e2504b1a822914ea2af41b3894f1fe22c7a0afc6a310bd055e3a08a0d152e268c53a8abd14d22aac169894f294e0bda08fc3fb0d4a036cada4049800a24dc31a85b30e820f3c22f81570b6e16ec2dc86e7292e528439d8685074e074c42f80d90b12183c4ad8a19128258d44c48a75023e061c0244157800a1d041e7845f141a2a5c4f38a75157a29a44a78c8b294e16240db891c809f0fec352804f0bd505561fc82311bb9040e6d68b0e81f70fec35280db2399013e52385f719d22ac41b7876f11a1003e00780451501003e0028045001e05ac822804f180604aca328312809f0114007904502d616dc04d804f0d22213a027c0050b66003c0b5891f0136011460487bd0de218d430494970e762f1c0cd83431d9a1b2c0278b8b0ace2e840258a2a801f00140818c03180a01145ff8af701f616cc44f87bb260618d44508625170a012c021852309de34f4a128bd1028e279c00785db168d051e69580648287172c37386350b66525c39a867d126e5262081c0fb008a16cc081864f0286227c3dd93030f7a1f0c025804318162bec0a3852309de3fc42628d3d114250945e98e5b1d921dac3b085db06c9051e32785b3173a1fb402580430a4613bc69e8b6d284a2f4a0a1c005023733046044103808a227c3de83c281f72084022c0b500890376002895f079e117c06e40e3952e29a44ec87010eed037628b8b650845032637385cb0c2d02d6b1e87d3029a4a0c136404584e6001402283ab07520e9c06c895f079e117c5a38423016a187c3e984f70b6639c4633852109ce01342b48f42816b001402283ab07520f3c1a0863b11321f4c27b86350b660c5463385b70d2209ba022c433008a3b2c5c2404581922264022812b1142187c27b831506821d0c1894045800a53345c58341008a02d2064cba901673b2c5bc40b18dce0c32051c40501b901960028bd119ba300a012c8c102da06ac8f28112800b01940028025103a02c2012c06501460094aef8e1112be0e6408d402580ca028c00280252bb638440bc80c917be2e1431280b311450326002806501463844aed8025016603245ca8ecd16ed032603280a3000a576c45280bd0206189405bd085170d02ce3dd95152605028e051800500ca1af405980051a6a220c35e94cb125e239c20d81b4816730fc6d840a381660e7431d80a300020eac1d485b7019202dc4af40c9804a121c032800505ae2a641cf40b78b6e0094243800500ca038c05b9235149502de117834329a6) (ReplayFast.packedGroup 6 0x146048d2b19b9038e007803100b6227c3dd9303067618bc3b280c787420a7c836804b020a099c6c7405b80b6003c018891f2b56228430f889f0f7616ccb2786f51c961cec19b8de9097a06fc6a1405b9982038c08d8031001e2ec46058bd3027e281c450861f0b66016c35486e70e6a3f5c0e9936c80b700c4071811b18162f4c5d888a1018e09dc007861f07e61c242ea812b00b504fe0188bb11c9e2f4a071ccc1126e003c097803118162ec457d800f0c5a031c19d89370236175407189e7157a227c3dd8fa702fa20b45c388eb0daa1b8c9108e4b0d0a0b147168ab115663fc42468341247631e47fc8b6881c7411449b87091a562a141b08cc70f761a147d38c21105a212c63c82f30cb604ac6958a850152474450691d3198e38341a3869501c504be35486e72441046e00280310235038e2b983a3138a04ba063c0312b55011e3ea883d112a181c37b833b110221b447d8d26807319043e985b3008e034496182ef05d221b494181ed007100c601880c7001e227c3dd88a103761f8a035c34319d900c603580310792003a063c03115c2003a035c031001e01ac44f87c3107a055c5cc406b806220f448f85b30fba027430386f715fa220497c405d800a4fba018c0c7001e00ec84c80c7037200c202cc00517ae2c0c5e3941f06860f744ea8f3f1e42358411294c51a9211b417d8b67139e0c9c02c805d00d645941634031800a038c0188791027e2bdc6018bd1031e30bc0e2cab1156e3fc44ab8199886e10b209fc0e3001e031c2e280b1027e06f40a68ead15561b5466590ad026e0662071c0c701c606e6007803b8faa3b7c75684f7196a00ec5b9842680a708a402940e3801e031c2e281b901c6053459f41b98372003c06385c51142227c3e18b99029a189c5bb41b9801e031c071c6a9008d031e07180c703862fd478181cc835f18bc0e840c781c6003c06380a30343093c5fe40c781c600c400781b9113e22843dd81c5018e187c5c48b4b00f609a47568cb5037a07441f9812b1102222401d86d502522adc18f83311f62553c4ab8e5c818f070c071405b985e2ac41e58ff1035e30bc5558ccb1d3a0fcc5588ff1149e2adc4ab8ab3091a1d0c09089a5139e068417c805b0a52079463c8807022e20dc41a80c715ea0c9c02990f8838b227c3dd88a10372038c00781c50c3e0cec0e8c0050b862d2c7568cb5007658bc53885ff25061b442b385a90caa47ec43441c59142187c44f87bb001e0bac73882691d5a32d441694490daa373478a41c38146003a0decedf0c5e32d4663962f0d0a383a0dcc00501c6003c3ea88a1014606ec4bb40a38faa19042d984f104d2028c17541458d0a001e76f8cb50c5e001a071c031001e038c602818f028a06e20ddc5c3112106e60028c0317a230bc450861f1a56170c0d5c899091105160028c03113e1eec0a28bf510aa20b445092430fc5063e002812b1805038e84c8031001e1754071813f113e1eec3e18adb031e1c24320814517260fcc61788a115622aac55b83cb1fe2332c4ab8e9d035626944e781af05f2068402d81e5022e2d1a0d7c2c5046229b496191db019a4c3c3bb41ab82422e4a0d0c9cf149215cc17c81db0c51048674e8120831f2e6442a882d02af3c0c9218b76828b24dc02380d12586018419c8fa7250637b465a413f800a2cd2090caf92c721df2071c89f000a04ac40b40d1926e1f4c02385b322964b0a027c7d30b660342018c04f006202c45d68f0317a902be44d88a0809330c440282cb07f900c6002804f176e2ebc56f8bb5001e02bc5d3804901c62afc55e8ed91a562a1456980312a02272c4648005176a1a5c56f86950c1e3d8c5d695eb024220b41754121900a200c8f1852f000648ba071cba7176e036e7a38d50815f013c3ea800f027e228430f889b007a09a473880a3996a042c941408983e6028a027cbaf215a2e3a023c7d30c825094a0c804d250613d47d38333097900ae2d991ae80330fe411891dc801f001405783cf07560ea400c80010c76003c0b583410625003e00280af0846003c24083cf07520eac34d8e2b1556332c4af802b002a0932015c0af001e0ea4002842309020f3c1d5869b1c562ac42fb8389074e18ec1ce8047068200aa023c481029a02242e54019800a02bc1e783ab001e120434d83a9003205ac6f885b7000218ec525864b07d2550a00cc005015e0ea400783ab00320a441a08465079e120434d839d12be00ac1cf8741008e121c3f6833b16ea088c0008cc701c62ac42ed8ff106d5011e3a094b7045e1402015c005079e120434d81510b6a000431d8f4a803300141e784810d360ea41ce80db073e1d0400c816b124216dc00083412b662a5c1d38a691cd6121c0bc82fc8033001406d839f08ca0f3c240869b07520e7422f895f0056121c3f6833b00320e9c166817900960a7c1d0810516ea21a477682672a824bc42cd951703a60e1c38d4019800a0f3c1a0811f12be0e743a084810d36117c06c80192b6a16ec2dc83f9008e05144f38a5f157a2cc44cd8a9d0716111c31f896719c62bd2023c005079e0d0408f812080571d0434d94b7045e1efca5c802b023e42ac3078589137e297c53a8abd12ba2744517830513360a2c008891d03ae011a015c875068a0d1c027802b1481036e00283cf09021a6c1d4839d01b605ac22880011496)) (q (ReplayFast.packedGroup 6 0x17a011c053006206fc287842312be006438483a9073a117c00785d5008a1e4428b80dd068224cc5a382d316be0f2c76c822908d2000431d877106c22cac50384a700450116018895f00a6117c0df839d0752108c287806500620e7c0df850f0846006438483a9073a117c00785d50002005402281551bba0d8463b82130452281c53a8abd0d7e020a032c343015210c45038abd11de43e44768b5f1a922d9c17d822f0462340a02fc2e30806357c390815680b7376c39b873303e607b42d884bd263601cc15c815680a700c44af800f00620ea400c839d037e00040aa863b126e014c01c800f01460062029c5d50752117c38481bf06c22af453a8001073e046c00a8ca71d06253c5908c8b1ab21b8c426890d138e0d042208fd123c629640504019806212040df805302d61a2c1d4839d08be003c2ea80010c760d046638f4b15622acc5558ab70b7e16f424689cd12ae006402f84230a1e2cb46dc822f046208a452c893b00b5017e07f812680b7274c4bc8064803305ac24081bf0d1600041d483411e963fc41e5839f1cd6121c00c87bb00b60c5c211405b800205ac1cf8e2f0b7e12040df845f1be201d452583a71926016c118822901ca20cc11f4019879600041d48e6b02d606fc34583411e9616f42df845f0baa0064644822914b224ec4e9897900be108c2878b2d00cb03a417c405f879600043b884c5037e0ea40b5868b06823d2c2da8df114960fa4317954480a7014c01881bf0a1e06bc0078031073a257c029806500be108c06d895e80bf06fc287842309020ea422f85d5073e1efc0858abf157a2b147f88d2b12ae474c82b90051196017c3bc876b13a225fc1b3836f05f20d1c82c410b88461204308839f1e321d040df850f075217540858001185e2ac41e580151f8a329c63b8c750872284448e8777138e08c411482b6835f2af4695820c821718440df845f068602a479f84311e42279c5038581130223dc234894c8107020c6ac405fa3a6415c802858880a700c44af848107520e740df800f00ca1eec029839f0002017c52581af090e08bc09687590eae32d427b800702165174b07868506820a045f441af8062003c1ce806500a60e7c3dd833b0289056e57c8d39122105160d7803a80bf00c41d4839d037e003c9648ab11fe22c7424391230075014e4af8481075206fc2ea87910e82000400a814510aa0ecc02f8ab115662aac1e5848d19964fec63c8f191ab2329c50886df0eee08c4029405f876606fc22f91d320ae401431b805f0b12272c50e815b157e2af47698a8527f631e48f18d7d0aee12a42764145875206fc525806d8152279c255879720e10196018895f09020e740078065073e000431d803107520e740df800f00da2ac455583cb1db2332ca4892931dc6121c1148341036e2a5c253803b0db221542df8307106a18fa036c031073a06fc00781451c590016002806c81c300140704251800a1c1a127c0050ca9092600286ca845b00143404225800a1eca10cc00512ed0856002829a84270014149420d800a1932105c00519ed080e0028b42840300149b341fb800a53320fcc0051ca507a6002872c83c700148d141dd800a13e20edc005283d0766002881683af00147be41d5800a479a0e8c00523f5073600283fe837f00141e741bb800a2f5a0dcc005176906760028b8a831f00145f24181800a30220bcc00517f505d60028c10827f00143694135800a20aa071c005180503560028ba0818f00145e34065800a170c4af848107520f3c22f87910e82000400a8c2510aa12ac52588c100ca2ac45598aab07963b4c2468ccb1f0a1dcc63c93fb19160674475406590aa30943a090571c5a401434286370b12272c03086d50dba1b7c33c891d0a4a09c463c830329c62a1a030cd591ed22af48f18efe80b70fa41a186a101aa56d2018c0050062016c5d78c03001e0184a32812b00ca2f449fc8c2f165a228455880cd1fe23b641b3889f04461eec44b80c71a86282c07e8e851781031e002816b175e300c0958bd1185e2ac400785c72b563b647f8861f17fe2fd43f1868b15fe41b419883910bea22fca85835b29ce099c82583d103f60e32032c00500620184822805b17fe2ebc601800f0b8637c45e080a913ce29d406386f10c5a350c7a780fd09d20194416879b16224c0a032c13508523952030c00500b6300c03093f917a2038c3848c0500622ffc5d78af72a4e4114095806515662aac55b848d1996255c401927b1ab235242bc890d0dca14bc33080d7152d045e47b811726d90186002813f01c624dc02d8c03180a00c45ff8baf15ee003c3169527208a227c981803d1e8605f4af791fb028e2af46538d5908521b549108e4b28821aec03082e302af05d41ea81291f99051e0958d2b150a38346638e8d10061a54307852f0cb6103a09fc0e3025f003c08dc937025d038e002805b1806038c9fc8baf180a051c0028bd117ea300c55e9457290d038e02d8031001e031e44f87bb2606023c03ac62f0676031a02dc0050062003c2ea805b01c605ac04d8cc118122fdc57d868b208a331c0958ab1156e2b2c85695ab1fe2255c5c38aff108a0d047a585bf0b7a01d45e983f3247a234c72d8593030208a414e4075924205e403a40e3800a016c01880e3198230245fb8bb118162f4c1f9811b157a3f5c8cf8d508237) (ReplayFast.packedGroup 6 0x91443485f504aa0c644b79103051e05b421481d4825f05d45db8bd91a5638ac6b48bb704020d042ef902c80b301640dc8bb100ca2ea400b88c10046003c37385cb01fe2e9c874889f11423b2c84287bb0c3e2de45c785b316a6010c02580a51d3e0e1427984ef0926311c097835b00e61a0c1ed824502da37d425e405981fe0194007875d00b22f845e9818115f622847eb82d3168e3fc42f288af0331016607f8065027e063c0f180230dce003c2d987df0c6a3b2c842819d01aa2d4c025820b09260d0403980591cc904fe007802300ca005c07f81470dce16cc31a889f1d961f040a483f3105e04fa0a4c6350fbe16cc2e586e711822df45c98b530086012c05284f309de124c62380730d0609140b6816f097a1d54458414797963fbc1f986e70b6618d409fc437025f04bc94e401780ca008c0078017181605d44af8bb7179202a44f385b30fbe02bc1608bd9210a193c5d186e700962d4c24980731efe0166122833704aa570a00bc06500461c24007801707520e7c1d58a4b015e016209dc5790dc901660df80a9157a281c1f4834308be108c08f8b2708623cfc6a4846d1ac220ec431401781fe005c0dc805904ee077200bc0230c6a16cc07f86e728d2005c5d88ba7174a10c4874946f025f53cc085c6852ae9005e07f946900461c24085889f008a02a40368a07157a2e745e99459002e04ba085c0ff00460194384800f021602a455e945f01522af44f3834323d2358491d8188821718d42e586e71776042c765887b0ea61d5461d8b7a825f35240f3410b8b662eec765959f16f62d4c28840ff8046003c057c9370dce525c05786af070902be49b86e7292e09e419c811280cb008c02dc61b001d011e1c281972515008e0118065008e0eac2db848112be1b640df868b0752000402d8e7910aa4d2ca6a8345068e2aac41a8837157a14bc31f89cd11de06c48d2405b8b6e1b640df800110aa0c4c3fe94d480470194240895f0752117c0df80230f22003c3ae804707561a6c02d8423038a38aa02dc065008e003c01187c90ea2016c58680911495016e0df848107561a6c00787c90ea2000404a833b075206fc00787c91496174c02d8adc80cb003c01187910eba01940578bad02f22bcc5fe8bcf01fe011c5ee81c50be102be011800f01fe011c0578082814320b442a40658046003c0508065161a2efc02387511142187c14890a909ee567c8f882cf25064c6c441888b05a20e1206ecc5b1ea2401c57c91ab1221019600780dd00c902860508047010503fe011804701d3036c4504095913223ec213809481bb2d6c00740a18046003c02380a1015f22841da829121520b3c416880b10a902860078023014202bc02387c90ea2024644c8d3b154a1c9c0bf80910dfa025206dc291016f172c0a640af808e028458680ab915a2282050c00f0046011c032c065114102564608d3b0b961c9c25e816d0d0619f410e855d027d019614882690ca1011e0078b5b0047008c02380650752257c1d58481037e0d0404a8abd1a56000473c4095837e1a6c243839f1e323ff4000801507061d1c73c84471e962ac42dc85bb1da60a32032c0470276008c0238ef102e5011e0118047037e257c24083ab0d360194049c001002a145c6b84065875612040df869b073e0ea40328001002a1d1c73c8d7110aa2ac45598aab11821234665880510063c646ac82ff0a4a1b5436f891d0b961a0c33c8341141e059c0f490f700e615042984065867612040df869b0752003c3f08a4b06860fa456e95b500b7088c06c8b75074d011e01193db0046011c02d8bf7175a22845e78af302f239ec5ee405b8046011c450862104562ea40c78aeb17c20fcc21b89331ada2ef2023c023008e0cec00787e111420a4402d844d0209016e19d87e105220e8408282cd0292025411285af0039011e02d8bf7175a05e40238bbe80b7008c88e806500b6020e778818e80cb3bc45dd405b9de22f84023c06d113d008e0078023037e117c1d4895f073e0bc424380470846097c49940478046003c1788b0d1496011c0074053981642145d14023804604ec011800f113e22843dd862709c600c405b8b76808f170c27187df0c5e562c4b880311bfe4b8c59c8cbd15a2222427980ab1b0901165e190851721008e01181cd001e1f84271862f1fd61ea41c2896d228e01cc51582972aa1008e011800f0eea02ba011c023001e1f840bc84e300623c0c0ce40318b8618cc55c4023801e008c50a94c70eea1f84317958b1bfe3fac3d4897114ae1d4c1c291a1165225b430b809300e61c9c3588cb30da1008e1a094c70eea18bc00c83e9029d00668a28c7b019a1a14ada400f8062008c00c891f00a600c40df80450846008c1d48019001e02a44f38e031cf9011601880230032247c007805b073e011c022405b8062008c0ac83a90032247c1ce805b1622121a02dc341037e2a9c1f480538c12292a011c023006200641d4800f00a6117c0df895f0846145c1a082d3000218ec4d18c2f0b6a34ac31681aa80a7006400781c3008b24dc01c402380620e7c011895f07520e740df845f06820114211851712662d7c3cb876b11da35ac6174045806206fc1d4895f00460e7c0368a4b0032003c1ce86410f7e121c3a0845f126e00f47a1817d105a04bcaf781d1028e2af44758ca70daa10a402d8e4b0d76)))) (q (q (q (ReplayFast.packedGroup 6 0x3641b3819d0fbe525c6f18223000a07c4055405b80b60062018c0170032247c378801d006201ae2d988c30a6e01ac0e092ee8063005c00c891f0c120074a3486f1013605ac00782c300b61f7ca4b8de30d0a00140f88db9044602aa00cc00f002e3a2c018801901f3086445040198062006404440d78d162f7200cc031002e05ac0078019009a00fe3ef862f12e2138c7f5819f0a4616bc1274019803a003c3f085c3002e026c31783ad07e60d0400c4031806200fc041c181210a035201fc031003a005c04d816b007e0b841a083f3015201f63a38bab27b100fe00780278fbe009a018c00f006205e43ba80828063007400b809b001e00c45fb8bd306820fcc450861f1126188400c8be08063007400b809b00621d1c01f82e1002e026c1a0816b07e62eac5ee868b1c5656d46dc8ab1019a088c76c89a30b6a01f2055c385185501f6025863d002e22fc04d8341112e00740078503197a419c19885f504aa0e3c07e86192c1a13bc1ad8a02807f0d040b59469007e02ac5d589e7140e511c5e58bdd21da1a2c5f795b480631dd4007402789c600c200ec0171242026c0b58609068201f400e81bf0002292c1d583e90d220294013401d80fa005c007801d0167049c440816b0b6604bcacf8c9f03e6092203cc1270de253ec441861f1e9e01b47b0401d80fa005c04d812706822204490816b001e029403c818f02f206042db86870c421d1c67c954b2b660354262819d0fc20cec1d087871bd2207c00e40a581f2049a03cc07d00f2022614888a080f3005c04d89210c1201f409383411106225c0078079015602a40448b99014a187c67c40a997c23bc45fb40a5815229d44f3874701122e6497387c1071e29bc3cf40899de24f6203cc9210fc20cec1d0859904660e140f78079020901f600b81271d82003a013c1bf119e2aac4f88ab3091a292c22f839f0e8e38bc325820f0b7e16f432c893f056a0f04331880680473b040934017801e005c3e48023004e1bcc05a80298b6618d427b807d269d009e3c6800e802f005c01381bf0752257c01484230a1e0e7c22f81bf000200543a38c2f15662aac2468ccb27f638bc4018e9d1ab2329c17f852f0cae243406b8a82804f00a40138c0b02ea2edc5ec80170046003c30d8be70be222845588ff104021d1c1a08138804f009c5d88089210a2e3a044c023001e186c0138ba900522ec4a9480b30e8e005c011800f0c362ea42db81b90d222e9c56f85b30086029474f84e9098a36fc65d929d030a35c455f834d06960fd459d8941074612c2013c023001e186c0148017004e02241ec40dd8f822dda044c61b0112063c069cecb0339022604485b71d962df456b82588113186c5e58b7f07e610dc6418dbe804f003c01180170052043c30d8709004e2bec0c08be117a63f5c34883f305a60d045a3831d253a3b6406981a902e1009e013818f041616dc5b78ca6804f2284044869101ba009c5568ae681bb16dc3a38341023e268c43b8313157e3d1406e408997962bac3148259126629242df85bd04c224ea02ac6f303da24dc3168cef0e6e5974a1940298046003c0148017006b01b43ef8937025e0154044804d006a02ec98d84852aa1022609786350c361f7c2d989370a42124c2798249097a0ccc04440bb926e52840fa8543006d015609786350c3624dc02a833b007a09240f99111011101b60f689370b6601ae3798f6a805300a4525800f0046005c1d481bf07d20d0c1cf895f0c360eac3488001002a04643a38a828053008c007861b002e00a46058175176e2f24af38be707d21d1c5d540298046003c00b80290372031c30d818f0b6e0d0c0c081e32add00a6011800f0c3603fc342801700522ec45d28ba90b6e01ac5d3946b113e51bc55887932ac901ae007861b175216dc3a3889f0f822e3c16181028053003c30d870902760d0c45080a907d2328456e95b5157a227c5588aab156a00a44f8806d28be1b8c08b86e101762f845e99459175651bc3ff806a817702a455e94e50176243208bc10f0c4a045a05dca21130a0fa41a18d330c5202ec5d5874b061501b60548abd001e186c03683d929421b54a1f413b801e04ec30d8bbb1786227c76587c116f62e441d0803481ff008c007861b0b66005c31a812f027e2edc0dc8ba517522e9ca34869108623ddc07f831c822f02a4503834317962bac5bf8431022d04fe0078023025e186c00b813f181605d45e495e717ce51a40548bab113e279c3ca93de827f003c011812f0c6a005c09d813f0686186c2d981810376076c0c783dd0b6e050423681d30e6a1b546564141941228144d18ccb113e1e4c79f413f8046005c007812f02760d0c30d946901522af444f813f0daa3c844758bd317961e4c5d5413f825e18d42d9873503a602a450391e908da01b45e9413b801e186c0638bc315c62eec5dc85b704b104be31a85b3126e45ac39981f3006e0e14199827881ff1b54aba4059926e1abc202819302c1005e01180b100b206fc07f850f08460e7c4af83a9002e230401187090dce172c00080150e8e30bc0328ab3140e2af42468d4911da23ac4018439027501966958a851192200c342814080b3005c0328023001e01646058be7015e2edc011800f0dce172c09789e71142227c76590850c3e1eec5c68ba30b662d4c021804b070a13cc2498073066e) (ReplayFast.packedGroup 6 0x18547f2880b0daa0f6c4508fdb076901e6002802f2a0e2aac66588a10c3e02f406d83b5045622b40838d05040d0116002802f16b600fc44c8ead0b86033c0de814d04123bac36a8aab0c8e332c7d681a0807f0014062802f000f00140198b5b11323b7c2e1862f019e001c0de82090e7e04ac2ff8567156213149af83cb04461ddc59f402f807e01e4022806b005d00fe01f8181015203543e08079008a06ec0178747018e05ac0fc8c4513d616dc53c8105031d02a603c8045005e01ac002871d00f200bc002839b123e16cc3f6864f0086012cb2785230966058c37a8e4b2ce101e603c803f03b901e601f80f9000a1c7401f800502f230dc0c786210429011601f8181005e011458880d500f233e2022c03f008901f636d80be808b00140c080d9043201143538cf901a901160c080d9043233d4071403f805e00fc03e806b00fa227c3dd804501fe022203ec005005e011401f889f00fa1eec38e80b280fb227c01f8045000a00bc0b580e101521c743e08b9117260f8c1a4807c82334e4c00240b38c36193c2d9891f02d61bc49998de30ac6066c124403f808a00bc059803f01b204643e096288233001402286a701b204dc5cc403f805e00fc02280b38c3602ca01fc0d9000a0114353804d005e05ac01f8291114503660198004808b00bc095804501b2247c44f87bb260616cc7ba86f502321ef45e18bd325020f8c55b88a112ae187c39d81d328e611b208cc5b3123e04ac5e08bd125020f8c55b88a112ae187c39d81d3267611b2035c6f1123e01aa082c005047616cc078891f0b864e2c57f8309020a4bac9b040d9800a227c98180d90f7a2fdc45086210c4e2f8448d8b8681b300145fa88a10c421f8c48d8bde808b00bc822812b02d603640228bc317c20d2418940d9805e227c98180d91141045e3168005126a4da41438921112e1bc46a18e0b0ac2104c19c8aed08a6092c233810d08fe2c6208ac005072e080a082c6f10c5a4ef47558f4e81b3001430f833b1242170c0938885097e24943f695a4808b56ac002802f113e1ef45888033167d00be0028045005e04540c781dd1d961c740ce4045800a041406c802f008a302c5e48bd907c60d248428ba30e8e2eac5f3837d171a34a430d8bfc808b041406c802f008a2f0c5e9811707c60d2430d8be10d222bc45d5946f155627c43ff8ea6808b03648f481050232048c02283e319a22aac5028af12502352c57593e91e121a5c1a48abd064632ea022c02f0232011413b811e82472ee45e583490b6e32ea08cc00501b247a401781230232227c45087bb19a2187c55592811a96202c342815d04a6229a08cc02f02320112091c0d9005e42145c981198fc203fa085cbe10c4a2e1a082c005005e04540828c0b17ce42145d18ecb04f62e32082c0d902162f4c5e183e323d2046438486e7020a2aac5028a3908da228434281d30c3e4822085c0d923d2046408a86e7113e1f046688aab140a036445091e9005e18d42d9811f02460f8c0858d4a824700145e58b930c4a09ec5be411f800a2eec5c88ecb04f62dea08cc11527b6036408a8117113e1f0408c8b951de22e6208cc005005e09ec044411797862f4ca2c8beb17ed04560178103913e1eec07f40d9800a040c44f87bb005e1a9c07f8033009a045431a812f0b66124c29180d90492135c3c2819f06ae4d7a08ac0c50009040e002889f0f7600bc05780c501ff00146ff8e5f12e1036649b87df0c6a16cc13c8a452366148204dc0050c82155a03ac6a5226900be017807517be227c3dd93031de22fd40028bdf11423b2c08b8b8480eb03fc0028075022a47a4017809b19822f4c44f87bb260602a431a85b30206036445081178042010a081c70917a60f8c37381031556281451c810b821611b208ac02f022a2f7c00288a10c4a00cc5c2410388820d246658c3502063ada08ac02f198222840028be10c4a00cc5c34105978611041a48ccb186a048c081d23b1ac206dc37240ff9982302a017d5ab005e01d207ec005048608e49618190811f001419d83950c5a170ca5d8f27196e16c435d892519fe07b46ed93e712de0a82017c0050b8600bc316809b011e4da444f87bb036a16cc0388abb06ae11d42ce91e901fa0f8460540fd81fa03645ff853d15622aac76c8ccb20e21e5c95c40d987c61ef45c38349114203644f38a0720c2045423640d987c634ac4f98d4b25020ef43af865d1419023e002802f0b8618b49b486a90dce51842d980d91f6a050c39a84bf290207da017c075005e56aa03ac1811982038a017c0750136227c0028c37011e1ef460583e317ee2e1c388802e80eb03f444f87bb00ea0e4a07ecbd319822f4203fc00500fe036635891bc81372f0c6608bc081330d7c002405b8d36120200ecfdf003900c63e688950ca242a427b863d1c2a211c833960a803b49f45ee401781fa107a007c6912c062322002c00f000a1d4491c8016800b005c007816b01360074002834100020e7c3a381bf0a1e2eac59681df0755006641e891f0fba16cc04c809d1d11001600b8019123e007404d800f112e1bc4304803103760d0406383dd000a20f43a887c906b234ec9de890504aa021c48481cb03ae06746a189e713c2063a002c0170136007401881bb0032247c30480c707ba0d04378816b001e06043a3805b031e16dca698b9f13b2)) (q (ReplayFast.packedGroup 6 0x120cdcd190009066677a8004832f191c002419386aa00120c8c6a7000906362ce800483130e9400241858f1600120c1ce5f000905fe550800482fb469c00241799a2e0012073c0e70009022e045800482ef0d5c00241759ede00120b9d4db000905c69b4800482db252400240bd817a0012046c08d0009059648c800482c738cc0024161897e00120aec3630009055e2d1800482ab0dc4002414f996e00120a6c09907f90526a0e8004828f3b540024141a7ba001209fc4c9000904eea18800482734e340024137a706001209ad3bb000904be935800482573e2c002412390ba0012090cdd70009047e7918004823b3d04002411993b60012084c975000903ce079800481e303c400240ed81da0012083c379000904161bf800481f70dec00240f586a60012077c409000903a6205800481c7100400240d384820012065c2470009020e11c800480f70e54002405d87360012029c397000900b600c80270fa200b40318026805b00b400280d900320d4c06295aa804f009c05a800500a600641a9805d0152020a013c00500a6017400c83530152035406c807b210a06040bc81750376009c0c78621023a374203dc01900f6017205cc437179502a6002839b048e34c408c4053800a017400c871d0152193c2d980cb0172014a065c0050fbe1c741a9875101362a54acf926b00e603b41aa816517d24bf406980e3116a144c44180ca81c700143a8959f24d61f7c04d928d10f2144a069c00524d60d4c7cb90fb251902e6002889f01a602a4384805d0e3a036400c8027021e0ecc05a914301b616dc34880e301722afc55e8ac50bee3b6469589fb12ae1f5c93e8e731e1203a49858dc918b61de44c889a901de11c413f8bc5245d03be0f281ad034e4692074c9fb00320ecc5ce902d12b2316c1a686c68173001402e871d0032227c06c80e301a6009c06d8691228602a42d987090fbe043c1d98e9d1ac223b44168aaf137a048441b89a5123a264c0748ab712ae3acc07780b9155503be0bb8183070a28da05cc9cd186a07945b48471017209fc91740e99d3a49f440a8b5681c710dc8a140db972a1f045f040d38152006402e8005118216cc32787df0dce172c5a9850310f63e7a054c05d004e4f6c002889f00ba1c7406c802701a62f2c5ca87c1086e02a45f040d3800a227c06c805d0e3a009c4508ef104562e6421b87c101522fda04ecb990f822fda03dc00506a601ec44387530eaa34840b78dc680f7001446087df2b3e568c935807302ce03b41aa851280bb0274071807b00b9027604e807b016a56aa04ec07b021201ec06980db013a56ac45087d301b208ac5cb84f7113210dc709812b2bd220b46b840db817e56aa069c07b0032034c07495aa81a7001446080f10b8a19249c485ff0d6a1ac426a807327ba08f40b78b2480f701ec07a88a080f7036c06993e300f603ea06dc0db113a18845fa807b01dd03d6002801906a6167401040d3800a036448d807b01a5036e00280d912362f7c660807b17c1035e035829081a72f843de8bde805f00143ed84f7183e18bc0178b4b23f254ac25f40d19a9a0012067c83f0b4a21a2021ccc90009008600280430fda0082063cbcb0c4a2df2062c0f50009023e374821a80f3001499e94bb1daa4f5418d880c808b001419d89370b8618b49b480fd011e0a849ea9541010e007c0f68cef08e90106020800480671f7c7de402f87be0012014c0b50089006601780190ea248e40144019803200bc014883d01c642b445080d50c3e27a427b91ef0b9e1172014c02f00521f243a8801902ea031c01981bb113213dc85487b5105a095479f8abf1db2075a019c005003200a40178b5b031e0a240694029803205d4063802f0fa601e4019818f0b6e031405a81fb00521b548284033803200cc01780d10147001432087d30b6613c41ab80cf014602d4775864681a3228410c80bf8b86053203cc02f016201e4074802e80f300cc017803b800a171476f814d007601e2019c005003200cc0c7802f017e031677881788067001400c80e3005e00cc046805c807324dc01c4033803200bc0198f4301a100ce002803301f102ce0fe8004813b1a4406b404f8cea001201fc7db09ee09a42e7948e805700142af82391c81006601787d3007e16cc062804f107a247c00c809d005621b437a8afd05d2116c0e08e0924bd013e002802f009e02cc01780b5007d026e00287512b45013e00280c5007e16cc01787d316b619042788357020a026c0e880db009a0ec402784df091e04d206dc00501b60bb417792bc81b7001496183ed00e5026e017803f018a04145ad812b0fa647a404d804d09ee339204dc0050b661f4c32084f106ae2d6c0838869105a4a0c0f5812301361a1406d409b800a190404d8735047a1b5408f92bc824700140f5864125860fb439a80730daa07246a9811f87b63f6c084c77b1809041e00280f10b661f4c32084f106ae54e49619347067a026c43e8e12820b00bc051803e81b7227c6b887ea818b0014017803f017f00cc022c7d300da00a40c680368073001401c808d1e8500fe0178045007e001403180b2807f001401f8045005e48e403183c900f30ec45504045800a011401f91e9005e1f4c27b8079015202ce05e88a0815300143a8959f0fa6568c039889909ee0b64a2687b5029a18f408480ed1baa) (ReplayFast.packedGroup 6 0x1bbc03d89371e861e64a4b8927025500ae03d80e302ba033a013c0070056121c0068027075616dc525839f073a1d044af844104be399a015c007001a009c012839f000e0eac49b895f00561b5401e8f43292e15ac03c402b800e16dc1ce874114ee0692013c007004a292c1cf839d12be05a42208027090e1efc62e8c4a804f01ec02240258016001c006839d12be1204345801b8db2004e003800b12be005478a400d800e002c00c839f073a1d044af801b004a0eac01388c10002005401584870f7e35bc53a8a7914d62a140098ac12aae3e144018805044e132c155800d0332289c214854511e500ae46080e301ea24dc03d833b028e19c40d7890103e600ac393808f0fda3d0c6f5806f0cf21aac0ab4027800e257c5258169004e121c003839f04be0e743df8441002a317a013c01b0dce24dc01e94970d5601e2012c11b0037001c005895f0902006c01283ab0d36223c46080e3000e002c07a839f000200546638ca7156610a424686eb07a10096003848108ca0e744af839f004a121c3df8d6f1da62afc003801900160e745589057150e0e7c3a08001002a331c10686a100910096003801b118217142ea80e301ea0e7c1ce874112be01ec0cd818902c203ec11186b1036206dc0008015010a027c07681090daa10a439388ef04e215bc689401b800e12041cf839d0e82257c5258169004a0eac00d84870f7e097c0198abf157a3b4c4d18d2b1c7a1e7c2dc80271072285a00dc007003212041d5839d0e8201041d38291006e011c55f8abd1db2268c69580270036270a023c44124923c64476883b0f2e244490c8027800e002c1ce9057004d00de003800b00321a6c1ce87410622057c0198abf157a2b0c76989a31a56298c0138f0b1386463448840338016001c00c839d0e82057c188844124923c64477891111fe28740138ab11da6268c54e94a31b51009e003800b00320e7403a83eb0ae500960038169149612044af839f00fe121c003800b00320e743df831104be11046258e6513ce3b6441c8a6b1a562afc5269057226e492420a401b84c241c200cc00708bd002e0df8007800e006400d800b14aa00ca00dc02700160094003801b0016227c00c81d9006e0e6411a4037800e00ce01380f88037006c00580270049006e003800b004e227c0ec801b006500960b188a0800f002c0138033004a009c0058007076205fc76f4007801600e400340258032009400581650196207c0a08751113e1eec640811d09ae09a40734025806e002c1e48024806f009c019800a804b002c0128027006702f445040258036002c051800b0036227c3dd8027169605147758881066e01ca00dc08d0017002c03b802480170064005801b012a009c09080d71141002e00d889f004e0064005819d03021f0406a80951d96063a005c07700160096450889f01b6009c06c862501b9002e027801b0196009403b889f0f76009c00c80f5006604140c280cd098a00dc00585b7114217bc06380df0c4a28f466580ea801700dc00d8089004a01dc44f87bb17ce3fbc05c8d711016002c02c40378036006407a80cb00660414044889f0f761a1431a80590eaa002c4588037008d016600d80cb113e1eec019818509ae13842d9801901ea04140739449070a1444055879911020cdc6fa884b1cfd013e00d80770112006446080cb004a227c3dd802701ea16cc019810501ee335c08f804f278e044c42580c0809f00644608027028500ce44f87bb003203bc07480aa804b01dc00d8019011200d400c80e3113e1eec01380f5004a01641c2804f0066030c2af816f013101660f98058811301dc013808880671d4c01940778206006e450801b113e02743de80d88037046444f93030f76009c00c80f5003622fc0688a0b123e16cc32082051eea04bc37a8fab0e761164a4c83d28037046444f93030f7600642e1862f01a216cc0b88abb036a03f403881490282022c15d801b110221e49eb88b123760a5425e85230bf2520200dc019057603bc01380f5189e071c03b81290366006c43d80c881a3227c013839280e718bc2e1889f0f76006407a8951021604bc03981951672335c08f84d508c2072c068410b8c5e170c26f85af021617fa08cc89f26061eec00c80f502ba066c0b081ab0b5e042e55d808a81e7060c4b840ed91821ac429a867881d7009c6df8b8680af23042e28031197a1d4c02b409581961f840de8b07070a03cc0a040439182038c07a87d500f602540218757023205bc7f140cf81d606d2012c44f0049026646080f519ae023c33e408d8032038c01380f50faa01ec0cd816102ba0cec0468175019e06a439389370132298206fc027258e2f9a06cc0270215027601394de813331f408440678ece2432018c0f511821714446402d83420502013c019005a009c45f80d90062247c505887b0c9e16cc033959f070a04bc07681f103261cf40ca81228063009c0168031003200b401380f5024a02a444f80db1de20272002c0df0009012604c8048815b02b4002411182220012037c06f000903ae075800480cf019c00241bd844200120ddc3af00090496092800483730fdc00241b786560012070c0e1000904f609e8004836706cc002409f813e00120d8c4d9000906be7938004835b155c00241ab96c200120d4c7a10009069e56c800483432aa4002419f850e))) (q (q (ReplayFast.packedGroup 6 0x1c005800302d6000400484230902006c00680f5003a2ac42fb83ab00261a2c05480cb01ae435425784c5019a06ec40f81408037001c0058003112e004c0b584810d16002421180010b8603841d3801b149603cc0be401b801655649d24013800e002c00c8021000600041cf839d0902002400983ab02d616dc34588c9156612347178ab11da60f2c5558423002a1b6c00d84870f7e555c6d380671f090086003800b0032000c000839f073a12040048013075605ac2db868b11922ad45318ab10bee108c3a383a701ae07840288b2f0839006e003800300020e7c240800900260eac3f6816b0846005436a800d0c12225c31e805d0096163c00f80831b460aa40aa885918aa3e6200ac00b00321d1c189834d069616dc34588c9156612347178ab514c62aac4e68ab11da65354347852f127e286458b84ed1066098c3d140138016001c001816b000200242118481001a03d41cf868b11922acc2468e2f15623b4c1e5839d002a121c3df955704be369c7c28223044e2d24262813f094604dc1ed83a7002607842df831d086a18fa00ac00700160024001816b0002108c240800d01ea031434588c915623b641cf801310ea35d42de85bf074e225c45f8ab3091a0e742e387ed2a16005436a86612a12243a00ac00b0032001c2e3950b03c203d445f8b0b000205ac1cf868b11922acc2468e2f156a298c5558faf0b362aec3ad81ff043e24fc31f904b060204040a589728027002c003848102d600341cf868b11922acc2468e2f15621d1c4d1800b000e0e9c2e18897117e03d40b5868b11922acc246862f0b8e542c00986d51e5e243c094882d2172412a009c00b00321a2c4648ab514c653547d785290a5e24c42cf400d800e002c00c839f0d162324559848d1c5e2aac4e689f10e8e292c0b4864b07c610ac8be83bb02a60abc15a82b301c90026003800b000605ac1cf8747000237c40b4800d0012008c00140098016001c1cf80030e8e00040b58df102d20024006c313075500260018127110a220c4908009022e18b4378816102e201c42b04009800e12040018df1024e04541d3816914960e74490839f0e8e00040b5862f0012003424387bf04be38f46858c5f14ea01f42df85bd087a2a1471782be801b221419d87ed02c201c4aa8816c8013002c00380190006171c28f816b09021a2c6f88127022a0e9c2ea816914960e74490839f0e8e000441688311066242c36a87050012121c3df825f00fa24345098a1b001a29641138187056a0d3a006c007073a475c4d1835d14a21992004c88500f605cc0a74003800e002c0018013001a0eac348809312bd000e003800b12be004c000801510aa120400180350011003600580070036004c001895f0002215430d84808013001c5258009001a108a00dc007002a257a009c00b000e257c1cf80130042000400a874700360eac28b8d71006e016a00dc00712be000c0098021002a0254243824d00362afa010c007004a004e00380130006257c1cf802101c6230400080150e8e009c015c007001603d41d5869b1cf235c45598429091a4d4a010c0070026000c4af839f1496000400a8021004f02bc2404021800e0064005874707561a6c73c8d7115662aac2468ccb100a3c6415a83b912ca27b47a54013800e046c009848080373b4c0bd80fe8027001c005800312be0e7c00488c1000200543a380131ae223242148ab30332123485c4013801600643a383b308ca1a14350869f00262af46958a8511962014165814c802703d46ac82bd0daa059c02b83851765002600380030322121c1cf825f12be292c0b484410641000e003800b003200240018423073e0e743a0895f0a2e000400a8ca71ae209c455f8abd0d2e196c4d18d2b12b20d3456983a28013001c004802700060e7c1ce874112be145c01b4009800e002c1ce848100121a2c00d895e8013002c0038009074e000c2118021090e0e744af839f13de52d43df8481004e0ecc003800b00320e7c1ce874112be000400a801308762dc436f8d710316018434f81ce8027001c005895f002a00041cf839d0e8200ac663801315622acc36e83cb091a24747c28803141e23d2015c00b00321a8434f86370b12272c48e86dd00c1008600382770006108c00483a7090207841cf839d0e82145c003800b0032257c1cf8001002a53cc6538d7103160fd455e8ac50d3e18dc542895713ae201423882f5061d0026003800308460e7c1ce895f0066002c00c80070056043c01380f500060e7c1ce874112be06341d58517006e0084004899c806f001c005839f0dce172c4608001002a329c0328abc8057001c0018423073a257c1cf802b0067121c00a8b4c8057001c0058481004e03d4001895f0a2e03141d5869b000200546b84027800e000c012c42314960036003800b12be000400a90b28007001c0068033004a009c015895f000e002c00c83ab0b6e0e7c1ce84870f7e038c1d987410b6601b405d8635009a000400a8d6f1a1629d41a58a6b150a29347c28805098a132c28d800309e6272410b84bc8067001c01280270056257c003800b033e0e7c1ce84870f7e038c07a89370e8218b402a85c3000200540b88d6f14ea29ac54295571f0a201411184c50556041c2fd92c30d76462c02f872708fa16ac711402b81c603d449b81470ce206bc0f987270056) (ReplayFast.packedGroup 5 0x141d5801b0846000434888c9156217dc00b84af019a0e741088ab712ae2ad453183cb09023d8c4af85b700061e440319239074e22243ac81e101023ad40cb80110dae09dc518841114521f1200bc0070002005a00dc0030052002c0038481001200141d5800d0d2216dc1ce8003014a18ec4af92d706261b6442a8aab069a0d2c8c28837106a332c2978ffd0c7d005e003800b001a00141d5800309020544443923921b202844af400d800602c400640158c76292c0b4920d0a79003600580070902000c002816b001a108c1d5869b198e2aac6658ab514c6172c0a88015074e078438d859b12be3ad436e86d51e162adc4ab87d309ee005c0268aa522fe147452589e31a7a08da00bc0070846257c13b8517049a056c41b8130802b02dc001400d801a004e0148002801b002c00380030fa600141d584810d3605ac4af85cb09ee000431d8cc715622aac76c8ccb001a2a940098a4b01c62304048802b0eb220b40b78be90d99004e0018eb7002e4182006c00b000e05ac4af80050756120434d8003198e2aac6658ffd001a0a4455a8a631336056c53e84f70b9622643e9879104ee01ec02187c514960cb475b8c3104461b5441685d10f5e58bc09c400d80061f4c0298041027a18f42e584f7065d00160018b5b000e000c00683a7000a20f400a801f0eb205dc009801b1a864ef40e5810c8037002c003842302d612046948a4b0b864a2200ac00500062b840058007001a004c2118005000605ac1d384811a52292c07a88bf015a0f240cb401380060294002c01300360012009c015000b001c005895f00061204002842300023d8c01d40058032002c003801301c612044af800d073a000c000863b000a1b647ef885526962ac45558ab7106a20dc55e83cb139a3ff4477890d08522c544d18a59003a121c11382572526266409682ab1102066200ec02f0005001644c85c3118200c40dc8cb50eae001200dc0a30005005601c80028027001c4af8007001a292c22081690006002c2e188990c5e3bac0d690490d0a01a2006c0bf0005002600381588007001c0058003001a247c0048423073e1d1c000816b0c12292c1f180130756232c2db864b1555004e001800d001201ac001800d123e1bc431685c302e21584053889701e224241c0858f0276021c125400d8016001c00c800302d61204345800908460e7c000801b075600742db8ab115662ad455b85f7091a298c4ab8e2f001a22fc010848700260e9c06b811103c202041ed812f0e3611cc2a083250265004e003800302d6000400484230902006c00683ab112e004c1cf80150fbe18f436a858f0eaa034cacf802c8043)) (q (ReplayFast.packedGroup 3 0xc0048005001a00041d584810d3623245558ccb12be1d4486c882d04990036009800300121d4491c80070016257c00283ab09021a6c001800901661f240bc800d0b6e08b436c8011002a53e473c800f26960334558814b14be17dc38a90d503a613140d38f392afa0e1412884050345005600380008023002400187c90136001404b80bd103e04d2006c0070016000c00480b30f9205e44af800507561a6c3a288c114960004220885b1ae100260058007000a0eac001800d0b6e006c21180110012295400a40098016001c00d851712be004421180050756003434880030012430c2178d708023002c00c8007001a) (ReplayFast.packedGroup 1 0x800300121f243a885b3016a18d427b803f269d000600180011d160022000c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458323 : (runProg 6 (evenMask 217) (s2458323,get4 s2458323 0) p2458323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h53 h58 h59 h61 h64 h91 h100 h107 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458323 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u53 Z2719 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3606,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1508,Z4150,Z1508,Z1508⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z297 7),(R u121 Z2939 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z964,Z3795,Z964,Z964⟩,Z1622,Z2327⟩,⟨⟨(R u27 Z480 27),Z3256,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1126 7),Z3934,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1827 100),Z2424⟩,⟨⟨(R u6 Z644 6),Z3418,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4023,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2577⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2792 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3663,Z840,Z840⟩,Z1528,Z2235⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z3841,Z999,Z999⟩,Z1640,Z2345⟩,⟨⟨Z554,(R u120 Z3299 120),Z554,Z554⟩,⟨Z1164,Z3954,Z1164,Z1164⟩,(R u100 Z1850 100),Z2465⟩,⟨⟨(R u70 Z679 70),Z3465,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1418,Z4046,Z1418,Z1418⟩,(R (R Z2037 u36 36) u56 56),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2839 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z880,Z3710,Z880,Z880⟩,(R u27 Z1547 27),(R u100 Z2260 100)⟩,⟨⟨(R u65 Z402 65),(R u121 Z3150 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3884,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1685 65),Z2369⟩,⟨⟨Z575,Z3320,Z575,Z575⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3978,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3510,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1453 u61 61),Z4083,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2086 u43 43),Z2656⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2900 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z913 27),Z3760,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1585 u91 91),Z2287⟩,⟨⟨Z448,(R Z3206 u122 122),Z448,Z448⟩,⟨(R u70 Z1091 70),Z3908,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1731 100),Z2396⟩,⟨⟨Z609,Z3373,Z609,Z609⟩,⟨Z1274,Z4000,Z1274,Z1274⟩,(R u70 Z1944 70),Z2545⟩,⟨⟨Z758,Z3569,Z758,Z758⟩,⟨Z1484,Z4117,Z1484,Z1484⟩,Z2126,(R u120 Z2686 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u53 Z2726 53) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3616,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,(R u107 Z2206 107)⟩,⟨⟨(R u71 Z303 71),(R u121 Z2943 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u28 28),Z3806,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1626,Z2331⟩,⟨⟨(R u107 Z507 107),Z3260,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1139 71),Z3938,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1832 100),Z2435⟩,⟨⟨(R u6 Z651 6),Z3433,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1343 27) u28 28),Z4029,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u71 Z1993 71),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2797,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3677,Z854,Z854⟩,Z1534,(R (R Z2245 u36 36) u43 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3097,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z559,Z3303,Z559,Z559⟩,⟨(R Z1187 u56 56),Z3962,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u53 Z1860 53),Z2471⟩,⟨⟨(R u7 Z691 7),Z3472,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1422 u91 91),Z4052,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u120 (R u100 Z2043 100) 120),Z2638⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2850,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z889,Z3725,Z889,Z889⟩,(R u27 Z1553 27),(R u100 Z2264 100)⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3896,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,Z2376⟩,⟨⟨Z579,Z3326,Z579,Z579⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3982,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1915 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4089,Z1462,Z1462⟩,(R u121 Z2100 121),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2908 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3775,Z928,Z928⟩,Z1601,(R Z2300 u61 61)⟩,⟨⟨Z454,Z3211,Z454,Z454⟩,⟨(R u70 Z1099 70),Z3914,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2410⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨(R (R Z1292 u28 28) u58 58),Z4004,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1950 70),Z2553⟩,⟨⟨Z771,Z3575,Z771,Z771⟩,⟨Z1488,Z4132,Z1488,Z1488⟩,(R Z2138 u58 58),(R u120 (R u100 Z2690 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2760 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3632,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1517,Z4167,Z1517,Z1517⟩,(R u107 Z2216 107)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3027 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z980,Z3817,Z980,Z980⟩,Z1630,Z2335⟩,⟨⟨Z528,Z3291,Z528,Z528⟩,⟨(R u71 Z1148 71),Z3944,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1838 100),Z2448⟩,⟨⟨(R u70 Z664 70),Z3441,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4034,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u71 Z2000 71),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u53 Z2818 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3691,Z863,Z863⟩,Z1538,(R u107 Z2252 107)⟩,⟨⟨(R u1 Z376 1),(R Z3102 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u53 Z1017 53),Z3876,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1661,Z2360⟩,⟨⟨Z563,(R u120 Z3307 120),Z563,Z563⟩,⟨(R u120 Z1196 120),Z3966,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1874 u5 5),Z2476⟩,⟨⟨(R u7 Z700 7),Z3488,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1426 u91 91),Z4057,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u120 Z2051 120),Z2642⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2888 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z896,Z3737,Z896,Z896⟩,Z1564,Z2268⟩,⟨⟨Z425,(R (R Z3183 u58 58) u61 61),Z425,Z425⟩,⟨(R u6 Z1071 6),Z3900,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1716 u36 36),Z2380⟩,⟨⟨Z586,Z3333,Z586,Z586⟩,⟨(R u57 Z1235 57),Z3988,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1923 6),(R u121 Z2516 121)⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨Z1476,Z4095,Z1476,Z1476⟩,(R u121 Z2107 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z948 u91 91),Z3783,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1612 u28 28) u64 64),Z2305⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨Z1105,Z3922,Z1105,Z1105⟩,(R u100 Z1775 100),(R u107 Z2414 107)⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4012,Z1306,Z1306⟩,(R u7 Z1962 7),(R Z2562 u58 58)⟩,⟨⟨Z778,Z3589,Z778,Z778⟩,⟨Z1493,Z4138,Z1493,Z1493⟩,(R Z2143 u58 58),(R u53 Z2701 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3644,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,(R u107 Z2220 107)⟩,⟨⟨Z315,(R u121 (R u107 Z3039 107) 121),Z315,Z315⟩,⟨Z991,Z3835,Z991,Z991⟩,Z1636,Z2340⟩,⟨⟨(R Z550 u28 28),(R u120 Z3295 120),(R Z550 u28 28),(R Z550 u28 28)⟩,⟨(R u71 Z1155 71),Z3948,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1846 100),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z673 70),Z3452,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1414,Z4040,Z1414,Z1414⟩,Z2005,Z2607⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3701,Z873,Z873⟩,Z1543,(R u107 Z2256 107)⟩,⟨⟨(R u1 Z385 1),(R u121 Z3137 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3880,Z1032,Z1032⟩,(R u65 Z1676 65),Z2365⟩,⟨⟨Z567,Z3313,Z567,Z567⟩,⟨(R u120 Z1204 120),Z3974,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R Z1901 u69 69) u117 117),Z2485⟩,⟨⟨(R u7 Z706 7),Z3498,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1439,Z4077,Z1439,Z1439⟩,(R u57 Z2072 57),Z2646⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2894 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z902,Z3756,Z902,Z902⟩,Z1576,Z2280⟩,⟨⟨Z437,Z3198,Z437,Z437⟩,⟨(R u6 Z1077 6),Z3904,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2385⟩,⟨⟨(R Z601 u5 5),Z3341,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1935 70),(R u121 Z2529 121)⟩,⟨⟨Z749,Z3563,Z749,Z749⟩,⟨Z1480,Z4101,Z1480,Z1480⟩,Z2119,Z2682⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2935 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,Z3789,Z952,Z952⟩,Z1617,Z2323⟩,⟨⟨Z472,Z3245,Z472,Z472⟩,⟨(R u7 Z1118 7),Z3926,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,(R u107 Z2419 107)⟩,⟨⟨(R u6 Z635 6),Z3412,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z4016,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1973 7),Z2568⟩,⟨⟨Z787,Z3595,Z787,Z787⟩,⟨Z1499,Z4144,Z1499,Z1499⟩,Z2161,(R u53 Z2707 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u53 Z2721 53) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1509,Z4151,Z1509,Z1509⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2940 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z972 u28 28),Z3801,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1623,Z2328⟩,⟨⟨(R Z496 u43 43),Z3257,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1127 7),Z3935,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1828 100),(R u107 Z2425 107)⟩,⟨⟨(R u6 Z647 6),Z3424,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1334 27),Z4024,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z1979,Z2583⟩⟩,⟨⟨⟨Z35,(R u120 Z2793 120),Z35,Z35⟩,⟨Z845,Z3665,Z845,Z845⟩,Z1531,Z2236⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z3854,Z1000,Z1000⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z555,Z3300,Z555,Z555⟩,⟨Z1168,Z3957,Z1168,Z1168⟩,(R u100 Z1851 100),Z2467⟩,⟨⟨Z682,Z3467,Z682,Z682⟩,⟨Z1419,Z4047,Z1419,Z1419⟩,(R u100 Z2038 100),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z3712,Z882,Z882⟩,Z1549,Z2261⟩,⟨⟨(R u65 Z403 65),(R Z3155 u117 117),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3885,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1687,Z2371⟩,⟨⟨Z576,Z3321,Z576,Z576⟩,⟨(R u57 Z1223 57),Z3979,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 Z721 71),Z3515,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1454 u61 61),Z4084,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 (R u107 Z2093 107) 121),Z2662⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2903 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z916 27),Z3762,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1586 u91 91),Z2294⟩,⟨⟨Z450,(R Z3207 u122 122),Z450,Z450⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1733 100),Z2398⟩,⟨⟨Z610,Z3375,Z610,Z610⟩,⟨Z1275,Z4001,Z1275,Z1275⟩,(R u70 Z1946 70),Z2547⟩,⟨⟨Z760,Z3570,Z760,Z760⟩,⟨Z1485,Z4120,Z1485,Z1485⟩,Z2128,(R u100 Z2687 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3619,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,(R u107 Z2211 107)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2944 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u28 28),Z3809,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1627,Z2332⟩,⟨⟨(R u107 Z513 107),Z3261,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1142 71),Z3940,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1833 100),Z2436⟩,⟨⟨(R u6 Z653 6),Z3434,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4030,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u71 Z1994 71),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2804 u117 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3684,Z856,Z856⟩,(R u27 Z1535 27),(R (R Z2247 u36 36) u43 43)⟩,⟨⟨Z368,(R Z3099 u122 122),Z368,Z368⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z560,(R u120 Z3304 120),Z560,Z560⟩,⟨Z1191,Z3963,Z1191,Z1191⟩,(R u53 Z1864 53),Z2472⟩,⟨⟨(R u7 Z694 7),Z3479,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1423 u91 91),Z4054,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u120 Z2045 120),Z2639⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z2858 u117 117),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z892,Z3727,Z892,Z892⟩,Z1558,Z2265⟩,⟨⟨Z417,(R (R (R Z3180 u58 58) u61 61) u64 64),Z417,Z417⟩,⟨(R u6 Z1065 6),Z3897,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1701,Z2377⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3983,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z729 71),Z3524,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1466,Z4091,Z1466,Z1466⟩,(R u121 (R u107 Z2102 107) 121),Z2675⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2909 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z931,Z3776,Z931,Z931⟩,(R (R Z1609 u28 28) u64 64),(R Z2301 u61 61)⟩,⟨⟨Z457,(R (R (R Z3232 u59 59) u61 61) u64 64),Z457,Z457⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1758,Z2411⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨(R (R Z1293 u28 28) u58 58),Z4009,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u70 Z1951 70),Z2554⟩,⟨⟨Z772,Z3577,Z772,Z772⟩,⟨Z1490,Z4133,Z1490,Z1490⟩,(R Z2140 u58 58),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2761 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3635,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,(R u107 Z2217 107)⟩,⟨⟨(R u71 Z312 71),(R u121 (R u107 Z3028 107) 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3823,Z982,Z982⟩,Z1633,Z2336⟩,⟨⟨Z531,(R u120 Z3292 120),Z531,Z531⟩,⟨(R u71 Z1150 71),Z3945,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1839 100),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3443,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4035,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2002 71),Z2595⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u53 Z2819 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3694,Z866,Z866⟩,(R u27 Z1539 27),(R u107 Z2253 107)⟩,⟨⟨(R u1 Z377 1),Z3103,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u53 Z1019 53),Z3877,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z564,(R u120 Z3308 120),Z564,Z564⟩,⟨(R u120 Z1198 120),Z3967,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1880,Z2482⟩,⟨⟨(R u7 Z701 7),Z3489,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4060,Z1428,Z1428⟩,(R u120 (R u100 Z2054 100) 120),Z2643⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2889 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z897,Z3739,Z897,Z897⟩,Z1569,(R u100 Z2269 100)⟩,⟨⟨Z431,(R (R Z3184 u58 58) u64 64),Z431,Z431⟩,⟨(R u6 Z1073 6),Z3901,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1720 100),Z2381⟩,⟨⟨Z590,Z3335,Z590,Z590⟩,⟨(R u121 Z1249 121),Z3989,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),(R u121 Z2522 121)⟩,⟨⟨Z739,Z3547,Z739,Z739⟩,⟨Z1477,Z4096,Z1477,Z1477⟩,(R u121 Z2109 121),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2927 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z949 u91 91),Z3784,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1613 u28 28) u64 64),Z2306⟩,⟨⟨Z466,(R (R Z3237 u59 59) u61 61),Z466,Z466⟩,⟨Z1110,Z3923,Z1110,Z1110⟩,(R u107 (R u100 Z1777 100) 107),(R u107 Z2415 107)⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4013,Z1307,Z1307⟩,(R u7 Z1967 7),(R Z2563 u58 58)⟩,⟨⟨Z781,Z3591,Z781,Z781⟩,⟨Z1494,Z4139,Z1494,Z1494⟩,Z2150,(R u53 Z2703 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2779 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3645,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,(R u107 Z2221 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z3837,Z992,Z992⟩,Z1637,Z2341⟩,⟨⟨(R Z551 u28 28),Z3296,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨(R u71 Z1156 71),Z3951,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1847 100),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3458,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,Z4041,Z1415,Z1415⟩,Z2011,(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z3703,Z875,Z875⟩,Z1544,(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨Z391,(R u121 Z3138 121),Z391,Z391⟩,⟨Z1035,Z3881,Z1035,Z1035⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨(R u120 Z1207 120),Z3975,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R Z1902 u69 69) u117 117),Z2486⟩,⟨⟨Z709,Z3505,Z709,Z709⟩,⟨(R Z1450 u61 61),Z4079,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2074 57),Z2647⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2895 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z903 27),Z3757,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1581 u91 91),Z2281⟩,⟨⟨Z440,Z3200,Z440,Z440⟩,⟨Z1079,Z3905,Z1079,Z1079⟩,Z1725,Z2386⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3997,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1938 70),(R Z2537 u117 117)⟩,⟨⟨Z751,Z3564,Z751,Z751⟩,⟨Z1481,Z4114,Z1481,Z1481⟩,Z2121,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2936 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z955,Z3792,Z955,Z955⟩,Z1618,Z2324⟩,⟨⟨Z473,Z3246,Z473,Z473⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1786 107),(R u107 Z2420 107)⟩,⟨⟨(R u6 Z638 6),Z3413,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4018,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1974 7),Z2570⟩,⟨⟨Z789,Z3596,Z789,Z789⟩,⟨Z1500,Z4145,Z1500,Z1500⟩,(R Z2164 u122 122),(R u53 Z2710 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u53 Z2722 53) u61 61),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z802 1),Z3614,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1510,Z4152,Z1510,Z1510⟩,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2941 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z973 u28 28),Z3803,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1624,Z2329⟩,⟨⟨Z501,Z3258,Z501,Z501⟩,⟨(R u7 Z1129 7),Z3936,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1829 100),(R u107 Z2427 107)⟩,⟨⟨(R u6 Z648 6),Z3425,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1336 27),Z4025,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1988 71),Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2794 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3668,Z847,Z847⟩,Z1532,Z2239⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z3861,Z1001,Z1001⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z556,(R u120 Z3301 120),Z556,Z556⟩,⟨Z1174,Z3958,Z1174,Z1174⟩,Z1852,Z2469⟩,⟨⟨Z686,Z3469,Z686,Z686⟩,⟨Z1420,Z4049,Z1420,Z1420⟩,(R u120 Z2040 120),Z2627⟩⟩,⟨⟨⟨Z141,(R u120 Z2841 120),Z141,Z141⟩,⟨Z884,Z3713,Z884,Z884⟩,Z1550,Z2262⟩,⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3886,Z1057,Z1057⟩,Z1693,Z2372⟩,⟨⟨Z577,Z3323,Z577,Z577⟩,⟨(R u57 Z1225 57),Z3980,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1457,Z4087,Z1457,Z1457⟩,(R u121 Z2096 121),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2906 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z921,Z3763,Z921,Z921⟩,Z1587,(R Z2297 u61 61)⟩,⟨⟨Z451,(R Z3209 u122 122),Z451,Z451⟩,⟨(R u70 Z1095 70),Z3912,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,(R Z2404 u43 43)⟩,⟨⟨Z612,Z3376,Z612,Z612⟩,⟨Z1277,Z4002,Z1277,Z1277⟩,(R u70 Z1947 70),Z2548⟩,⟨⟨Z761,Z3572,Z761,Z761⟩,⟨Z1486,Z4121,Z1486,Z1486⟩,Z2130,Z2688⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u53 Z2758 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3620,Z814,Z814⟩,⟨Z1514,Z4165,Z1514,Z1514⟩,(R u107 Z2213 107)⟩,⟨⟨(R u71 Z309 71),(R (R u121 Z2945 121) u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3810,Z978,Z978⟩,Z1628,Z2333⟩,⟨⟨(R Z521 u91 91),Z3262,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1144 71),Z3942,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1836 100),Z2439⟩,⟨⟨Z656,Z3437,Z656,Z656⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4031,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u71 Z1997 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3689,Z858,Z858⟩,Z1536,(R u107 Z2250 107)⟩,⟨⟨(R u1 Z370 1),(R Z3100 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u53 Z1008 53),Z3874,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u1 Z1658 1),Z2358⟩,⟨⟨Z561,(R u120 Z3305 120),Z561,Z561⟩,⟨(R u120 Z1193 120),Z3964,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u53 Z1866 53),Z2473⟩,⟨⟨(R u7 Z695 7),Z3483,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1424 u91 91),Z4055,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u100 Z2048 100),Z2640⟩⟩,⟨⟨⟨Z188,(R u120 Z2886 120),Z188,Z188⟩,⟨Z894,Z3733,Z894,Z894⟩,Z1562,(R u100 Z2266 100)⟩,⟨⟨Z421,(R (R (R Z3181 u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R u6 Z1067 6),Z3898,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2378⟩,⟨⟨Z583,Z3328,Z583,Z583⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3984,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1920 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z730 71),Z3534,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1468,Z4093,Z1468,Z1468⟩,(R u121 (R u107 Z2104 107) 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2910 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z3778,Z937,Z937⟩,(R (R Z1610 u28 28) u64 64),(R Z2302 u61 61)⟩,⟨⟨Z459,(R (R (R Z3233 u59 59) u61 61) u64 64),Z459,Z459⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1768 u36 36) u43 43),Z2412⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4010,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2557⟩,⟨⟨Z775,Z3578,Z775,Z775⟩,⟨Z1491,Z4134,Z1491,Z1491⟩,(R Z2141 u58 58),(R u120 (R u100 Z2692 100) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z2762 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3641,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1519,(R u107 Z2218 107)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3036 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z985,Z3830,Z985,Z985⟩,Z1634,Z2337⟩,⟨⟨Z534,Z3293,Z534,Z534⟩,⟨(R u71 Z1152 71),Z3946,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1841 100),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3445,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1412,Z4037,Z1412,Z1412⟩,(R u71 Z2003 71),Z2598⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u53 Z2820 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3696,Z868,Z868⟩,(R u27 Z1540 27),(R u107 (R u100 Z2254 100) 107)⟩,⟨⟨(R u1 Z379 1),(R Z3104 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u53 Z1022 53),Z3878,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z565,Z3309,Z565,Z565⟩,⟨Z1200,Z3968,Z1200,Z1200⟩,Z1883,Z2483⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4061,Z1434,Z1434⟩,Z2064,Z2644⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2890 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z898,Z3746,Z898,Z898⟩,Z1570,Z2276⟩,⟨⟨Z433,Z3187,Z433,Z433⟩,⟨(R u6 Z1074 6),Z3902,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1721 100),Z2382⟩,⟨⟨Z596,Z3337,Z596,Z596⟩,⟨(R u121 Z1251 121),Z3990,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),(R u121 Z2523 121)⟩,⟨⟨Z745,Z3548,Z745,Z745⟩,⟨Z1478,Z4099,Z1478,Z1478⟩,Z2117,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2928 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z950 u91 91),Z3786,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1614,Z2309⟩,⟨⟨Z468,Z3239,Z468,Z468⟩,⟨(R u7 Z1113 7),Z3924,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1778 100),Z2416⟩,⟨⟨(R Z631 u69 69),Z3390,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,Z4014,Z1309,Z1309⟩,(R u7 Z1968 7),(R Z2565 u58 58)⟩,⟨⟨Z784,Z3593,Z784,Z784⟩,⟨Z1496,Z4140,Z1496,Z1496⟩,Z2154,(R u53 Z2704 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2790 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3651,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,(R u107 Z2222 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z994,Z3839,Z994,Z994⟩,Z1638,Z2342⟩,⟨⟨(R Z552 u28 28),Z3297,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨Z1158,Z3952,Z1158,Z1158⟩,(R u100 Z1848 100),Z2462⟩,⟨⟨(R u70 Z676 70),Z3460,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4042,Z1416,Z1416⟩,Z2013,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2837 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,Z3707,Z876,Z876⟩,(R u27 Z1545 27),(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u65 Z396 65),(R u121 Z3143 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3882,Z1041,Z1041⟩,(R u65 Z1682 65),Z2367⟩,⟨⟨Z570,Z3318,Z570,Z570⟩,⟨Z1210,Z3976,Z1210,Z1210⟩,(R (R Z1903 u69 69) u117 117),Z2487⟩,⟨⟨(R u71 Z714 71),Z3508,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1451 u61 61),Z4081,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2081 57),Z2649⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2896 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z905,Z3758,Z905,Z905⟩,(R Z1582 u91 91),Z2283⟩,⟨⟨Z442,Z3204,Z442,Z442⟩,⟨(R u70 Z1086 70),Z3906,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2390⟩,⟨⟨(R Z606 u5 5),Z3353,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1263 u91 91),Z3998,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1940 70),Z2541⟩,⟨⟨Z752,Z3566,Z752,Z752⟩,⟨Z1482,Z4115,Z1482,Z1482⟩,Z2122,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z2937 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z957,Z3793,Z957,Z957⟩,Z1619,Z2325⟩,⟨⟨Z474,Z3247,Z474,Z474⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u107 Z1789 107),(R u107 Z2421 107)⟩,⟨⟨(R u6 Z641 6),Z3415,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4019,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2571⟩,⟨⟨Z790,Z3598,Z790,Z790⟩,⟨Z1502,Z4146,Z1502,Z1502⟩,(R Z2166 u122 122),(R u53 Z2712 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u53 Z2725 53) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,Z4155,Z1511,Z1511⟩,(R u107 Z2203 107)⟩,⟨⟨(R u71 Z302 71),(R u121 Z2942 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u28 28),Z3805,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1625,Z2330⟩,⟨⟨(R u107 Z504 107),Z3259,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1130 7),Z3937,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1830 100),Z2432⟩,⟨⟨(R u6 Z650 6),Z3432,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1339 27),Z4026,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1991 71),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2796,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3670,Z849,Z849⟩,Z1533,Z2242⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3096,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,(R u1 Z1649 1),Z2351⟩,⟨⟨Z558,Z3302,Z558,Z558⟩,⟨(R Z1186 u56 56),Z3961,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1854,Z2470⟩,⟨⟨(R u7 Z688 7),Z3471,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4050,Z1421,Z1421⟩,(R u100 Z2042 100),Z2632⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2849,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z886,Z3715,Z886,Z886⟩,(R u27 Z1552 27),(R u100 Z2263 100)⟩,⟨⟨(R u65 Z408 65),Z3178,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3895,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,Z2374⟩,⟨⟨Z578,Z3325,Z578,Z578⟩,⟨(R u57 Z1226 57),Z3981,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1914 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u71 Z726 71),Z3519,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1460,Z4088,Z1460,Z1460⟩,(R u121 Z2098 121),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2907 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z925,Z3764,Z925,Z925⟩,Z1589,(R Z2299 u61 61)⟩,⟨⟨Z453,(R Z3210 u122 122),Z453,Z453⟩,⟨(R u70 Z1097 70),Z3913,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R u107 Z2409 107)⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨(R (R Z1291 u28 28) u58 58),Z4003,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨Z763,Z3574,Z763,Z763⟩,⟨Z1487,Z4122,Z1487,Z1487⟩,Z2132,(R u100 Z2689 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2759 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3625,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1516,Z4166,Z1516,Z1516⟩,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3026 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3816,Z979,Z979⟩,Z1629,Z2334⟩,⟨⟨Z527,Z3263,Z527,Z527⟩,⟨(R u71 Z1146 71),Z3943,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1837 100),Z2442⟩,⟨⟨(R u70 Z661 70),Z3439,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4032,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u71 Z1999 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u53 Z2817 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3690,Z860,Z860⟩,Z1537,(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u1 Z373 1),(R Z3101 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u53 Z1013 53),Z3875,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1659 1),Z2359⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1194,Z3965,Z1194,Z1194⟩,(R u53 Z1869 53),Z2474⟩,⟨⟨(R u7 Z697 7),Z3486,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1425 u91 91),Z4056,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u120 (R u100 Z2049 100) 120),Z2641⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2887 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z895,Z3735,Z895,Z895⟩,Z1563,(R u100 Z2267 100)⟩,⟨⟨Z424,(R (R Z3182 u61 61) u64 64),Z424,Z424⟩,⟨(R u6 Z1069 6),Z3899,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u36 36),Z2379⟩,⟨⟨Z584,Z3331,Z584,Z584⟩,⟨(R u57 Z1234 57),Z3987,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1921 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1475,Z4094,Z1475,Z1475⟩,(R u121 (R u107 Z2106 107) 121),Z2677⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2911 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z945 u91 91),Z3780,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1611 u64 64),Z2303⟩,⟨⟨Z460,(R (R (R Z3234 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u70 Z1103 70),Z3921,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 (R u100 Z1774 100) 107),(R u107 Z2413 107)⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨(R (R Z1295 u28 28) u58 58),Z4011,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1958,Z2560⟩,⟨⟨Z777,Z3579,Z777,Z777⟩,⟨Z1492,Z4137,Z1492,Z1492⟩,(R Z2142 u58 58),(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2770,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3642,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R u107 Z2219 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u107 Z3037 107) 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z989,Z3833,Z989,Z989⟩,Z1635,Z2339⟩,⟨⟨Z540,Z3294,Z540,Z540⟩,⟨(R u71 Z1153 71),Z3947,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1842 100),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1413,Z4039,Z1413,Z1413⟩,(R u71 Z2004 71),Z2601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u53 Z2821 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,Z3697,Z872,Z872⟩,(R u27 Z1541 27),(R u107 Z2255 107)⟩,⟨⟨(R u1 Z383 1),(R u121 Z3132 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1025 u5 5),Z3879,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1675 65),Z2363⟩,⟨⟨Z566,(R u120 Z3310 120),Z566,Z566⟩,⟨(R u120 Z1202 120),Z3973,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1889,Z2484⟩,⟨⟨(R u7 Z704 7),Z3495,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1436,Z4062,Z1436,Z1436⟩,(R u57 Z2070 57),Z2645⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2893 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u27 Z900 27),Z3749,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1575,Z2278⟩,⟨⟨Z434,Z3194,Z434,Z434⟩,⟨(R u6 Z1076 6),Z3903,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1722 100),Z2384⟩,⟨⟨Z599,Z3339,Z599,Z599⟩,⟨(R u121 Z1252 121),Z3993,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1926,(R u121 Z2528 121)⟩,⟨⟨Z746,Z3550,Z746,Z746⟩,⟨Z1479,Z4100,Z1479,Z1479⟩,Z2118,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3787,Z951,Z951⟩,Z1616,Z2311⟩,⟨⟨Z469,Z3244,Z469,Z469⟩,⟨(R u7 Z1116 7),Z3925,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u107 (R u100 Z1780 100) 107),Z2418⟩,⟨⟨Z633,Z3408,Z633,Z633⟩,⟨Z1312,Z4015,Z1312,Z1312⟩,(R u7 Z1971 7),(R Z2566 u58 58)⟩,⟨⟨Z786,Z3594,Z786,Z786⟩,⟨Z1497,Z4141,Z1497,Z1497⟩,Z2156,(R u53 Z2706 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2791 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3661,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2223⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3840,Z998,Z998⟩,Z1639,Z2343⟩,⟨⟨(R Z553 u28 28),(R u120 Z3298 120),(R Z553 u28 28),(R Z553 u28 28)⟩,⟨Z1163,Z3953,Z1163,Z1163⟩,(R u100 Z1849 100),Z2464⟩,⟨⟨(R u70 Z677 70),Z3463,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4045,Z1417,Z1417⟩,(R (R Z2034 u36 36) u56 56),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2838 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,Z3708,Z878,Z878⟩,(R u27 Z1546 27),(R u107 Z2259 107)⟩,⟨⟨(R u65 Z399 65),(R u121 Z3144 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3883,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1684 65),Z2368⟩,⟨⟨Z574,Z3319,Z574,Z574⟩,⟨Z1216,Z3977,Z1216,Z1216⟩,(R (R Z1904 u69 69) u117 117),Z2488⟩,⟨⟨(R u71 Z717 71),Z3509,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1452 u61 61),Z4082,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2083 57),Z2651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2899 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z907 27),Z3759,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1583 u91 91),Z2285⟩,⟨⟨Z443,(R Z3205 u122 122),Z443,Z443⟩,⟨(R u70 Z1089 70),Z3907,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1730 100),Z2392⟩,⟨⟨Z607,Z3372,Z607,Z607⟩,⟨Z1269,Z3999,Z1269,Z1269⟩,(R u70 Z1941 70),Z2542⟩,⟨⟨Z755,Z3568,Z755,Z755⟩,⟨Z1483,Z4116,Z1483,Z1483⟩,Z2124,(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2938 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z958,Z3794,Z958,Z958⟩,Z1620,Z2326⟩,⟨⟨(R u27 Z477 27),Z3251,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1826 100),Z2422⟩,⟨⟨(R u6 Z642 6),Z3417,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z4021,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2573⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,⟨Z1505,Z4147,Z1505,Z1505⟩,(R Z2167 u122 122),(R u53 Z2713 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458323 ok2458323)
