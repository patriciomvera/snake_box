import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2366449 : Store4 := (node (node (node (node (node (lf 548871) (lf 8781505959783715651750) (lf 50583441113120) (lf 12214255621)) (node (lf 1450129) (lf 864792845495992472) (lf 68726792429613) (lf 16912449553)) (node (lf 6375596055) (lf 1144019320927797406) (lf 1007667) (lf 139654083887216)) (node (lf 12282355879) (lf 16040730831) (lf 3293453) (lf 12282355879))) (node (node (lf 73735) (lf 8855301943827497320592) (lf 129757943210180) (lf 17046683653)) (node (lf 83418980732527781374738436) (lf 4362575925) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 2072701) (lf 106113677910169)) (node (lf 8560118005452542083208) (lf 414379549934518292) (lf 3195163) (lf 8560118005452542083208))) (node (node (lf 1286289) (lf 32988905898004) (lf 16175145189) (lf 737287)) (node (lf 396334361072533512) (lf 106115557138605) (lf 16175194287) (lf 12214550582)) (node (lf 1351717) (lf 127557845942408) (lf 572024230805094462) (lf 1351717)) (node (lf 4094042157) (lf 6241869853) (lf 3309873) (lf 4094042157))) (node (node (lf 1433745) (lf 105015642742935) (lf 1941613) (lf 12080021521)) (node (lf 2214830101) (lf 35738356211743) (lf 62129655382064) (lf 16107044948)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 3162371) (lf 6641602578041397330052)) (node (lf 7449485359) (lf 8523604059) (lf 3342703) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 35737416605737) (lf 7181459523) (lf 688133)) (node (lf 3422724115) (lf 4093992987) (lf 130307900350637) (lf 98966247473176)) (node (lf 12819095703) (lf 35738289143856) (lf 974903) (lf 12819095703)) (node (lf 26940786663433) (lf 1712209) (lf 3244303) (lf 26940786663433))) (node (node (lf 1237127) (lf 3557187603) (lf 16040927399) (lf 1187975)) (node (lf 1237015) (lf 4094074925) (lf 62129856929871) (lf 139649252048936)) (node (lf 2617548835) (lf 6644342851) (lf 68726725247036) (lf 2617548835)) (node (lf 7181017131) (lf 5973385241) (lf 3211553) (lf 7181017131))) (node (node (lf 1417349) (lf 101167217803412) (lf 61030076801099) (lf 15704342535)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 16040943823) (lf 138550679928886)) (node (lf 29140078370853) (lf 58829979623499) (lf 140754603065566) (lf 29140078370853)) (node (lf 3984766962290204688420) (lf 68725718605901) (lf 3162443) (lf 3984766962290204688420))) (node (node (lf 1695879) (lf 855785096552431766) (lf 62129722712109) (lf 12885426193)) (node (lf 10805813397) (lf 8523341879) (lf 132507057856689) (lf 15704342618)) (node (lf 30239321546787) (lf 14027432133) (lf 3227907) (lf 30239321546787)) (node (lf 4228243495) (lf 69825364451407) (lf 1105925) (lf 4228243495)))) (node (node (node (lf 172037) (lf 91880723694654925561987088) (lf 59930162520133) (lf 15301640197)) (node (lf 1220629) (lf 3422904347) (lf 132507057823949) (lf 10201284632)) (node (lf 1318945) (lf 106115691421881) (lf 8389615707) (lf 1318945)) (node (lf 22542538801160) (lf 7583965261) (lf 3178773) (lf 22542538801160))) (node (node (lf 9740061023700435124228) (lf 417827) (lf 15973810342) (lf 12080021511)) (node (lf 100615985504407) (lf 8389107741) (lf 69826438324303) (lf 12080332852)) (node (lf 2886000675) (lf 55531042021443) (lf 140754468831420) (lf 2886000675)) (node (lf 129204361715875) (lf 549490837760467018) (lf 3227943) (lf 129204361715875))) (node (node (lf 918828892453732484) (lf 34638307680295) (lf 4501501009324950700074) (lf 16912449543)) (node (lf 6107144219) (lf 1135012671898615964) (lf 9372026984762365821102) (lf 125357211287616)) (node (lf 88253503491431971867082756) (lf 129206509478091) (lf 140203706269886) (lf 88253503491431971867082756)) (node (lf 15906250925) (lf 6241820701) (lf 3211601) (lf 15906250925))) (node (node (lf 927837191354318982) (lf 101717107974297) (lf 68726792478797) (lf 737297)) (node (lf 14832345237) (lf 69823216672799) (lf 8892402629997261095088) (lf 128658162139236)) (node (lf 96218610196643) (lf 15906480325) (lf 3350935) (lf 96218610196643)) (node (lf 11879702695) (lf 139652943691934) (lf 1089553) (lf 11879702695)))) (node (node (node (lf 1220741) (lf 106114751766697) (lf 59380406698052) (lf 16107044869)) (node (lf 46731190542357) (lf 549473243426537498) (lf 139104127590605) (lf 100066832859176)) (node (lf 2214830105) (lf 141300197695665) (lf 1040507) (lf 2214830105)) (node (lf 128104984289445) (lf 51132995510293) (lf 3211543) (lf 128104984289445))) (node (node (lf 630801) (lf 33538661720085) (lf 15638241449) (lf 12885426183)) (node (lf 1253401) (lf 68723839311917) (lf 16175194347) (lf 138550545711156)) (node (lf 11208532131) (lf 15369609413) (lf 1153060608667254972) (lf 11208532131)) (node (lf 3020251173) (lf 1810525) (lf 3309867) (lf 3020251173))) (node (node (lf 385031) (lf 4353710854812276670486) (lf 130857723322570) (lf 10200743953)) (node (lf 1278107) (lf 4362592303) (lf 62129789829200) (lf 139650862661696)) (node (lf 125906229436579) (lf 5436448837) (lf 141304224686273) (lf 125906229436579)) (node (lf 1433647) (lf 68725718556701) (lf 3309923) (lf 1433647))) (node (node (lf 401425) (lf 106115288703145) (lf 62129722662957) (lf 15704342545)) (node (lf 4228128799) (lf 140200686117039) (lf 1007735) (lf 131957099724906)) (node (lf 11745435815) (lf 7449747535) (lf 3178765) (lf 11745435815)) (node (lf 16040452267) (lf 6241787937) (lf 11274616837) (lf 16040452267))))) (node (node (node (node (lf 286739) (lf 1450033) (lf 7181475939) (lf 12214902838)) (node (lf 1712273) (lf 864792845495894168) (lf 139104396091627) (lf 16912621692)) (node (lf 6375858207) (lf 1581121) (lf 811059) (lf 139654889193596)) (node (lf 6715398561535624495238) (lf 16040714443) (lf 3326221) (lf 6715398561535624495238))) (node (node (lf 188423) (lf 3691421747) (lf 129757943210148) (lf 17046741118)) (node (lf 99516339658901) (lf 4362575917) (lf 9298240007367613317292) (lf 128654135607336)) (node (lf 106113677893785) (lf 9445602264933327044768) (lf 68727664902236) (lf 106113677893785)) (node (lf 8560118009301034123400) (lf 14899937430) (lf 3244315) (lf 8560118009301034123400))) (node (node (lf 1417361) (lf 103915996881045) (lf 16175145129) (lf 1106010)) (node (lf 88520954929301) (lf 106115557138589) (lf 140203907735759) (lf 125356540198966)) (node (lf 29139809902627) (lf 127557846040712) (lf 572024230804963390) (lf 29139809902627)) (node (lf 4094009381) (lf 51133398294605) (lf 3350935) (lf 4094009381))) (node (node (lf 1695889) (lf 104465954168998) (lf 62129722712165) (lf 12080783412)) (node (lf 4093911069) (lf 69823350956087) (lf 141303419363561) (lf 16912449620)) (node (lf 8412490009117514285188) (lf 13758980293) (lf 3187075) (lf 8412490009117514285188)) (node (lf 3154468903) (lf 6376087583) (lf 3252619) (lf 3154468903)))) (node (node (node (lf 10872733828) (lf 62125695672361) (lf 7181459491) (lf 1089620)) (node (lf 1812127763) (lf 8254890027) (lf 139104127639757) (lf 100065759117336)) (node (lf 14966579351) (lf 35738289143840) (lf 8523800631) (lf 14966579351)) (node (lf 26940786647049) (lf 5436465229) (lf 3260687) (lf 26940786647049))) (node (node (lf 1368199) (lf 450611) (lf 1949928) (lf 10201653272)) (node (lf 30238247673875) (lf 4094074909) (lf 62129856929839) (lf 100067638165556)) (node (lf 2885984291) (lf 1613893) (lf 141304224653533) (lf 2885984291)) (node (lf 7181033515) (lf 5973385241) (lf 3277089) (lf 7181033515))) (node (node (lf 1417373) (lf 103366241058964) (lf 61030076801067) (lf 15704580202)) (node (lf 7969822190145161576596) (lf 139100905971885) (lf 16040943791) (lf 139650191573046)) (node (lf 55528357437477) (lf 58829979639883) (lf 140754603065534) (lf 55528357437477)) (node (lf 11611234469) (lf 68725718605853) (lf 3195211) (lf 11611234469))) (node (node (lf 1433759) (lf 104465886920854) (lf 68726792478821) (lf 12886089792)) (node (lf 12684894365) (lf 8523341871) (lf 132507057660081) (lf 16107044954)) (node (lf 30239724216359) (lf 14832771277) (lf 3260675) (lf 30239724216359)) (node (lf 7449468967) (lf 69825364451359) (lf 1089543) (lf 7449468967)))) (node (node (node (lf 303109) (lf 91882494582086001678942224) (lf 59930162520101) (lf 15301910628)) (node (lf 46730922074131) (lf 279256165601591322) (lf 132507057823917) (lf 138548666662936)) (node (lf 2214846493) (lf 141300197744825) (lf 1024123) (lf 2214846493)) (node (lf 26391030841352) (lf 12396716465226540220432) (lf 3227925) (lf 26391030841352))) (node (node (lf 11342651529) (lf 417811) (lf 1949862) (lf 12080701492)) (node (lf 10671562903) (lf 35738221977645) (lf 69826438324271) (lf 125356405981236)) (node (lf 6644097059) (lf 55531042086981) (lf 140754468700348) (lf 6644097059)) (node (lf 95669055742114) (lf 549490837760466970) (lf 3309863) (lf 95669055742114))) (node (node (lf 253969) (lf 531458844581576742) (lf 4058770143806306730026) (lf 16912539772)) (node (lf 6107160603) (lf 1135011022027194524) (lf 1974385) (lf 128655746220096)) (node (lf 88255274378863047984037892) (lf 13826097355) (lf 141304359002353) (lf 88255274378863047984037892)) (node (lf 12684992677) (lf 8389369933) (lf 3244369) (lf 12684992677))) (node (node (lf 1187857) (lf 106115288719529) (lf 68726792478765) (lf 1187930)) (node (lf 14832607389) (lf 106115691372719) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 100616656707747) (lf 15906611405) (lf 3178761) (lf 100616656707747)) (node (lf 12819243183) (lf 6376103969) (lf 1187973) (lf 12819243183)))) (node (node (node (lf 1351813) (lf 132504104607917) (lf 59380406698020) (lf 16107217008)) (node (lf 46732801155093) (lf 549472143243821082) (lf 139104127590573) (lf 105564391079976)) (node (lf 4362346525) (lf 7121298999747529801888) (lf 8255266907) (lf 4362346525)) (node (lf 6789194545579406164104) (lf 50583441154116) (lf 3227927) (lf 6789194545579406164104))) (node (node (lf 368669) (lf 32988906012708) (lf 1974505) (lf 12886007872)) (node (lf 18143619768341) (lf 68723839311901) (lf 140203907735787) (lf 139650057355316)) (node (lf 11476967587) (lf 125358017388676) (lf 2089087) (lf 11476967587)) (node (lf 4094009387) (lf 6241869909) (lf 3178801) (lf 4094009387))) (node (node (lf 647175) (lf 105015777091751) (lf 130857723322538) (lf 10201735192)) (node (lf 1286173) (lf 4362592287) (lf 62129789829168) (lf 737364)) (node (lf 99517413531813) (lf 7315529805) (lf 141304291885296) (lf 99517413531813)) (node (lf 3288719403) (lf 14832730268) (lf 3211631) (lf 3288719403))) (node (node (lf 663569) (lf 106115288703129) (lf 68727060930637) (lf 15704662122)) (node (lf 6375612447) (lf 140200686117023) (lf 974947) (lf 138554169589866)) (node (lf 12282306727) (lf 7449731147) (lf 3195149) (lf 12282306727)) (node (lf 12819226791) (lf 51683221241936) (lf 11275378728) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416622121) (lf 6778806339) (lf 12885426181)) (node (lf 1543675923) (lf 864792845361676440) (lf 139104127639781) (lf 17046683665)) (node (lf 10805829783) (lf 35738356162593) (lf 67078128943154) (lf 10805829783)) (node (lf 1384489) (lf 16040845519) (lf 3162383) (lf 1384489))) (node (node (lf 319495) (lf 434227) (lf 127558718357668) (lf 1187847)) (node (lf 85772108734596) (lf 4362575901) (lf 1957999) (lf 131952670539816)) (node (lf 725166411895472272) (lf 9445602263833815416992) (lf 68727664902204) (lf 725166411895472272)) (node (lf 8560118009301034107016) (lf 1777753) (lf 3277083) (lf 8560118009301034107016))) (node (node (lf 1679505) (lf 103366442524836) (lf 1925227) (lf 15301640199)) (node (lf 84122774184073) (lf 139101174472885) (lf 140203907735727) (lf 128655075131446)) (node (lf 55528088969251) (lf 1044953874766004360) (lf 141304358887647) (lf 55528088969251)) (node (lf 7315234853) (lf 68725718605909) (lf 3227973) (lf 7315234853))) (node (node (lf 1302663) (lf 104465954168982) (lf 68727060930667) (lf 12214255633)) (node (lf 4093878293) (lf 4228309039) (lf 141303419363505) (lf 17046683732)) (node (lf 1368103) (lf 14832738507) (lf 3195139) (lf 1368103)) (node (lf 4228243499) (lf 8523604047) (lf 3187075) (lf 4228243499)))) (node (node (node (lf 1089541) (lf 62126769446957) (lf 13060772240729089523746) (lf 737285)) (node (lf 3422740499) (lf 4228276267) (lf 139104127639725) (lf 105563317338136)) (node (lf 14966841503) (lf 35738289045536) (lf 8523849851) (lf 14966841503)) (node (lf 216195324652584968) (lf 62127843434573) (lf 3293455) (lf 216195324652584968))) (node (node (lf 1122313) (lf 3691405347) (lf 15973810342) (lf 11274616839)) (node (lf 30238650343447) (lf 8389107765) (lf 69826572574799) (lf 105565196386356)) (node (lf 3422855203) (lf 46734412128323) (lf 139104127525053) (lf 3422855203)) (node (lf 7181000739) (lf 729113) (lf 3227941) (lf 7181000739))) (node (node (lf 1679517) (lf 846777897163456660) (lf 58830516477995) (lf 16107044871)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 17114718415) (lf 12885590080)) (node (lf 55528894308389) (lf 58829979607107) (lf 140754602934462) (lf 55528894308389)) (node (lf 15906218155) (lf 6241820749) (lf 3260747) (lf 15906218155))) (node (node (lf 1695903) (lf 106115288719541) (lf 59930565189709) (lf 688145)) (node (lf 14832378013) (lf 8523341855) (lf 9445818464107210014928) (lf 16912449626)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 3293443) (lf 10846892702916925472774)) (node (lf 7449600047) (lf 17114587343) (lf 1106053) (lf 7449600047)))) (node (node (node (lf 565253) (lf 91882494649641645491191824) (lf 55531981545509) (lf 15704342533)) (node (lf 46732801122323) (lf 549473243426603050) (lf 139104396091597) (lf 139648178307096)) (node (lf 4362346527) (lf 106115557171377) (lf 8523833451) (lf 4362346527)) (node (lf 26391030824968) (lf 14027448525) (lf 3277077) (lf 26391030824968))) (node (node (lf 237585) (lf 1482805) (lf 16175145189) (lf 12214255623)) (node (lf 12282175639) (lf 35738221977629) (lf 13503521126143666798638) (lf 128654940913716)) (node (lf 6644129827) (lf 11953868503918561476612) (lf 1153060608667254972) (lf 6644129827)) (node (lf 1417261) (lf 549489738181591066) (lf 3162411) (lf 1417261))) (node (node (lf 385041) (lf 531458844581576726) (lf 4501501009324950503466) (lf 17046683655)) (node (lf 6107127827) (lf 1564735) (lf 62129856946257) (lf 131954281152576)) (node (lf 99517145063587) (lf 1679437) (lf 141304359002305) (lf 99517145063587)) (node (lf 15906218149) (lf 8389369885) (lf 3342673) (lf 15906218149))) (node (node (lf 139273) (lf 106115288719513) (lf 68727060930661) (lf 15301640209)) (node (lf 2214846491) (lf 106115691372703) (lf 9445818464106941382832) (lf 138553766936676)) (node (lf 11342766243) (lf 5436465227) (lf 3211529) (lf 11342766243)) (node (lf 16040468655) (lf 6376071201) (lf 10200743941) (lf 16040468655)))) (node (node (node (lf 1613957) (lf 132504104607913) (lf 55531914428452) (lf 16912449541)) (node (lf 46732801187861) (lf 549473242755448858) (lf 8855504637150434525356) (lf 11274977320)) (node (lf 4362346521) (lf 9445602264933595545776) (lf 1007723) (lf 4362346521)) (node (lf 8560118009301034123428) (lf 50583441154068) (lf 3277079) (lf 8560118009301034123428))) (node (node (lf 630829) (lf 32988906012692) (lf 16175145129) (lf 688135)) (node (lf 396334361072549908) (lf 68723570810925) (lf 17114734831) (lf 105565330604086)) (node (lf 11476983971) (lf 118761216049288) (lf 69826438225983) (lf 11476983971)) (node (lf 7315234859) (lf 6241869901) (lf 3211569) (lf 7315234859))) (node (node (lf 9961593105864873607174) (lf 105015777091735) (lf 129758144315562) (lf 11274616849)) (node (lf 2214830107) (lf 8523358271) (lf 508967238280806448) (lf 15301640276)) (node (lf 125906229469349) (lf 6241755205) (lf 141304291786944) (lf 125906229469349)) (node (lf 3288719399) (lf 1826911) (lf 3285391) (lf 3288719399))) (node (node (lf 1187977) (lf 101716973658265) (lf 68727060930605) (lf 16107044881)) (node (lf 2080595991) (lf 140200551833775) (lf 974899) (lf 139653681234026)) (node (lf 11745419427) (lf 7449862223) (lf 3244301) (lf 11745419427)) (node (lf 16040452263) (lf 51683221241888) (lf 12080021509) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 62126769446959) (lf 6778806307) (lf 12885991488)) (node (lf 1812111379) (lf 4228358171) (lf 130307900350669) (lf 17046839422)) (node (lf 14966595743) (lf 35738221944865) (lf 1040503) (lf 14966595743)) (node (lf 26940786663461) (lf 1071978771065200842) (lf 3211535) (lf 26940786663461))) (node (node (lf 1122439) (lf 3557187619) (lf 129757741613220) (lf 1105937)) (node (lf 98966516703364) (lf 8389140541) (lf 69826572574827) (lf 138549740404776)) (node (lf 1335331) (lf 5033730115) (lf 68727664771132) (lf 1335331)) (node (lf 1400875) (lf 729173) (lf 3178785) (lf 1400875))) (node (node (lf 1286277) (lf 103366442524820) (lf 61030211084363) (lf 15301927012)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 17114718443) (lf 131953610063926)) (node (lf 55528894275619) (lf 1663051) (lf 141304358887615) (lf 55528894275619)) (node (lf 7315365933) (lf 51133398294557) (lf 3342661) (lf 7315365933))) (node (node (lf 1433735) (lf 101167352037526) (lf 62129722712141) (lf 12215001142)) (node (lf 6241361941) (lf 4228309023) (lf 141303419347177) (lf 15301640282)) (node (lf 25841275035683) (lf 15906480331) (lf 3219847) (lf 25841275035683)) (node (lf 7449468971) (lf 8523603999) (lf 3219847) (lf 7449468971)))) (node (node (node (lf 73733) (lf 62126769446953) (lf 1876069) (lf 1089626)) (node (lf 225194276496244755) (lf 4228276251) (lf 139104396091621) (lf 10201235480)) (node (lf 8191210140627843104918) (lf 35738154827808) (lf 8389615723) (lf 8191210140627843104918)) (node (lf 26391030841380) (lf 7583965263) (lf 3326223) (lf 26391030841380))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 1900710) (lf 11275395112)) (node (lf 10256524826167014998022) (lf 8389107757) (lf 69826572574767) (lf 12080283700)) (node (lf 6644080675) (lf 55530505150531) (lf 140754468831452) (lf 6644080675)) (node (lf 10994736874783114616866) (lf 1777817) (lf 3211559) (lf 10994736874783114616866))) (node (node (lf 1679533) (lf 1499191) (lf 4501501009324950700106) (lf 16107233392)) (node (lf 7969822190145161560200) (lf 864795044384964764) (lf 17114718383) (lf 12885639232)) (node (lf 55528894341157) (lf 12175328513094859710530) (lf 1153061708313116862) (lf 55528894341157)) (node (lf 11879686309) (lf 8389369941) (lf 3178833) (lf 11879686309))) (node (node (lf 1695919) (lf 101717107974313) (lf 59930565189677) (lf 1187924)) (node (lf 12684861589) (lf 69823216672815) (lf 9445818464107210014896) (lf 17046683738)) (node (lf 10846928735012479320070) (lf 14832738501) (lf 3326211) (lf 10846928735012479320070)) (node (lf 4058562945784431853606) (lf 17114587295) (lf 1187845) (lf 4058562945784431853606)))) (node (node (node (lf 1122437) (lf 106114751783081) (lf 59930162274341) (lf 15704563818)) (node (lf 29139004497941) (lf 549473243426603034) (lf 139104396091565) (lf 98967321215016)) (node (lf 35736342732825) (lf 141300197728441) (lf 8523833435) (lf 35736342732825)) (node (lf 97318121824421) (lf 16174948559) (lf 3326229) (lf 97318121824421))) (node (node (lf 368657) (lf 29140480991253) (lf 1908965) (lf 12214919222)) (node (lf 12282224791) (lf 68723839311925) (lf 13503584176538449985582) (lf 131953475846196)) (node (lf 3615787041520735256611) (lf 11953940561512599404548) (lf 139104060407996) (lf 3615787041520735256611)) (node (lf 3288703019) (lf 549490837693218842) (lf 3260715) (lf 3288703019))) (node (node (lf 647185) (lf 531454995955236886) (lf 4501492001575335968810) (lf 17046757502)) (node (lf 10404368998033204142098) (lf 4362592311) (lf 62129722499121) (lf 138551351017536)) (node (lf 99517413499043) (lf 5167996997) (lf 141304358904001) (lf 99517413499043)) (node (lf 15906349229) (lf 68725718556749) (lf 3318163) (lf 15906349229))) (node (node (lf 270353) (lf 101717107875993) (lf 62129722662989) (lf 15302008932)) (node (lf 2214846487) (lf 140200686117047) (lf 9445818463007429755056) (lf 139653278580836)) (node (lf 100617059377319) (lf 6376005711) (lf 3227913) (lf 100617059377319)) (node (lf 11745452199) (lf 6376005665) (lf 10201636888) (lf 11745452199)))) (node (node (node (lf 1105927) (lf 8855234388183685070992) (lf 59380406452260) (lf 16912523388)) (node (lf 83417800140907063963435012) (lf 1548349) (lf 9298240007368015970476) (lf 11275026472)) (node (lf 87045020344130017658339344) (lf 9445602264933595545760) (lf 1007707) (lf 87045020344130017658339344)) (node (lf 8560081976655523119240) (lf 48384216432660) (lf 3162395) (lf 8560081976655523119240))) (node (node (lf 9887797121271134814212) (lf 29140413874196) (lf 1908905) (lf 1106004)) (node (lf 396330512580509704) (lf 68723570810909) (lf 16175194319) (lf 12214501430)) (node (lf 93469629776035) (lf 127557309071496) (lf 572024230805094494) (lf 93469629776035)) (node (lf 3288703013) (lf 8389369947) (lf 3260721) (lf 3288703013))) (node (node (lf 1302673) (lf 101717107859607) (lf 130857655943338) (lf 11275477032)) (node (lf 4093878299) (lf 35738356211759) (lf 62129789599792) (lf 15704342612)) (node (lf 125906229502117) (lf 7315497029) (lf 141304157569216) (lf 125906229502117)) (node (lf 4228259887) (lf 6376087631) (lf 3309935) (lf 4228259887))) (node (node (lf 1319057) (lf 106115288604825) (lf 68726792429645) (lf 16107315312)) (node (lf 6375596059) (lf 140200551833759) (lf 1007715) (lf 138554572243056)) (node (lf 12282290339) (lf 14966989007) (lf 3260685) (lf 12282290339)) (node (lf 16040583343) (lf 51682952740896) (lf 12080685108) (lf 16040583343))))))
set_option maxRecDepth 524288 in
private def p2366449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194005402b8056002a013c0270015007e00f800a8b7f17a4005406980d2002a014c029001500fe2e1803e800b170c00245978b86165a02ec5d700b915b62eb856c8aff17742bf456f8bba15ba2b5c5dd0ad516d62ee85cc8b5b17742df45698bc615a22cdc5e30b59164e2f1859a8b1b178c2c945778bc615da2c5c5e70b95160e2f285b4881b1764206405d8b1a01722bfc58b00b900fe2c1803e8afb15f401f456f8afe00fa002c56f000915b62b680048ad715ac00245698ad200123acc5070eb11d5603f87548fcf141c3f348238a16208a407c0ef101d02be01180ae842b01e410a421380f2084a08fc077023d028600880a08e1b1464386421180f208420a8c01302a1054e009815282db00940b6416f804a05ba19bc015066d0cd600a8334805f003c017439380f60e4a018c00f0061027e008809e905b143438f4777803a1dda052c0190149029e00c80a6843f020410f412580fe04920c1c02b0305088604082208677007419d41638036058a0b0c01b02c120ae01980cc904f120c29844f5870a0dfc27a45878066033a2bdc50d105212c402e85870bce15ec413847308e200fa3aac5310eaa14ca2c2c58500b920a61ea82bf0a4d209e2928523057e0af41e9803e904b07b40f5825290470bc4410c3e70a85160601f85d70b01207e28784650a4916f61df86da8acb15940024567842200fc2b385bc8b8b178c2e2481d83be0774129481b853e024411e4819877214da40bc511077e148a3f3c3e10fcd205619c842090271184270481188c2116a407c0f10a6e14cc2738806901b05ec131480b84560ba414b480982fe09aa403c04d00961272071c3d50a4e038c1fe48058a0208ea401c3bb07c21eda400c04d009e0b3a3ffc249048a03bc05247fd84561e223adc02b0eb516162f285848ff7089411d47f98a1a148a3fbc4610feb083c27047f385d209523f8c11d041e0c323e8c2d50fa11fbe28a85408fab0ba43ea82d70d0e155433547ed845613da3f5c4c70a911fa62a984bd0a911f9e28b853e8fcb05743f1c43908491f8616e8540831719ec231818b0f2d1f7e21c84208b13162402e47dd886a10823edc0910152031a3ecc48f0f4d1f5e2aa87748fab020403f82d505ae0c8c33547d38a1e119429147d1815209523e7c5130a4d158e289856289e7144c3a544bb8cf612ec27947cd88ea148a3c0c08100fe15543c047cb844608ea3e4c2d509b612942a547c788761ca23dbc3ad0f6d1f16195833c8f87011402083da8f5f14543d747c18a16163a3dfc3a90f6d1ef604d823e8f770eac3c147b985ba150a3dbc11d07f91ed610781928f6701042f980a68f63083c26d47af894e14fa3d6c40308c6106a3d5c17f08651ea60bf842e8f4f154c29847a585ba1e8e08e830a8f43154c29747978806106a27bc2d704a9062e1d7867b0cde062c341850f08d60f3c291418b808217cc052867b09ee197c337865b074a1e640a68663028a052c0a0824b0ce6062c1dd87970f3f0cc41cd479d8a1e11ac292418b853e0b140c5866a8f33100c23683330831062e08e830f031603023cbc6250bde01cc04980990e211d3e14f824489ef050433d808100fa1e5c3cc819f02ca05ec33d840f0f321e6c33f84a10d0e199c28484f70e9e19aa27bc79b0cfe1e64201841901060204230846b09ee1564341479b8806118c20c4799880610f420c84630cfd1e5e19587968acb179c2b24797810601f421f833e8f2b08ac12b47158e2a0172250c0830102011402184bd0e5212842784793838606fc1874791844609523c7c11505c20c3204bc09704791e36150830a8f170894150823a8e53020c04085530e511e2616b82528f0f0eec1cd4785887e10aa2bcc579007d158e15685268ac3158c2b0478381360e723c0c2f706451dfe04d823c8bbf017425a858d0bae177a3bec4fd0136053411f45c98bca17223bdc27302f6068a163c2c9058d1de60be842e8eef0dbc19d477585ee15323b9c2c5048d1d5607683730ea91da63b486008ea7145c3a9417382e6099a3b8c16508651dbe0bf82668edb074c028476b82ca10b23a9c50b05c6150a396c753002a0044396476980260044111823e8eaf0ddc3ab458f85d2150a2b8c05d0ae2163a3b3c11d01811d9616285328ec712543aa473d85ee1cf23b0c3ed0ebf13342a4475d82f61cda3adc1fb00e11d661f283ff0eaf0de429f4755892e01423a9c3a90c11167e2f2859e8ea3150c1be85408e9f0b8c39d474d80ba035c2c385a18bce16823a5c2a70a4d1d2624d80508e8f09cc1344745897a152a3a1c01500220e7a3a0c225047d1cfe1f085428e7b09b4132473b8456094a39cc4a508590b1e16380508e6f09bc1334735877e149a2d8c5e30b611cce13682668e630894397c013002208fa396c39f0c111cae24285308e5312f427a4727887610c2392c2c50a6116de2d285dd0b6d1c8e11282ad04751c861b780508e3b0d9438e4493884a108c1b8849300a11146201846308a11c7e28385408e3b0d9c297471b8986154c2a4470b8e16001238cc09107391c3e002814f0e1d1c5e22d845f03ae0d9c028413f828204fa38ac5870e2700fc2b3c5670af515862b080048e230014387c03f0ac217942bc448b891a122c028470d8a160ba42a0470b80ba15942f385868e13161c02e470782ea10ba382c17b085d) (ReplayFast.packedGroup 6 0x221e15387a29107198c00485e28537000414d85bd90f21b922bdc3cf0b790a6e000829b11061a7a14dc0010a260a6c441860d0ce215ea14dc8830ce21904306829a910b21e436d8883877e158a07ec0fd0116035a43fc0090bad20a604380a08af70894156856310520a5c2a183d307ce21fa14dc56307a620a417582ed044a0ab43fd816110fe050c389858105361c242dc83e5035e15ec29f487d85ba0bac176887c910305840a1871090fb0584389870907ca21f243fc22502c208f42b780870b4a035a43ec5a90e121d5c08f83fe90f7112c0d74879879e158a42dc3e510b521c620186b4865b0e9c2c28709050e0e7404c80930af20cb42b24869880e10142b2416f831e106c203816e907304f40d9472f84721e2a2ddc1610e1614640a1823910e20bb4175853d03d5169e195839a842b1b6416b86ca83d70e9c434811f1071063611283a7047e026c04a81610e161cbc38f854307ce0f940f5886f0b0a1c242b985a70b7615e42d08287023e035c200829d072204c40178215031921de03a8079032907ae0f081eb031d21ce282839f06521032437c3a710dd08e61d3854307ca0f9c2a0870b0286004c11288730292050c0a68013044a0f3414385810e12141425981e7081a0ca414a8239073d21ce4368873073621d6194850490e715ac2b485a50b12035c0f3829c90e30e9c385853f0a820f9c1f282eb10df16142c487090af20a1c196886d0ad120fe1d3883e90db02541ce432d865a0e6a2c9c255104a164c057486b8656109a434c5a70b521614143885b8eae0fea42bc04100861f0c16785328b6f035c2db81ae90a71bcc25386f0909b1b4c25386d48e9b053420d471d85420454185470b844a0aac352c09d04791a8e21a84228c4f060421945f988ee0e4426c45c9829a107a2dac1e70e99112624585308003211400086bb0d5e17f431886610d721ac42da86b30d5e1ac41dd83e107660ec42a1853f051e1294282871d08921ad22dac3a707760f841d9854301a60bac147870a88db10dc212435787360ecc1d885430a7e034c1ab837b10a50dd625c842a80b7129c3864001844a211400086210caa1a1435487030dca1bbc1dd83a70a0a1eec1ce839b02c2027404a832900b60f7c1f1883f0dee0dd43c587fb053e1cac37e840b0ad615842d58579023e0d64200437586561a1432a86210282050c21385610ad21184242848f0af2162437e870106b212ac26c405b86520ec41fd835706ea15e42e4856108160d3a000c225108a17e400083e107ce0f9436d860d0c8219c4376805b074e1b9c35187090b1216142d3850502c20a1c3dd839b073a0ca404e80950e2615a41ac812f08021e2c08f428787a20f343894161844a189a000c161074e14fc000805b0dce1bb4252871d0dd21ebc42b86ea80b70e9c42640018a860b7417582ed109e14fc11283bb0d42037428283b107360e741fe800100b611241ab809d0b6905862fc86db0dc6150c3e0853f05ba058414386dc82c3129438e86df10b61ebc21a8160850f0b74366863d0cda1824305866f029a1fec23682870dbe0b241dc83b28d470bac2a084a509661c7437446a187761eea2fcc2250d4e1a7434f83e10a7e12942fc86a10e3a1a8c3d788570d4917e61f083a70bf111b60a68403083611b43fd4867824a0c82432c4090a09218e08f840090c30a8411e44ed891e13b242fc0b504c9189e1548149047513be107862682c31afc36686e1091e13bc2168423043605fc0b0485b8dbe1ebc370471d890a116429785310e3a216a42ec2dd0d9d216e07983da90b3083c1844857886a10aa236c5430a7e12c4236846f05562156176885385d61c52423c14b054608240d4884690a30354388484f80f601dc1ff46738ce600242e6484d8c1a1904338869f107f053441f484b866e00142e348498806131c374484788de0722422c5190a3e1bba164c52f0a660b2424545938b261622421c4610a5d21062b785aa8b6b047c1a785b50b5520fe1128505047e1fec2028407013a025415485610af220f61e6883b86660e6a06ec3bb07f60ff43ab857f0b56047c06e83b28bf318b42fc865d0a0e150c17682eb0e170eec282839d07660ec4202840707f6021c1ba870a90730ff43ac83cd0e2920de150862a86ff0dfc1a1483587220e3c38a48338d8a11ac3614831877e1bba417c17d08651c8e21d842a8caf144428786e88ca70b7417486bc8c9f1bf423586f68c971f0436387af0d89190e32186f908d61bca323c01b00320922321c46508ea1bc231fc3bf0dcd18ee1df85cc8c6f00ac219461f8276187a319c14d0e4518be124824703a6058a315c225029a08ea314c2d70611073622c81cd08bd189e08e830e8c3f072c0b0400b8c36002a307c60b0c5517ce30386288bdb180c31345e98c3e17a22f3c6230bcd179630b85e48bc717fc2f145dd8bee17722ecc6130bb1175e2fd85d68b9b183c2e640718be601c22e5c5f30b95170e2f885c2804f005c013401f8bd6007a2dfc00d0b7d00be03a802e806301d4018402f804200ba018c021006101c62f6807080130024038400b8c9e002a315c63f001518a631d800a8c4f18dc00545e98ca6002a2f3c65700151796325800a8bc718cc00545dd8c56002a2ecc6470015175e317800a8b9b190c00545cb8c52002a2e1c6270015019e033800a80cb)) (q (ReplayFast.packedGroup 6 0x40441280ab0e1221a428241bd800e231418b86230c061464174822b0a1617c42f58019001a006c125829f0a4e05840de829510461d4412983d30af2078c2c243179186227c18b461784920c441254317800e22842f48617062e231230bc6170a95228630b88c30aaa2282461c61711861522462c8c50bc5230e00388c30bc615542f488c5800e21e430748c38032006c124824b062e0c442a743178032006c12483170495185e00388c305f60fbc2a685550aae17a400584c7000e185c31d87d29187133c26680709183006400d88bf858a092a3f1c7e30c2507d60fa821e917b0f742a8471d85b61c72410c51905da208245dc11b054a0c2a45cc2a3061122de26f8305080122d6103882509b522ce05a80c69163144c29148af829e0acc11d48ad85de209438f48ab897a1c8a454c4a50fc314643f048a7882a0e7a208c50508220e6a261c4c307da1522452c1110615228e20284070ac107c60248017003606840d281f1044122862a5889f87de0fb417c8070913b101c3884629841e18a244dc33306621c42244c14f0f2d121e244848700a10b2e16582cd00a11c86298852f05960b34390476d8a6214bc21180f30ed922660ae8422912f083c26f488f883621ce281823a8e1f051c387486b857a1204292483f880e089c2824783899a15423a4c3ad01260f3c1ce45c984aa07a412b45bd801200a22d5c4b9085906e609581b9035d13560978152896b0f241e5885488fb081c18443d5829a1eb21dbc07b10e50bae28c82eb095e15021afc4990e910cde43b814d0ce90b1e201850485370edc1d880d501a20f0c388428b866611dc2e4420587860e6a0f3c8370dcd06b606e81610af20f4c23d852282c30f54158852681bb0abc23e85248003037429080cb0d7600040b0855a82df14642a1416182c2146429f843b02cf12942154137874e08ac12a8593010a022c0f3839c81bb032c35783a70d7604dc0b3816105ba0bac17685190cc218c406e86b082cf14640b08542826f032c35786bb0a32198431885fd0d2e000409b855d0d5a134c16e8803023a1e942a187510e3e0c3415282a307ce081419687090ae2000c11885a10bc2035c14e81ad096904de35c85590d6e04dc0b0c3e10d6104de34b83a70a32198431885fd0f82150c29f87af05da0bac25284ad0d6a1c242c485b1026e1acc0b0832d050e051420383fb09aa106a0b0c20b08f2052c0b74137890a10dc3c1845a819701642de80590e061aa434286550c42089400086e5074e058438580cb0dee0534315883f106e08fc14584ff0db2026c04a841b083a15641af833107321c042be856f0aee15a42d5802f026e06540b384d705360fec07d8400819701643818001066e016438180cb0dca00042ae82c7077214ac1d388948b8b0e441af84d8858f1c0c42286a9074e1c2c0b086850caa188411285c5058e1bf44358095111e22561cd832b112710dc210486b847e0504435839e858f1a1c311822502860a7c163823b02820ce421345c586061c0434286550c42089424286fd0b8a026c04a888f0a0a102c20485650ad216a42be8391080203ec08f488f911e224620585048197016400080cb066f156436c878b02821a72065c6a90dca0cdc1d3870b02c208942ae8701019616ee1dd86ee81970c0c34a86850c4216ec1fe83fb02220e441d7856f0b56047c07c82550d9609d405a87190195223e1e6857d0a0a1cbe20485688b8b08fc0a0872e866f103c1d3870b02c21a14310822501361dfc14f839f0f760ee41e681430afa1bf42e2851d0a0a102419b488d8236039c1fe487d810a02ba439c07909bd218e03d883490830a8442c40a18b1a028202cc88500b11e0e30f84228e6310dc211472f873e0cac236469d886a123c21142ab87820aaa2ddc3fd07f603dc08f8391108116d615087a2855703441d941eb823e15fc2d5418d894a03fe21b842a817f089411e8297052a025407f85b480b3146400080590a860bb417582dd017e1974316869f0d3a0eec1d3878301b902fe28c854305ba0bac176853f031a02fc37186090cda18f436d86cd075a15640b086e1095a025c4458713106a0ef41fd40bf817e0aaa0c6c18d0a321f0435f868f0a860b74366827505aa217a0c6c5190a8607ac1dd83d1079a18343208671074e21f202cc3e107ce0f9430686410ce21a7c37686db074e01640b0870b031a0bac16e888b0afe1b3c14385ab0ab2047c37588350801050e2428536817f0f441e6809b075214642a182eb05da14fc11281610e6208fc427814d028602fc2c084b110e5079e14e82970376079c1438708831b1cc428c872f03190aae28c854305d60bb41d483570a32216c05f4239890a109a04bc2250556025a02cc5bb01360f941f38519044a02fc02c8239047d16ee17583e507ce02fe04d83a9044a0584398823f02860cb40118021017d07ae1d3884f0a32150c16e82eb05da0584385873103d60ff41fd86510c72047c2ac85a90c9a0e44389435780f601dc200418d8a3216ec0c6429b906a218a000c0010a260a6c35d83570d5d06f61578525037a0a52445c2ed05d61c223f9c22b0fe522262a182eb05da149c29183fb10b60abc1ad871485330a5414c823301ad0d5e35886610c6217f444483a707c20f3c1ce809906ae0abc293488987c2150c16e82eb05da0e9c330863101b9) (ReplayFast.packedGroup 6 0x1236293848b87e60c2a243c5410ea207a40f0870888db1b5c3c486c8889f230c116856888930ba43868253072f12943b843638cb600242ee435f82360f441fe4311853e0b54040807d06220bdc33382250ff614241298141029a05940cd865e863b083438a410b829e042a180c7290cfe062c165c4c70855001e00387208593001c16542bd800e16f215bc00706bd090600384868443001c224421b800e1db2104c0070591019e003806680cb001c0324029800e00a2034c00700d100ae003802a83e3001c3ff41dd800e1d8a0ccc00709250146003805082ef001c38b4111800e122a081c36306a5007e003802b005204441338007003e15542f381770016019403385ed0602040c0cc81a103ba016c2f241e5800e18da0f1c0f107b507762f3845b094a1c320d0c1cb0365066616281110489040e08882c5048a001c088801f0aaa179c0bb82c500ce172c08b81d5048e040c2ec815d06be087c074831a8223007c2aa85e704da04442f6401f800e05dc1628067003e066413c821f03a214c20ccc01f02ee0b143b2800700ce009c2e58245048e073c078821f00a206640ae877706d60cfa00fc2c50a66001c16281a10b96007c22481770a620d7c1b9849d03aa09120d0c007058a172c00f84490bca09b42f6853106be17640c4c51d02d308ac20185090a09007e0c482d5058a007c2e185bf0b9a0684192827904f609b42eb85dd0bda14243b285310772045c30785e5075a146c1ce809304561cec12a886502d605a405680bb0ad20ff420083770b11068616281a083130b1418e832104f606240d0c0ed0a6506260038065024905de00382c500ca019c2ac8177031209ec13681a10096125c0ee8866834315641628533000e05dc136827b04f2172c0c48559058a019403381a1064207743b1848f01e2058c12541dd8f4e0c020d0c0ed024906260bb826d0bda0b142e680270312123c24a84e909d60cec19f41898a3e14243d385e707c2163a0bbc559058a05dc10e821b0a62123c0b1824482ef001c2ac82c50eaa0c92081c00b0bca129c28a850708c2007c2e185bf08061ebc38f810309b21d5c20d8419089e1144095832703ca1c242b281318466141208bc0070b961214246848b059a05dc2f38117026217cc078860f0b9a091c125880302c609f42ee4177800e00ac0b3c4c7086504c6003802b008e001c0b385ed08c2172c245848300160b3429981310be600ac01487b10e6e175a0b3c1110bcd04c62aa81178bce001c015802902221ccc2f64111800e00ac3868047894a10ca00ec29d026205b200cc2b70a51005e19983310e1d00360a581450e21001e00383a70fc5001e00381dd0c26044400b800d0bee09c42f182770bae053413a878b0c0d00360888017001a17fc1368607023a006200dc4c70a95006600b8111001a17fc1368607003a001c13785d706160c3c16e820f0c46186c023800d0bfe006400d824b002e044413684bd0312154c2a54047802e044400685ff04da011a085c86b057a2012006c007001a183a024c5590a6100360ee8613002e0444003809b001a17cc13985d7029a1d02006c09b03ba184c085800d0606005c11a80b9030a0a12006c09b03ba184c2f8800d00920c5c1cf83330e2615d401887668093026c0ee86130be200341cf8333066201242b985790062045c060410b8566053c12040718412052c0c7401d8542180a00bc01d087e005a00ec0070bae00740ee86130c66191c2ff401d803a001c2f488c100e2188c08585070002005e088801700360682085c01d00e2188c4608507087e0002038c11105ee1f5c038810b04c901c608882f70fae1554131854b03fa11b2024c5eb001a08a41138560803b181c003804900e2002c0f885d7003a005c19f838902ce225a038c607000e191c2f182a1044a0774309860b0222078c110826504c620dc11e85fb013605dc03885f68443181c00386470bc60a8402481dd0c26005c00d82d50c5617ec0d282030611078e024801d002e0e5c19f40498032006c024822080e302c40384049809210ec30d4049800e07743098607009220dc2eb404989a6044402480170036078a44fc5530a9911b61c28070844309242ff41e382f620340f1819a83d303e407d854283c707cc11041a182f606820eec01b003a11b20c4c29f0c0e0b543d1413783d20774184411183c604dc30381890616044409b8607000e0ebc44f48c3845e14120c4c1890c0717fc00c801b053e092a168c40106ee0e4a023c049008e006400d82d10495044630185090c0608ac09b86070c060b5c08848a1878a144429341118c06095405481890bfe04dc3038019002e001c00d824b053e0c2c08880c9113f04742ee47ef878a0e723c6c2b3047606fc1844189826e181c301850905ae0bc408881888d4b166c0a941898c06088c12a81890bee006400b80a9075e032218bc2b50d490bc616b878c8503129c3f74189800e180c2848235026e02e414082230c0e005c00d83ad023a078c129830d02ca080c0cd85d70312030404d860e83c704dc30382d70c0506f625885848203142c17882550202150a09bc603062e06f40f186230fc61464174850b0be217ac00688210a821d4409b47e3800e183a0f1c0070bd22304311850b003a006c0f187e30001078e28c82e90456142c2f885eb001a1f042a0875104aa))) (q (q (ReplayFast.packedGroup 6 0xcfa08fc2e90e75033e0488246819b1e1c33940c987c20efc1fd407f827210ba039c0b504e2099a022c50707ca12b429f4043879e1fe2020c3cf116100760b287388033011432d80430a12199c00e8687003201042aa866b00c2017c03180cf008a196c02185090cce02d403f807d075e0332021c0730cce010c022865b00fe01f445987b30086018402f80630c0e047c0648248823f047c0398667008a196c021807f00fa090c459411f8c0e010c030805f00c6091c064c0910cde0e741dd867280e7007434380190082155433582d700e5020609d816280e701cc32f8043008a196c03f807d00c2017c03180811106088c0a682550fb608fa040c01d0d0e006402085550cd6154c33f80730cbe083c184829f061a010c3e18607048e14dc04884610cde1fd41fc839c80e70104021808100fa1f54115825302ca10fc0d14043803a1a1c00c80410aaa19ac2a9867f0f86011432d807f00fa018402f8063023e199c11582d704a6095405480730cbe09f444182a1047a024402180c880e7199c335862500e617bc314820f02d60a7c15182a50f1e14dc41a87f6823f011432d806100be018c067c27104ee220c41b865e808700743438041087e0c02020c0430d0611d42898040808719fc02180190cfe138c3914043803a1a1c207837509410066022865b010201fc067868303160064021827b064a144c14f8524808719ac0c585d08083047c29140198d06062c030805f00c6220c020866b023e0062020c06300c2017c4418683008a196c020827f0c66197a020c08100fe010c02082d30649033e312807300c2017c2f780630f86075c33f82831106033c32f814d0cde0a2c0d282cf0cce088c3e5823f053e025404e853508c2107c20d82a906622272167c0450cb6007434382750f010696031806100be220c41b866a819f0a0c022865b019e09fc13b86670cde018c030805f110619ac3e18043008206941678538834b088c18b846110c20e9c31280730bde02540d2839b06660cc400b87cb08360acc44e41a5812a189403985ef079a0e6420f8419029e051c2028710819f0a0c06781a5003a1a1c3c08856834b0244031806100be220c040807d0cce088c11f81410349033e022865b00fe033a141c1d70cfe007434387c3019614bc299866b08c20a7c141865f008a196c13e808100fa0c4412181a5887e0692188c07f008a196c13e80cf80fa0ebc0674283803a1a1c107858e83af00743e3868683170074343847503ae19fa08fc3cf0cdd032e2aa8764808b02e42d48663019610fc21d811f06221a0c33f8045010601f4219833d0506062a188c0cb087e197c21d867f0cde0ea431280730bde0f3c23a833b0a460ccc19884ff08361d241ce809900190a0e03083110b620a0c0c185cb827207c22d8c17f0b950cee1e7839a808b103c022833a823f10a408f40cb803a1a1c041807d085612f4263867f0cf6062c065879a8b53007434385a9098e19bc215843f0cbe053411287bc8b530074343840f010601f433d84030b52197c21f84a10cfe118c20c818b019516a60a68403003a1a1c041808107aa106c33f8461097a10ec278447b8446095a1a2c4070252106a190c47b096d0c4600e86870f86018402f80630aaa006c3b285330622220a08fc01d0d0e029c33f808300fa10cc263867b03161f143cd40cb86560d12053c4bd0e4d0076031806100be0c8444185070a76032c2fd866b0a0e047c053865b00c6018402f83211106025c41082250a32061431280730b52199c17487c10e1a095439d83e1104a1c242c485a10b6203f400e45a98bf619ac040807d087e1dea08fc519010201f41f287c10a7e199c256877b087a19fa053c5190bf619ac031806100be0c844418607044a19bc05c85070c4a01cc2f780a70cce208c309827f0cbe053411f809d012a141443485990b5202bc08f85c90eb21c22309c06300c2017c19088830bf619ac1128507010201fc03e86130282053432f819b02ca094c12b82d501520c6c40d80c6814f0c842fd866b00fe01f40208275016a029c06346138446020403f807d0f9608fc14f809106361f440634607874e19ba196c43b06e90c8633783210d060f3c1d385070a1a1894039806100be17bc03181610be22222190c5fb0cd61f0c16285370a0e19bc03f85fb0cd60b140408613063609b433382790cbe0c842ac867f0c0e196c31280730bde186c0a581450e1a208417584ad0659186e230850700fe17ec33582c50102184c18d826d0cce106c28184488c27181c2fd866b058a1f0c020876506260294123460b8282106a303c5fb0cd60b143e1827b048a050430384610a6d181e041807d083e0cac301c3af067917fe1b0835b080117ee283806100be018c2fbc2dd0a32150c2f8c3e10ce517ae09c81628bc711e42bc43cb87c21d4a1e4c3cb07921c4a2f0c3d90a4d0c76103831c85df12bc177882c8bbb056412545d18a260a9c29245c3814a092a1bbc37706fa13622dfc4a70fc116f621c87048b1f1f2418445718ab21d92223c3b1088e14fa2a0c5d1072512ee1e787d283af020c040846108d612ea077c249048a03bc0eb805088f715c42f042b18a46149c23d82b10af114a603781f706a7117c1b3835289d704441668532893b15543b0849709260fbc17d854c892f155426782f90a95124e33380090bd9) (ReplayFast.packedGroup 6 0x127436486c1078a020c17d8493099a03fa041c49d0d92154426387d30d89011e04d8509008e12840ba85ec808f142404d85070d96075c20f86c70d7a1a6410781fb0d86011c0c1813d0752118423180830d890ea6284809b083e1b1c34c86bd0a0e1b2c0eb820f03f61b0c0238165032600b422484fb0fea136c20c8389094a0cac2a8833d05aa0ebc3f8868a808f142404d841f0d8e083c28386cb02ce1b14231804709b507ee07f8437094a10bc26d818308c204e421141d982b609320ebc5090136141c36584cf03ae05e430541d78a0e142404d86cb099e107c36381d70d7a127436481fb08ea07620fdc09b0a12141c36586c103ae1af424e88170d91075e284809b0a0e1b2c26781d70d8a07ec294816683f7133c32341d78a0e142404d86cb099e075c0ecc0ff0d85075e283850901361b2c26781fb0aa20f7420f86c70d320ea436081d90c6a180427d84630fea106c0a582db03ae218a1d4c5090136141c36583a90d7a133c36080ff0a12026c28386cb093a1b2420f86c70d86175e23a88168753141c284809b0d96133c20f86c70d32175c32d81fb0aa20f7436186c103b218d430086630d8a083c42381d70fea0ea41864663899e10cc0fb852908b5196e36184cf0d8e118423186c50c8f116c312c1f70865175e284809b0a0e1b2c26780fe885b10e421640d181a221420fdc5090136141c36581fb099e10ca2a3c1fb030511261f78624883f142404d850711561b2a09fc4bd01fd026e31b809b027e09ae13583ef07da107c2a2862700f9107e13583ed07de107c2a582fd00f9107e13583ed07de133c25e84c70602151c44185350016179421783d5086e1762135c26b0a9212f420f426b886209762a8825d101200ac135443185fa0bfc224426184c210ca20fc7610eea153416a82fd05fe107c2a380cd0bae2104005419b842e066a142c4cd0861097605b86068137141c2f3817f0c8e09ac219825d0746026c1d78694813702e428386470bce05fc13386e5027e128404d82848c8f141c2f3817f0dca04fc35d80b50d2a10bc25084370d521df437b425d84ba179a260c439085d12fe21984bf0982002213ac0b705ea09aa04dc50704ea02d404d86948c6f05ec25042758a0e026c34a82750cb5026e09f85070d76026c1d5825f8b760e7212ec385021a07fc004413f8a0e097c2f385070bf6097c33186d90c8e1ea409f875d0a0e1a5416a825d08761c0212ec7f10d5104fe283825f0f52191c084825d0c6e1c0421b813f0ded198e32386670cd610dc331466b8f5201a2331c25f0a0e1bdc323826d05ea198c380866700d204fe27d84f902fe099c21984a50c961bf423184510836069c09f466785ea018c13682f3057a099a331c6370cb7099c0bf85e68c6f098431b84328c8f141c12f86470cb5197e049800c8c8f02dc31186a90bce05fc3d48263086609b425286370c961b6438086fd041e191c26d465b9012179a325c4cb09920af2323c463086e1bda31bc4bf09820af212fc62f04bd18ce2cd857c8c5f02dc17f880900c918ae25e85570a9d188e137880c8a8f05fc00484cd0865097e31182fd04be11262a3807d089210ca12fc25f0e7a188c17e82d50bf618ac39b862f0a92133425e80cd0a6a00241b187f1001518be12f86230e7a0bf42fd83dd07da033400483630ce61edc1dd860e8c571d84031462384be09ac31181810c4b0fb402f462384be09ac0c0878300bd186e15288628c2703c4052425f8c0e10cc30385fb04be05ec0bf80ff0c5e07c4052804b02c5073e0e7821e8c1710fc2184607899a133c15e45fb80e617be0bf802a89671aa435d87e50ded06f625981bc896b028c123449585860b0402843e98a6614bc24a82c88793141c28f82eb079212d425683e904f912d617680dd0a3e12d42c282b087930bac06e851f0a861d441f585850e120f2415845df85ae0a520d8c1b1001116c6267854a8b53141c38f87510bbd00662898734800f006400342c980320b2215bc019056d090600c82408437006410d420980320822004c0190011077600c81dc833300640cc4051803201420bbc01902ed044600c811081df00640ae8899084a0dc4077458f814609ec12345398032044422d4535803221fa296c1fd03050aae28082aa89fb13f438185110ddd13f628685170dd906ce22e845903f206ca110c01909c62114110852d05920d94275c4c708b1088600c851f09c6088429880f10e561b9c23084ff0c16092a271c01909d614ba250c43f085d122621c8000889f10d4216437f887e0dfa224c17f00d1107e17f82fd11050966174822b04b10ea608a88628733150c29f83b103da0dec2ef437584561aaa188c6ad0d561a2416b8886857b006415e430183fa017e00c805e8537147c14d42cf84560b3a155c4fd055506b628981ac851706141454059846a0162169c46f09110b3e28584488557140c227428b8a760002006c0130019005e009801680b314ec02c42838a32192a0f5c07703d509f6283853e848714643dc41618a26058206ec51301b9075e28f82aa834b146c43241a18a321f020c5c519101505ae0fb8838827704ec0d040cd803200242f94083898e116a03ec01900120792031c0190eb5017e004802a8033006433b843700bd018613682f704c5017e03e832b0cde181c030805f00c6033203ec08300fa)) (q (ReplayFast.packedGroup 6 0xb8412a407d8046009423d863480bf14fc0f6854280531214297842106de086a013c2ff0011007e36781e70d3d002e1f08242801300243a084370cf1002600480c7081e042401385350012017c014809b02ce1794063800b08c60f54441801f019a01f43d840c78052026c02f80a6805300a4063426988e21fe2063c0270a6a011c00485cd05aa0a2c1748883062a17b2014c0470bed009e004860f0ce60eec1348029019a061440a8009004e0af424985ed0e6e0894150877f073a0d8c0488277114a031a249c493013619cc023851f04561764282426980520b540668185057a002402f875304d21cdc13b822505420d8c3bf860e892700a42f8853b008e1c3a014c5e9013600a4249807d0e1900a62f4809b001200a416a85cc80fb129403e4625822214da2f4c05f0ce6011c00481670bb2179428d80a7001618942f4801f110608942824625877e18922ecc00900be059c21785e50872100c2ec482787e20e8a40ac009074e183a3d0c48f0f41202e2ac88268b9b002439f85cc88db11b411586c8900b02641ce452d8a5a10ba024c2c5091e01223e5c0910e5b0e7437245118a221b02341c1ab052919fe152880a8c9f1c0c1f086ec8c7720c438145e38e5a1b222c3c4030da511de41986c88703193c38141c98dce1bb423586e8835306a40e44215842a1cea1bfc3e10d810da628a85170dd10d0e33f805084ff11dc2f1421982be014210bc57b0dda0eec37141798f961a0a0b8c051056e2052015c3af005504262f485d90016173431d8178805700ac08483a2805700cc1bf803304fe04244028121005605540b88008805700ac25041a386e60f6a0bcc5110f9904261d7827f006610fc0bc8109057a0d0c1c0842a821310fc13f8033075e0424090858701460d0c1a08369092a0864028417982f2085c0d142418af61f3a0ecc49503b2014207cc241084e057c0ac81b306ca014207bc0f901ee095241bc16509410a0e02382828ed7057c2114737857a017c39b473d887222622f2c0090bc91a3e3b58252898b131439e43d98dc61b843e686dc85630eb41d3868e847708ec1cd40dd81ba0f641584835827a060a216c047058d09960bd842c816302c4132482f88d220ae10584da90370b5c362466f8cde1b0a406c733063a22e4389480b85461c4a39bc8830e6e14d2312c0090c490a160bd82849013198419b865c900b09fc415445582b2109a229c45308a9200e1ae835907f51ffe37d84030de91fee2c281ac84cb09c4132445389fe114a3fbc6ff0df61eb437a47f388c613623f1c17908591f6e08d830a8fab132c22f47d3899e20ba1c2c3850855114625384508e2b1c5437047d18e021ec435447cb90a61bda3e4c3830f5507fe0ff84d08f8f1acc11186c28e2b129c36f4679885e0c042154649870610aa074c0e90649128e111877e8097013402584a28c2b185432486790e291f1630886450cea1c523e1c6b90d92088c35c87bd0d251f063ac86b682e702d40b947b98922205224fc04d0096127a0ccc04b02be06622b9c2df040e0c320a4c5730af200bc0a481948f67081c26d423b833608ea3d7c11d0236027a3c7c6f7090a1bf23c4c4c50a951e1e04e83d107391e0e04e839c85630374158458f8586163a39fc0470e7d006e263801b0ec215241f7806308651e064278888817f0df405f43998a2e0e62158c51305611df60238504890f01e42434627899e189a3bdc04700b10a2e11a828a862b01a418a473f8a2e1cfa27bc22309ed1dde02387908eeb142c3f9476d84da1dca3b3c07700f20c3a3b1c48508451d7608a83fc8eb7167c06b445986de108209dc459027611720e9c1d300a11c6638c82468eb31acc23186b48d071a0c37b4755827200aa0cdc09d03351a3636686ad0f7a1a322dbc3090616076c07a85b6857f0d7415f4753819a0b5c249415b82b609ba3a4c6470a46149c23a82a70da9086610c831a8e8300242ec473d85fa152a0cdc095002d05c60b8819a81d703a40758246826304c42b0473984861ab239ac2c90a651cce03b80790619199e16485368ca7173c1c945e1874e19b215fc3610831072e15f85e08103072c04045f38cce09921ecc3d907ae15e218ac0650be6019c1368314810709ec04142158ca60852312c7d30bc907e60fc86248e5f0e14268472d879e1afa394c38508651c8639785888e2f1c5c37041818302098a38bc3cf0dfd1c463f086ac862b017c15e82688493092418a824a805300a401587468e1f0334121809a84df09bc12241518c660542343c6870d7d079603e882f03c91a1e16b86cc88b311640fc845c8d071c34361467f82b609121bac22506e919ee17486c88cef0b74369466f85ae1b42335c6b70fa61ad2331c0f101e6092a32dc2ad054e1ab2323c4f30da1182e02c86b88beb1c0c35380470515179e24a824a8a53011c00045098e5a17d2232c6fd08ca1c02283c22505420a5a27dc6430dea1bec23186fe89f30e9c37244c1892a12d61368244893b143428786fc85cf100c20e42598a1609620ebc2e505ce1c2204dc0090bcd011e04d8509008d020e02884950969011e0eb85070d96020c02386be883f131c2a8408387da0fbc2494047883e1b1c28386cb008e127436484f901061b0c23a86c1078a148a1d4c175098107ee21584330872060a041c41f0d8e141c365804703ae) (ReplayFast.packedGroup 6 0x2074105835304ae094c05d81d7071e100207dc04709b61384412838f096d00c601e80310e0211e437286bb008e1a1431086550a5e21b43c38227022500f606d8701006211e42308017008e0b1429b83b90dca00f41cd80fb0e31044e422850481f71a14310865504f61a5404c8093113621140ce403d88c20b1429b83b90e5900ee070839c8063036c00b841b0832050401e803b071203ec01886bb002e036c16281130d2a2014372411384f60912018c32b0d0a188432a814d028e1aa43728331033621b42b285750062044c34a80330c05044e08c80c080771c0401d80fb87821bba01dc4d909c2078401d841b02820c0c342865508020fec08c811306ee1a5402e85c104221d3435d82c504f61f2c126403d8e02106c0a08419002e0c0c02386850c4219540df803d06aa0d7419783590bf2200c20084e106ee03ec0f081eb0b1201742e082110e9a05140c386bb0ad21304365822f0156095a0dfc70108320cac20d801706061a143108655042a05340a786a9037e15f41c4857700621b940cd839d07f210fc19f80330461085606d801708321b9419886bb08360b14372821504bd08c60608694842b050434286550122093413c827b0d52197c34a40db8e021c0c06d84750c76144c0f340db8dee036c31d84370dca0e9c23085a7084106a6193834e81b718ec4588702802f005c38186d90c7613ca00bc017046a1b642ae87010dde085437b80070dfa1b9429783a704621cd41ed80db0b4e1bdc0d4845188c2224a0d4c3a70dee188432a84b3086e083c21281410f621fd41cb84ab10c60a8c0d442318dee126419c8892842b1b9438088450dde005c36c80470c4219541d383bb07360cc41ce819d042a140c11581310d9608c4032439787c61732118c6850c4218dc0bf87ab0d5201cc25286950f62026413f42158e02211437783bb074e0e6c36c80470a0a104420a80650a5a1aa43e8820f072e063a0cec40704621412094c4a90fe5005e2ae86bb0a52124c37286d90542011c380877f0d2a1e2c11e8095002e1bdc36c82a1047a02540a0871d087200a421184290dfa1184232819d0252085438286ca833b188432a845103391196103813705b212ac0d581ee88a321942b2419d830a1a1432a85af0e1205b41c784a9042a1374365820304ee05ec0ce40178db21c2c3c583a70e021a1431086550bee005c1cd83b9079a15e445188430831089e113889b07350a2e34f828b0d6104ee09d81a2888f158c35d40c7818e188a213c6eb094e1ba21e5c2c503e609120dfc4d909c206fc0f08566871711e420d438187be0ef41c583fa86230e0418886b887031a2435586ad0d2e0e0435b82d70fe10e0635886ab07021aec1e586ac87031fa425e85530ec21d141f7801b00c61ad4214844f02d21aca179c6ff08a21bea10dc3ed0435071e23286430a42071c1c0849d0a42109c23b822b05d2184c21480470ea2150c22383e705e5119621d864285e70584179444788fe11c437844278c8610ec1adc7a900c90d5e116889085eb1c1c03242f385e61bc4240861485e711cc23587c483930bcc17a8008838f12f421540c9842e0ac402384650392109c06486fb0dda0f8422340c98a12085c29a85270a6a0d5c42d80c905d21b02064c1c701920f841ad80e310aa0ba431a4427842e14d4291867a83930ac423282170a6a0724291873f0dd907261588535008e11942a1842707c20722213c4e908c2085c1cd832b084e05640324465842e14d438186e50736148c195846107021f74232461b87c20682076c64f01d9184e02388ac8c1f0df40f085848bef11e4159814f111d17c61f381e907f917b61148095047d16ce2d9816c8bd3114c22b84ab09521c822f2c22b0ad215942c481d70d0517660af8339010514562868780817f1c2c05f44478a2a111a285c50b04a508561278214815b131c05645d1875e0e8a0d8c3a307de0fb40d845cd87761d722ddc7c30dc50ea62dd86aa83e70c940f9831e8083174402086cc839b0e9c1ce40ad839a02b20fdc3a903f507ce0f981ce80d310e403488988b771ab417186ba8b0f013440386668a6b195c29a86fa86d30da437e851b0ddd1526004854581660e8a29ac51b0dd906c603281b1057907961f7854503c914be2dd86e48a5b05d4250444988921cba274c3e10db5132e43886b28937152c08685488927089435d44298a3a147c37443d588821ee21c2c2d905b60a8c30d42858a5a10aa0d1c533034614c209dc2cd0509040e09d86490205077616682b681d30b140ee84e901d2091a07cc0a304e2091a003c48509c61cac00380f301f10e0e24d876a84330864122421f863e0c940f9821e86e7187c22d43638eaa10a42114353880e05b218ac45b0706117217fc4c908650af61a9845a850b201c298421b87de0022100c2230f7904961f387fa81d703ac092417d801205f40d884cb040107b621b81ec82c707540b141ed870a19e2056c4c7015a059a0f3c5230e050766264819789960022076c27d0e0501a6015843f00d20b1413c876506e6184c12681d901da10bc0cb832480d310fc034411787761b02034c55900d209e40778773100e0292034c2c504f209140aa811680cf1b9c37487ad0dd50196032806900ce00220c1c27110bd04262c386d0819b04e40c140c785fa0bfc1428008815b05ac22f409b815a)))) (q (q (q (ReplayFast.packedGroup 6 0x66a0c5c019004216a20bec0190042075a068c021003203420bcc021003206f20bbc01900420f220b4c02100320e6209ec021090d00360108019001904ee00c81ac8273008400c829a824700641434121804221a205fc019004202fa08bc021003221ba087c0210032222a07ec02110c503be010851481db008400c859281b300842b6400580420012066c0210ad503260108564818b00842b440c380421582052c02100321c22051c0210032162203cc01900421612036c021003215fa035c0190add015e00c8580807f006401f403d803215f2018c0190e2500ae00c8578804b00941ee821b07de125c26781ed115607e410b802b0faa116c1a3846100aa22c41d886ec804b008c012803d115600c201ec41f02ce0b2c00d843f0626172c2a34031804a008c018843701fe00f413c80ee807b133c21b842f019a0d8c21283390bce078c05280cb093d00c60128031005714d40154031858a155409d402b842e13ec45886c90dea05a437d402580460ac40328025086e0564212832b0672179c048839f00da1b92012c023056200ac0328025006204e421984a5007a0bfc0cb403d82f201bc01e4031804600ac032802503e2015c04880a50cc600c42c380c880630ac402380310a3201ac1048319062605f417f816500da0e7408f811680db1afc27481a080d7085c1ce83d880af185c45f85e704960924064805702fa12941ca8351070d00f601e84030df90096035806d00460094252802b09a200c4037c51900dd00c6297803080df011c29f870d06fd00c615886cb00621a5202bc29f058a090427e80ec8057019421d832d085e04e406482c50ae2198c2e1402580ca10ac21980ff027204f415e80c9058a22fc40785c2804701e4011802b092a0b0c1608025053e085c05c87cf0dda147c115829f042e011c29386e30dea0e9c0c9819d082201740f38167098e05ac0bb402b8146008c015827b00ca091402b806f0272013406180c505f602cc06c810e818b0ebc21986070745030e09c80c3097e156c0f940c3875e151202bc0650272031402b80c3021a0c7c18d855b09ca1c8a02bc3ed0436015c0f281f2818b048406183ed04360be40f285b081871ca41f840a384f6019412281570105017600c8021008e08ac38681a105d21dd4309810106fa164c02e808b0b7214140c5829d037621ea037c3af0746030c1234023858a03f405182c5005609ec3b982450186008c03785d1019a1ca2011c0a304f61dcc06181210056008c1d7882681470664015827b079614ac0c88023058a1dcc12280a303aa0adc04185eb06e20db40628123086506660158023058a09ec29b8773048a028c1ed804f06d60dbc1b280c5058a00ac13d80750bd60204219845d024707d40ff831a818b0ebc03780cd067a031439485d080470b1413d855501fa068c29881230045064e28285270ffd0646162858f0c4903f62ac858f0345037e14a829d01be03f203cc1910bc6064436485110a4e0a7c13d81910d921afc1d380790d81064613d86c10ee6024435f818587760732067c3a70d7d01e606787ee804b0ce403a4023864a074410f4021804218b403c8655004a008c31b82590c6905d61b1842e80fb0f540cc808280430614010863100f21dec32a402180fa18d40108025032205040ba863904da007432886410c7a1d3c450417580f2195428c804705ba150c1f0864080f301e431a807d808e0094011879480f3009403d862d004201f4318863d074e05cc3228191028201e4320839d01220d6c21d864d0bae1ed432888bf0c7105ce07f8437099a18bc33c407d80f6011c11a826b00f901ee21f82f480f30eec320407784ee05ca03ac437085e1d54212405785f2155c3c440558a26147c376405387ae20ea01bc22b0a09006600c865d006e05d40324039808e1ff201bc0190942197201ac15d0489007616284b4803307ac00e8661006a00643404035803a198401a8437066d00d603a867d006e015c01c8055006a014c34e87c5029a21da03ac07b066d007600e8681042a1784048866d0fde19c200ec2150122178401b80570072015401a8053003a185403c807500ee08bc3e284030326030432c8227048a09ec13886690cca1ccc12886710a361df2117c09100ea01dc060865901460adc398417181460e0c0b84215803a0854340824b044f0a7c16287670cd1085601b80570072015401a80530c2a143c125829f0f3a149440f867508c21a8c33e407b80f201ec43b81411026108a0f5c14110ed040e242842102061d8a00ec2150cfa07ac03c8075076e00740c9421583d601e403a819302ca16aa0f5c0370072014c02a8057006a10dc3e2818500f201d4404819310ee08bc0b281410cca10ec33e823103d6092c10a8227048908c603982b0845f01e403a819302ca08ba0f5c29f03d508be0b382cf0d0907ae03c807b0ece19a416281eb0d01089e048807500ee01ec060865904f619a421d87f50cf908560488461082e178421d867d08ea19b4340881907410846219864b04cd071616883fc837f071431981be83d711d42704019855a006433841bf8826135208cc3a710da0e6c3c3889a82270e3c1ef83fa81f7177403240318dca0e7422280db0dca00c437b878f112900c637280930132011c38086850c42195401884ff0a06101c434839b0822226c2d785db01f6) (ReplayFast.packedGroup 6 0x11c3068033007a163401f809f010a1fb4043c0670d8100fe0e686da8067009415186ce805f1b6c1d3857b073602e43e68523005e1a7c375832b0066110c1d78340805f009436782b90c1a0aec23f803f0baa00f42bb83a7053607140178307032901be04b802580de1bb401280b080df026c06b8025008e021c375855900de0fc4000821d087a13d2037c5590136035c377806f021a041c070821d064609cc06540e18136035c0128528810f026c06b86ef004a011c14584d30136035c377806f010e109c02d80ca810f026c06b86ef00de021a06bc4970435026e00486ef00de026c065c1a10d81026e0128009008e18dc000406f804a0f7403580090dde011c03786e906d2026c37380cb0d8216f400040cb8db60094358806b07ca0f9c30682230c260294065840b08121e1c08b80c9012a17b40e1823c8197009435882230ef9026e36d80250d62011c201809b0d82088c282409b804a1ac4306809b0c6e1a7a04dc403008e053420e85ed107e0b4c3c381ac8013155424b800880df0f7401286b1008e01bc37780cb0d82016c02c406f8aaa1faa035c3a70db5016e0bd82ff03921d1c05b864b08650096035802500b601bc376806b0d821bbc27e809a80d701bc03384fd0dde035c37586ed008a011c30686db042e0e9c2f8806a81af016c19686e880df016c37480dd0dd601bc00e875501ad01be03786c101970b3c377406f858a032c2aa81a301e21db4012406188e60abc292405b80c2093c02d804701c201bc08f84a502ca1c9a004c54d05f61d7c004405b8dd60184127805b01c30094377406180c217bc36040618d8209b403086ef0a3202fe05f82d504ce1c7c252826081bb0b1440540d784da018437780bf05aa09d4023828104221ba205fc26d04c5026e11582e90c1a06841f383e50c2604940c5406783fe019c0bd869f02ca02fc3eb87e90d9e1bac00c820f0d62026c2a8818f05aa096c0a0874f10b102fe37680bb05ee107c31586db0dd212ec37540bb8dda1b3c10b84f280cf019c37584bd0fd207d422786ed0d9e1b9c153879d02ce1ba2033c0670d9e1f5c03086ed01632214358406782ce0064358809b0aa20b5403380730d21019e00c86b109a604743f8830b0d3e0a7c132826f0282019a04dc0190d62183425284cd099e009c004862301621a7c34888970fe20754277409780321b3a043c84504f900d613c803480db09b40e4831b01d604142f9406b85d6037202bc345045a094a00fc8b5013606ea00cc225054202ec181805710ba1bbc16b86c100da0b6416d82d5047a1e2c306801f060a083c10680870d3e0f742a884a500d6006407e8077012d006626c80470c1a10042ff80e70032141200fc2a101760c0c02b885d0dde0b54187801f07ba0fd41f983f70aa2129445b4087860a083c10680870d3d007e00f805705ae1b04181885d0dde08d42de826a803f01b402b82d70d820b6416d8225054208f43c580bb0606011c30686e7003e053c04380e1060a03f427084130a09021e306808680db0c0c02b885d0dde0b5c36082d905b60b543c58225054208f405d860d085201b41878793041e1a7c20f83dd010f01ac44680ee80d70eb4035406d910a1bb418184290f160504036801f086e1d8a036c05705ae1b0408e806b80ee1a4202bc78b028222143768225054208f405d878d06160c24420869f00da081c27f851d0852015c37384390ec5015e07082a1044a18340a3805703720a4c07a808701ae168c2d2859f018a01ac0e8832f0831015e30685b90b06015c0e8841906661b6a036c2a10616089411e80e101762104184878d0f16183414a8507025603d404381db0b6e035c2d185a50b3601ac0368153071a04a205dc2a1044a0c0c02380bb0dde211442e87e104860c2c18481e903c6164411e80bf0a0e046c08e882881771bac05d83dd056902ee37582a1044a011c15b82ab0d820b5c13b878b047a1ff43f6878d061204dc0c380850176084a155c2ab110a1bb215bc8850dda0bc415586c0856b0a8411284d3008e22143c5823d0dda090c38e86ef055a1b0416b87fd0fda1e3418485b5030e04dc0428213815e084c2d6859c855b154c262821b0557227c38d80268537105c19d4287886e0b2a077c0fd07fd038e28680e301dd09fe25e843509d909de17080f7061509a6352803c801f003c009819481bb01e406e40a1844608f43c687770f4600f404280a084bf088c2e4425986920f0c1d8407780ee019212ac3d304d109460428254849b131c124c7ab00c900d601a87e506721252122c179005509063ab80790ca507de0fb88348477124422c409d812a02740f5423181b216ca04bc0970d21049e09380c2845f129445e422781e20b34123421f8992117a10ac4bd089d009e17e8026833f10e40cf42098e721aea0ffc627043507e6252826483eb155c17b854e83e7046c08a875b005507c606280a283db0ad43ed41eb818600aa0dfc0790055008601082aa803300640df41198042006408c41e7804200642f241e5803200842f441e38032008430741d7803219fa0eac0210709074600c827e824b008400c8124837b00640108880837700640108320835b008400c889a82a300640a8419b804220320ccc019004208ea06ec01901b9065e010884a829300640a441938042006418e4131804204c20c8c0190042)) (q (ReplayFast.packedGroup 6 0x1c2448028802f005c03787e7000501be07d81070daa1b4400b84ad095e01bc35686cd0c0a011c28c88210ef60894385883f00ee045c0a7868c80df041c36a8017095a1b3436883a70c0a011c073855d09c601bc00183b907c21cfc1d983b10736043c0ce80d5064e032207dc10701f61af2082c0470209041e0238017020b002c00140fd8ed217f207dc2cf002d03d61d386cc81cf011c0738017109a10a429f80f187c2000a073c0e7008e005c2df80170cee03c2073c01701ce03c639f800281df0f1c3c140ed8f6205b201dc0eb03ae066c18583c7007503ae1998204810b0b5c04240d98fbe0dca05ac2d908f9028606c840c810b0a84023827701420d5c0d28381047a1e4404280b481d3035411840e785ba1c02071c7c9043d03861f180a4814307b405040df851e0eca06bc4370509032e28f86c0818f03cc21a86a30476074a060c43702ea03fa015c46908ce00aa05ec39307f502ee1f080e281670f4440240a78ab21c92031c4bd0aa6152c24d85530986018c05340a981260052013c027099a0922045c0a901161d8401340a98862022e0ff825c800b022c033843f000a011c13586ab06220ebc04b83a300ca1f4c10d4097815202cc12b86070ee1022e05d8005008e000c16586b50996146c2824005800a09341ba40058116025c03386ad0006001405dc0c10d5e0e9c1cd832b00e901fe21b807f00c9001635a86b70d661d6405d80250a06106c09685fd0f3608cc05e80c7069a0d2400285c70669031e281850108ae0a441da40bd874e0cc41cb81f08117140403386ad008e17f4001832d0d6a1abc0c283a70776022405e87e907ba1edc1d8835f07f6027c1a683890b22022c061819d0d6502f600186af0776019c35684f30d71025e280800307be025c35b832d0d6a0d2c05e4097812e030605d8002812f025c359800307be14041d8834b086e0b2c35a4097871e000c1ef85030a02019c35680c1083613843fa84d9025a08341bd83b1057e025a060c003081e134c1ef850108c21f042758347017b0ec405dc3bb0d5d02e61ac811507f20fdc05283b10b1606a204bc3c1012d019e45580030d6e002403386b90cd602e414386b28173000c00485d70d7101f621b807c816f146c12c40998fc6026205ac51d03cd003e00781488163139c074409d833208f2030c50f00c1026e02a82f28023004404e409984ca07ea009c0130379005600a81ac812f004c0a8408d802a065a00cc2710031022e2a9827e810f10fc063407383fa1122037c22100a901ae05b876e80cf0efc35c405d833a0ed4282840501a1015e1d5839b073a02640d6400981ae0022027c1650a1501361dd86cc807b064c1878573056606fa018c34d069207aa012c4ab0f65000e018803d0d8200943678003008e10a43fe803f82ca059a01ec06700632114001402d8062150200fc08904a1006616480f90685000e035803d004a1b3c00c86b1005a1bb400f82dd008e183436d85f10fc2090c252803f00ae1a4400186c104e201cc02e811b00de0134027835502d6021c18482a3005605e429c86e8810f0b7409e83070b4200c40db829880df09c416480f904310176185830d08020a7c15182a503c6091c015809106b20e8202bc4a5004a1b3c16e860d023a1e94186840105460a9410181e1071203f4375848f088213c201fc047003e009436782430fc200f42f886db05ba1834373803f023a1e9418682a3054a078c41d802a807f007c02380250d9e0b743f0803d0be200643588691000617ec3604003808e1d44115805d000603b201ec0250d9e007c16e80470a860094367803d05460b74023860d07ce0f941f987e1061a078405281230db500f616e80470916090a016c0250d9e007c16e8047054e12342a1401f8dde019c360801f0dda009436780470c1a0a9c292803d06c21d2a00fc6ef00de1ac400f86e7005a0b241aa829f004a1b3c023860d00ce1b0401ec22b05ae1fb414a829706160c240db808b03e500b6377802d005e1a42019c183004e02d41f685d0805f10dc0b880fa805b1f6437580250d9e011c1d6811d005e1a7c0ae824b04de024436082d70ffa03041868165005a080c0cf402f804a1b3c08e83ad0c1a1fc427782d503aa0ffc1178896803f007c01280ba803f0094367802f0d220474377801f053e0c2c16b8086803f1b6c01286cf005e1a4408e83a70dde183400f84610f4e14dc37583b90802135c18781d50619007e36d80250d9e00bc348811d074e01bc35886ef0c1a00cc00f81410f26092c04880bd114e10641998331074e011c282839d025a02341e8800d02a1007e37580250d9e00bc34886ef008e106c3d685031092019c360801f0d3e10fc16b868e803f1ec43fa8379003d00ce2a987a707d2068c24186630dd205043cb402f805e1b6c01980250d9e1bbc3068087008e08ac16b87ed06160c2414b829500ae046c04581b70b6e1e640f940338dde118401780250d9e00cc281840310921ba403386c108b6069c2ef40338dde011c282806704561b02017c02f004a1b3c01982a30dde1bb414f83b90a66154c375853708c21b6c1e683d1008e1834015819d0b06167c023860d007a10641988130807b009436780470a06100c03386c105ae1fb445a81af01bd00ce36d83a7007a20f4019403d804a0a943674033804a1b3c03780b90dde) (ReplayFast.packedGroup 6 0x1a5437280b30776044c35486f70a3e08ac208819d007a02a401d882a8057000c01c800700321b2c38086f70c42011c37284f9077606141cd83310046044c34a80930a3e0674064817d106e1cea00cc0030056001c017876d003200740af8159012209b401f87e7030a1c5201fc007058a12140a181b3044e0d941ed402f808e000400c85bd005700ac00c8437020500660178019009a001c214826d00ca05fc05f4019805e001c026801d058a00fc0178007003a0b1407c81110c4a0064040806502ae11741b280828033001c162802f01f21894088801d02b600640aa8365036500fe01f826d00ba07240368181039d0176040831501c6058a02dc06b03b1013602380010c6e00ba01fc02f00b6001a017c02f000e008c01cc047006301ec000402f805e0b3c363402f805e0b3c361402f859e1afc0658045008e208417580a30d16180407883ad008e05bc00183bb030a067406f839b012621d4062402b81e20a0a010c22b01aa02ac049808e803f01a4003400f8f52058a003c00f000e00843ec87a101e6007c01540218042003c003802f05620e9421b80ff085e133418080730a8900ae40083da8043003c003802b00421f62015c0070116001c001801f000a00c43a180470056013435e86d50d4221b41cd822302260cac01f86d30a360d5c0d280c9007200f61f180f707f900e62cc80a5015e097a015c0070006007c00280310e8603bc023800f081e14ec0c283bb072e02541cd832b007e00e436386c50226146c01e81a50a0a102c06480c3014a00ac10384ab09ba0e44046403d803e0dd201cc185012a03bc0238223007200f201fc00f003e001c24284c701b208e201ec3bb07360e5c3a180470df2044c01d832b0b8a064c22884da8073088c1cb86a10e86146c0d283570192166405784f68063001c045801f000e00c4017c00f050e001a010c7a1091e031a008c237073d003e003808b003e001c010800f019e001411182b1074a011c26380970361003e1968005000614ec017851f01de03f40238039009a1af436886a1030a21b41cd822301d620fc198809d0022030c03d81c1001e1a6a01cc0ef01fa111402380390f8e1b0c37983bb072e1414436839b022600ec19485c5032600f426f808d017204cc09a82df03dd00ee41281ba8073011c41f80390a0a088c36383bb0bee046201cc503008e03ac457883f080a00de00888a7047d00be07e80030d9a1afc36e851f000a088c19686e1008e000c282883f080a00ba010c0370042033a01bc0030a3e001c0018037003e0014031804701fa03bc01c85050212011c01d86f10d861bcc1dd81850d420e5c0d28357022621b406280c90146166443e825e8077011c2828407080a03ac4578011030900e63e3822300ee1b1201bc01f000e00c600280030c121b7c36686bf0a36088c042402f85420b5c03787fc804b0f7c070401f800e007c012803305610096003802f003e033c01280f4805f007c01882b100ea0ce4164802e8063007c067801f0043000c02f851b074e08ac02382c70db9007e00f808b000d007e003801f00421214263873d08b607dc0b340218062008400f839b073a0cac04880650bba077422a40318042007c02386df000e1afc366860900061a1c3fe88bb02ca0854370822b034a146c1ab850500de0a8c01b80d501a60344144803108ce079201bc51b076a113414e402180060eec00f86df000e000c02686bf077a0ee43d086e10c12011c34387fd0006011c11581a50a360d5c282806f053e0a8c0eb853701a216bc230829d0356112c076401f800e00841268021088a011c00180370c221b74361866f0776147c11581850a0a007c1cd873b10ea04cc0504037800e00841968047000600e401b803b0c0a1b5435e851f04560e6c3be8333082a131c1658433087e02b40b2869b068e063c105805c8077001c001804701d61d0c1cd83310076147c0ce80030a3e131c05681670f0a0d1c0b28699076a01c4068403b804a001a01bc0370d9900e60038021000601341dd80378d7e009601f80388043001c04580071156011c00180210c221b4437986dd0de21b0c1dd851b073a0d5c1cb81130cde22ec39d801f0456069403780c901860a8c052802b006212ac0d584528043000c28f8003046a008402380370e8606741dd8113004a1b4c362881b072e08ac01d8411116a0292012c3bb07360cc40898463085a08ac11986bd018a00941cb80a2806f011c36f86bf080600da010c0470daa186437086f90d8e0eec201851b030a0d5c461850501d60e6c01083310ba603340e285950f5d01be11580b50c5203a414b402d87c2145c2f88168800f00b4196800680431e7c010402d800e00b424780c080bf0e9c36f402d80be1b941d386f70dfa100c02380070006146c1dd80eb0a0a0e6c1ce8331005a1aec3c38076805b022436c83a7072e0eec28d84d3046a00b41af87bf076201bc1fd402d846a0f7c04486f70db2134c016811b01ca0714187830b0b9e077c03c402d8c42134c016811d013e01940938590805b100c200802d08de1e4c20d407785a6100c023883f0a0a08a400a839f046e0b9a00bc40308de005a037c34b0726027c2cb85d480bf000c28b80f1008e001c269805f020a1b34369804d016e0e9c1fd85f1048100a61dd83a70179005e0a5841a800f011c073855d002e))) (q (q (ReplayFast.packedGroup 5 0x26200cc013000a1aec023800104ca1294388401380022214015803900be00ec11183170086007c0018047009a00fc007840f086e0114165842f005e01cc01e81650f7604bc204847b0786006405580128087221402f803b000200e4171800f031a010a02fc885001e017c0b9801e80bf22140078047000200e403681f90fc100c617680308003000c000803700be0184017405f80be0114007405f800201ec02f40618d4200aa000c001110a019a022c43700ca03fc1d78779099a086c2a44001808e01140004049886e0d6a022c0590102003c2de88850bfa1adc3558049008a0bbc03c813a80b3003c09f8047001e018400f803700060f8402c816f0b7a018a030c00100c214bc2234061801e02140b085bd00c1021625c878480c303f444286ab0d6a2084386806104aa0912018c3eb02dd006e018801a8013002406f404b80120d5a003c0070095020e004819c8103001c06d40778012184a03ac007013501ce00385ba80e3001c3ff406f800e1fda036c0070c1501ae004874880d3001c38b4063800e19ea02fc0070be90176004818a808b0024022405b800e11b202ac0090201014e0048750809b002428240498012208a021c0090e3d00fe003861c807b001c37d403b800e1b2201cc0070dad00de00386b88063001c2af402f800e1a4a015c0070dc500a600386fe803f001c3814015800e1bd2008c0070d4d003e00f800f0d66001c014400f8056004400a83a7001d00ae00380110dfe187400a80030012011c41f83a7077606141cd811903220e2c1548872802b001c00486b90d6e0f3c3e6400f8216003c28180148023004400fc0070dc622143574011800e004400f802990f21bd2007c009008e20fc007401f80220cb41128885003b0024003842d0df50056203840500a600da008c007000a1ae435d8043000e1ae419681c6801f002443581cb0efa08a400a80110839002602a8007808e00240318007001e0074004807b0d3a056406b4007800e003c00e800901ba000c269801f0dee00ac365401f8c36145c36280cf0d861afc1f083bb0fce20f42f884b102f2173c014401d8012018c018400f8012007c00380490012007c003826d003a01ec05380b1001d007e00482ad006100663dd83c70786080425181c304d10036032805b049100260068009000d0036003801900721b94006876d012200ba006c0030032007c0068039000e0b1437281850122177406b401f801a007c01c400d800e00e400c800d0eda0244372802f830a000a015c1890df90036001801909f21b9437b802b0d521c0401c8047000e0eec0c280eb0736008c19886950166024c00687ad0d96) (ReplayFast.packedGroup 4 0x540438011000600fc0ff80270066107c017802b007a22ac03783bb030a024c00b814500ad0026002801f001210dc005803b00c608ac027842e80170124004c005003e003c00180050012007c0238013001a002c01c400d800209b40064013802a00a401e807100ea0a04146804c801f0b3c01d40098012001400f8047001e00e445480fe801f000400280090056134c00f803f008e01f401780030062006401d80630456004c010804b00a601dc007401980020f5403f84c08013001401584d3003e000c00a8047074e0f841dd802d0e7e100c004804c802708ac174807700aa0172002c003000a10dc00c4005808600140358013008211d40344005800a10dc01b401981fe10bc02c8362800b0014045800300be006400184c702ce205c0fb881080bf000c21f82cb00310016001800500b3118440b400580b20ac428480030086011c002808080b30004021802304f6003402c81c7000622c41e286090dca05dc3704059800210dc44985d90845010e21d832d008600de07f842f06c6118401b4043838e00de40b8002806700cc0004019838e205a009c63f0c8d003e05281a5019100161df80ba8003004c00786970026001435d80590d6e00043568037008e0824388865b0a7a2162007c0130002001400786bb006e00641d4882d094a)) (q (ReplayFast.packedGroup 2 0xd40be801106c60d2c417846106ee04e2003c005002a0034004800b007608ac007800700360072003c001000a011c011802f007608ac00a8003007e01340418071080a131c21980ad02ca07dc1a387950e76116c05582e5000e0d9c0908051005600940da8138801f10fc165801c801b22ac004400b8002) (ReplayFast.packedGroup 1 0x400380090006001401f8047050e011421b80ff02e622ac01e802f005610bc252803b00520594115804b034a0084064805b0e76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366449 : (runProg 6 (evenMask 217) (s2366449,get4 s2366449 0) p2366449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h48 h52 h58 h60 h64 h100 h105 h107 h112 h113 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2366449 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1158,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3909⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1424 u124 124),Z2771,Z4011⟩,⟨(R u7 Z704 7),(R Z1586 u93 93),(R u57 Z2925 57),Z4164⟩,⟨(R u115 Z942 115),(R u71 Z1994 71),Z3378,(R u115 Z942 115)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1213,(R (R Z2588 u113 113) u122 122),Z3937⟩,⟨Z443,(R u29 Z1482 29),Z2804,Z4041⟩,⟨Z771,Z1637,Z3158,Z771⟩,⟨Z1001,(R (R Z2143 u58 58) u170 170),Z3443,Z1001⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R Z1295 u28 28) u58 58) u154 154),(R u100 Z2685 100),(R Z3961 u109 109)⟩,⟨(R (R Z553 u28 28) u140 140),Z1518,(R u115 Z2839 115),(R Z4068 u109 109)⟩,⟨Z845,(R u100 (R Z1849 u99 99) 100),(R (R Z3233 u64 64) u191 191),Z845⟩,⟨(R u6 Z1071 6),(R u48 Z2333 48),Z3550,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1365,Z2753,Z3983⟩,⟨(R u6 Z644 6),Z1540,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4119 u106 106)⟩,⟨Z892,(R u6 Z1925 6),Z3317,Z892⟩,⟨(R u7 Z1120 7),(R u48 Z2385 48),Z3825,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1174,(R u57 Z2505 57),(R Z3917 u106 106)⟩,⟨(R u1 Z376 1),(R u29 Z1436 29),Z2786,Z4016⟩,⟨(R u71 Z729 71),(R (R (R Z1609 u28 28) u64 64) u160 160),(R u60 (R u57 Z3003 57) 60),(R u71 Z729 71)⟩,⟨Z957,Z2011,Z3385,Z957⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1226 57),(R u115 Z2627 115),Z3942⟩,⟨Z474,(R u29 Z1486 29),Z2809,Z4047⟩,⟨(R u1 Z795 1),(R u1 Z1650 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z795 1)⟩,⟨(R u29 Z1013 29),(R u48 Z2236 48),Z3470,(R u29 Z1013 29)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1319 u89 89) u122 122),Z2712,Z3969⟩,⟨Z575,Z1523,(R u115 Z2844 115),Z4075⟩,⟨Z856,Z1860,(R (R Z3258 u123 123) u125 125),Z856⟩,⟨(R Z1079 u150 150),Z2337,Z3661,(R Z1079 u150 150)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1373 u123 123),Z2757,Z3989⟩,⟨(R u70 Z670 70),(R u29 Z1547 29),Z2898,(R Z4135 u109 109)⟩,⟨Z900,(R u70 Z1944 70),Z3321,Z900⟩,⟨(R u7 Z1127 7),Z2396,Z3896,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1184,Z2547,Z3925⟩,⟨Z421,(R u29 Z1445 29),Z2791,(R Z4023 u109 109)⟩,⟨Z739,Z1614,(R u57 Z3111 57),Z739⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u48 Z2025 48),Z3412,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z164 u36 36),(R u57 (R u29 Z1234 29) 57),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3947⟩,⟨Z506,(R u29 Z1491 29),Z2820,(R Z4054 u109 109)⟩,⟨(R u1 Z804 1),Z1701,(R (R Z3206 u122 122) u125 125),(R u1 Z804 1)⟩,⟨Z1043,(R (R Z2297 u41 41) u173 173),Z3501,Z1043⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1333,(R Z2722 u181 181),Z3975⟩,⟨(R u29 Z590 29),(R Z1531 u93 93),Z2856,Z4095⟩,⟨Z866,Z1881,(R (R Z3263 u123 123) u125 125),Z866⟩,⟨(R u70 Z1099 70),(R u48 Z2342 48),Z3690,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1404,Z2761,(R Z3997 u109 109)⟩,⟨(R u70 Z677 70),Z1553,Z2908,Z4148⟩,⟨Z925,(R u70 Z1950 70),Z3328,Z925⟩,⟨(R u71 Z1142 71),(R (R Z2432 u109 109) u112 112),Z3901,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1200,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨Z434,(R (R u29 Z1452 29) u157 157),Z2796,Z4033⟩,⟨(R u48 Z752 48),Z1631,(R u57 (R u29 Z3118 29) 57),(R u48 Z752 48)⟩,⟨Z990,Z2135,Z3424,Z990⟩⟩,⟨⟨(R u6 Z257 6),Z1286,(R u115 Z2677 115),Z3953⟩,⟨Z527,Z1496,(R u115 Z2833 115),Z4061⟩,⟨(R u65 Z821 65),(R u100 Z1731 100),(R Z3210 u122 122),(R u65 Z821 65)⟩,⟨(R u6 Z1063 6),Z2329,Z3524,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 Z293 7),(R Z1348 u155 155),(R (R Z2747 u113 113) u125 125),Z3979⟩,⟨(R (R (R (R Z631 u69 69) u73 73) u93 93) u109 109),(R u29 Z1536 29),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4101⟩,⟨Z880,(R u6 Z1918 6),Z3305,Z880⟩,⟨Z1110,Z2348,Z3773,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1412,Z2766,Z4005⟩,⟨(R u7 Z694 7),Z1569,(R u57 Z2919 57),Z4158⟩,⟨(R u115 Z931 115),(R u7 Z1968 7),Z3372,(R u115 Z931 115)⟩,⟨(R u71 Z1152 71),(R u48 Z2450 48),Z3905,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1163,(R u57 Z2493 57),Z3910⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1426 u124 124),Z2781,Z4012⟩,⟨(R u7 Z706 7),Z1587,(R u57 Z2927 57),Z4167⟩,⟨Z945,(R u71 Z2000 71),Z3380,Z945⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1220 57),(R (R Z2589 u113 113) u122 122),Z3938⟩,⟨Z459,(R u29 Z1483 29),Z2805,Z4043⟩,⟨Z777,Z1638,(R (R (R Z3179 u58 58) u64 64) u190 190),Z777⟩,⟨Z1002,(R (R u107 (R Z2221 u99 99) 107) u123 123),Z3445,Z1002⟩⟩,⟨⟨(R u70 Z272 70),Z1312,(R u100 Z2692 100),(R Z3962 u109 109)⟩,⟨Z554,Z1519,Z2840,Z4070⟩,⟨Z847,(R u100 (R Z1850 u99 99) 100),(R (R Z3234 u64 64) u191 191),Z847⟩,⟨(R u6 Z1074 6),Z2334,Z3613,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1370 u89 89) u123 123),Z2754,Z3984⟩,⟨(R u6 Z647 6),Z1541,Z2890,(R Z4121 u106 106)⟩,⟨Z894,(R u70 Z1938 70),Z3318,Z894⟩,⟨(R u7 Z1122 7),(R u48 Z2386 48),Z3854,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1176,(R u57 Z2506 57),(R Z3918 u106 106)⟩,⟨(R u1 Z379 1),(R u29 Z1437 29),Z2787,Z4017⟩,⟨(R u71 Z730 71),(R (R (R Z1610 u28 28) u64 64) u160 160),(R u57 Z3012 57),(R u71 Z730 71)⟩,⟨Z963,(R u48 Z2013 48),Z3386,Z963⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 (R u29 Z1229 29) 57),(R (R u115 (R (R Z2641 u99 99) u113 113) 115) u123 123),Z3944⟩,⟨Z477,(R u29 Z1487 29),Z2810,Z4048⟩,⟨(R u1 Z798 1),Z1693,Z3198,(R u1 Z798 1)⟩,⟨(R u29 Z1019 29),(R u60 Z2239 60),Z3472,(R u29 Z1019 29)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1320 u89 89) u122 122),Z2713,Z3970⟩,⟨Z576,Z1525,(R u115 Z2845 115),Z4076⟩,⟨Z858,Z1866,(R (R Z3259 u123 123) u125 125),Z858⟩,⟨(R u70 Z1089 70),Z2339,Z3663,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1374 u89 89) u123 123),Z2758,Z3990⟩,⟨(R u70 Z673 70),(R u29 Z1549 29),Z2901,(R Z4136 u109 109)⟩,⟨Z903,(R u70 Z1946 70),Z3323,Z903⟩,⟨(R u7 Z1129 7),Z2398,Z3897,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1186,Z2548,Z3926⟩,⟨Z425,(R (R u29 Z1449 29) u157 157),Z2792,Z4030⟩,⟨(R u48 Z743 48),Z1620,(R u57 (R u29 Z3112 29) 57),(R u48 Z743 48)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R Z2034 u36 36),Z3415,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u100 Z187 100),(R u57 (R u29 Z1235 29) 57),(R (R u115 (R (R Z2646 u99 99) u113 113) 115) u123 123),Z3948⟩,⟨(R u107 Z507 107),Z1492,Z2821,Z4056⟩,⟨(R u1 Z808 1),Z1710,(R (R Z3207 u122 122) u125 125),(R u1 Z808 1)⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R Z2299 u41 41) u173 173),Z3505,(R (R Z1051 u69 69) u93 93)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1344 u28 28) u155 155),(R Z2723 u181 181),Z3976⟩,⟨(R u29 Z596 29),(R Z1532 u93 93),Z2859,Z4097⟩,⟨Z868,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3292,Z868⟩,⟨(R u70 Z1100 70),(R u48 Z2343 48),Z3691,(R u70 Z1100 70)⟩⟩,⟨⟨Z315,Z1406,Z2762,(R Z3998 u109 109)⟩,⟨(R u70 Z679 70),Z1565,Z2909,Z4149⟩,⟨Z926,(R u70 Z1951 70),Z3351,Z926⟩,⟨(R u71 Z1144 71),(R u48 Z2439 48),Z3902,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1204,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨Z437,(R (R u29 Z1453 29) u157 157),Z2797,Z4035⟩,⟨(R u48 Z755 48),Z1634,(R u57 Z3122 57),(R u48 Z755 48)⟩,⟨Z998,(R (R (R Z2138 u41 41) u58 58) u170 170),Z3425,Z998⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1291 u28 28) u58 58) u154 154),(R u115 (R u100 Z2679 100) 115),Z3954⟩,⟨Z528,Z1497,Z2834,Z4062⟩,⟨(R u65 Z824 65),(R (R Z1744 u97 97) u106 106),Z3211,(R u65 Z824 65)⟩,⟨(R u6 Z1065 6),(R u48 Z2330 48),Z3545,(R u6 Z1065 6)⟩⟩,⟨⟨(R u7 Z294 7),Z1353,(R (R Z2748 u113 113) u125 125),Z3980⟩,⟨Z633,(R u29 Z1537 29),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z4114 u106 106) u109 109)⟩,⟨Z882,(R u6 Z1921 6),(R (R Z3311 u112 112) u124 124),Z882⟩,⟨(R u7 Z1113 7),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3820,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1413,Z2767,Z4006⟩,⟨(R u7 Z695 7),Z1570,(R u57 Z2920 57),Z4160⟩,⟨(R u115 Z933 115),(R u7 Z1974 7),Z3373,(R u115 Z933 115)⟩,⟨(R u71 Z1153 71),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3906,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1168,(R u57 Z2496 57),Z3913⟩,⟨(R u1 Z370 1),(R Z1427 u124 124),Z2784,Z4013⟩,⟨(R u71 Z717 71),Z1595,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185),(R u71 Z717 71)⟩,⟨Z951,(R u71 Z2004 71),Z3382,Z951⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u29 Z1223 29) 57),(R (R Z2591 u113 113) u122 122),Z3940⟩,⟨(R (R Z469 u73 73) u106 106),(R u29 Z1484 29),Z2806,Z4044⟩,⟨(R Z787 u112 112),Z1639,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z787 u112 112)⟩,⟨Z1003,Z2223,Z3446,Z1003⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1317 u89 89) u122 122),Z2700,Z3965⟩,⟨Z555,Z1520,Z2841,Z4072⟩,⟨Z849,(R u100 Z1851 100),Z3245,Z849⟩,⟨(R u6 Z1076 6),Z2335,Z3635,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1371 u89 89) u123 123),Z2755,Z3985⟩,⟨(R u6 Z650 6),(R u29 Z1545 29),Z2894,(R Z4122 u106 106)⟩,⟨Z898,(R u70 Z1940 70),Z3319,Z898⟩,⟨(R u7 Z1124 7),(R u48 Z2390 48),Z3866,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨Z35,Z1178,(R Z2511 u51 51),(R Z3921 u109 109)⟩,⟨(R u1 Z382 1),(R u29 Z1439 29),Z2788,Z4019⟩,⟨(R u71 Z732 71),(R (R (R Z1612 u28 28) u64 64) u160 160),(R u57 Z3106 57),(R u71 Z732 71)⟩,⟨(R (R Z972 u28 28) u148 148),Z2014,Z3388,(R (R Z972 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u57 Z1231 57),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3945⟩,⟨Z480,(R u29 Z1488 29),Z2814,Z4050⟩,⟨(R u1 Z800 1),Z1698,Z3204,(R u1 Z800 1)⟩,⟨(R u29 Z1022 29),(R u60 (R u48 Z2242 48) 60),Z3491,(R u29 Z1022 29)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1321 u122 122),Z2719,Z3971⟩,⟨Z578,Z1526,(R u115 Z2849 115),(R Z4091 u106 106)⟩,⟨Z860,Z1869,(R (R Z3260 u123 123) u125 125),Z860⟩,⟨(R u70 Z1093 70),(R u48 Z2340 48),Z3666,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1402,Z2759,(R Z3993 u106 106)⟩,⟨(R u70 Z674 70),(R u29 Z1550 29),Z2906,(R Z4138 u109 109)⟩,⟨(R Z921 u51 51),(R u70 Z1947 70),Z3325,(R Z921 u51 51)⟩,⟨(R u7 Z1130 7),(R u107 Z2425 107),Z3898,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1187,Z2551,Z3929⟩,⟨Z431,(R (R u29 Z1450 29) u157 157),Z2793,Z4031⟩,⟨(R u48 Z749 48),Z1624,(R u57 Z3116 57),(R u48 Z749 48)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u100 Z2038 100),Z3417,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z255 6),Z1269,(R u115 Z2674 115),Z3949⟩,⟨(R u107 Z510 107),Z1493,(R Z2829 u51 51),Z4058⟩,⟨(R u1 Z811 1),(R Z1715 u36 36),(R Z3208 u125 125),(R u1 Z811 1)⟩,⟨Z1057,(R (R Z2301 u41 41) u173 173),Z3517,Z1057⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1345 u28 28) u155 155),(R Z2724 u181 181),Z3977⟩,⟨(R u29 Z599 29),Z1534,Z2862,Z4098⟩,⟨Z873,Z1905,Z3294,Z873⟩,⟨(R u70 Z1102 70),(R u48 Z2345 48),Z3696,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1407,Z2764,Z4001⟩,⟨(R u7 Z688 7),Z1566,Z2910,Z4151⟩,⟨(R u115 Z928 115),(R u7 Z1962 7),Z3352,(R u115 Z928 115)⟩,⟨(R u71 Z1146 71),(R u48 Z2442 48),Z3903,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1207,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3935⟩,⟨Z440,(R (R u29 Z1454 29) u157 157),Z2802,(R Z4037 u106 106)⟩,⟨(R u48 Z758 48),Z1635,(R u57 (R u29 Z3123 29) 57),(R u48 Z758 48)⟩,⟨Z999,(R (R (R Z2140 u41 41) u58 58) u170 170),Z3427,Z999⟩⟩,⟨⟨(R u6 Z263 6),(R (R (R Z1292 u28 28) u58 58) u154 154),(R u115 Z2680 115),(R Z3957 u106 106)⟩,⟨(R (R Z550 u28 28) u140 140),Z1499,(R u115 Z2837 115),Z4064⟩,⟨(R u65 Z830 65),(R u100 (R Z1847 u99 99) 100),Z3231,(R u65 Z830 65)⟩,⟨(R u6 Z1067 6),(R u48 Z2331 48),Z3546,(R u6 Z1067 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1354,(R (R Z2751 u113 113) u125 125),Z3981⟩,⟨(R u6 Z635 6),(R u29 Z1538 29),(R (R Z2883 u64 64) u184 184),(R Z4116 u106 106)⟩,⟨Z886,(R u6 Z1923 6),(R (R Z3315 u112 112) u124 124),Z886⟩,⟨(R u7 Z1116 7),Z2382,Z3823,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1415,Z2768,Z4007⟩,⟨(R u7 Z697 7),Z1578,(R u57 Z2922 57),Z4161⟩,⟨(R u115 Z937 115),(R u7 Z1978 7),Z3375,(R u115 Z937 115)⟩,⟨(R u71 Z1155 71),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3907,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1172,(R u57 Z2497 57),Z3914⟩,⟨(R u1 Z373 1),(R u29 Z1431 29),Z2785,Z4014⟩,⟨(R u71 Z721 71),Z1601,(R u60 (R u57 Z3000 57) 60),(R u71 Z721 71)⟩,⟨Z952,(R Z2005 u99 99),Z3384,Z952⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1225 57),(R (R Z2592 u113 113) u122 122),Z3941⟩,⟨(R (R Z472 u73 73) u106 106),(R u29 Z1485 29),Z2808,Z4046⟩,⟨Z792,(R u1 Z1647 1),(R (R (R Z3181 u58 58) u64 64) u190 190),Z792⟩,⟨Z1004,(R u60 (R u48 Z2235 48) 60),Z3469,Z1004⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1318 u89 89) u122 122),Z2703,Z3966⟩,⟨Z574,Z1522,(R u115 Z2843 115),Z4073⟩,⟨Z854,Z1852,Z3246,Z854⟩,⟨(R u6 Z1077 6),Z2336,Z3641,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1372 u89 89) u123 123),Z2756,Z3986⟩,⟨(R u6 Z651 6),(R u29 Z1546 29),Z2896,(R Z4133 u109 109)⟩,⟨Z899,(R u70 Z1941 70),Z3320,Z899⟩,⟨(R u7 Z1126 7),(R u48 Z2392 48),Z3868,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1181,Z2541,(R Z3922 u109 109)⟩,⟨(R (R Z391 u41 41) u137 137),(R u29 Z1440 29),Z2790,(R Z4021 u106 106)⟩,⟨Z735,(R (R (R Z1613 u28 28) u64 64) u160 160),(R u57 Z3110 57),Z735⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u48 Z2019 48),Z3390,(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1232 57),(R (R u115 (R (R Z2644 u99 99) u113 113) 115) u123 123),Z3946⟩,⟨(R Z496 u43 43),(R u29 Z1490 29),Z2815,(R Z4052 u106 106)⟩,⟨(R u1 Z802 1),Z1699,(R (R Z3205 u122 122) u125 125),(R u1 Z802 1)⟩,⟨(R Z1027 u5 5),(R u107 (R u100 Z2258 100) 107),Z3500,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),Z1322,(R Z2721 u181 181),Z3972⟩,⟨Z579,(R Z1528 u93 93),(R u115 Z2850 115),(R Z4093 u109 109)⟩,⟨Z863,(R Z1875 u5 5),(R Z3262 u123 123),Z863⟩,⟨(R u70 Z1095 70),(R u48 Z2341 48),Z3689,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1403,Z2760,(R Z3994 u106 106)⟩,⟨(R u70 Z676 70),Z1552,Z2907,(R Z4139 u109 109)⟩,⟨(R Z924 u51 51),(R u70 Z1949 70),Z3327,(R Z924 u51 51)⟩,⟨(R Z1132 u151 151),(R u107 Z2427 107),Z3900,(R Z1132 u151 151)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1194,Z2560,Z3930⟩,⟨Z433,(R (R u29 Z1451 29) u157 157),Z2794,Z4032⟩,⟨Z751,Z1626,(R u57 Z3117 57),Z751⟩,⟨Z978,(R u100 Z2043 100),Z3420,Z978⟩⟩,⟨⟨(R u6 Z256 6),Z1277,(R u115 (R u100 Z2676 100) 115),Z3950⟩,⟨(R u107 Z519 107),Z1494,(R Z2832 u51 51),Z4059⟩,⟨(R Z814 u145 145),(R Z1716 u36 36),(R (R Z3209 u122 122) u125 125),(R Z814 u145 145)⟩,⟨(R u6 Z1060 6),(R (R Z2302 u41 41) u173 173),Z3522,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1346 u28 28) u155 155),(R Z2725 u181 181),Z3978⟩,⟨(R Z602 u5 5),(R u29 Z1535 29),Z2875,Z4100⟩,⟨Z876,(R u6 Z1912 6),Z3299,Z876⟩,⟨(R u70 Z1103 70),Z2346,Z3756,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1409,Z2765,Z4002⟩,⟨(R u7 Z691 7),Z1567,Z2911,Z4152⟩,⟨Z929,(R u7 Z1967 7),Z3353,Z929⟩,⟨(R u71 Z1148 71),(R u48 Z2444 48),Z3904,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨Z88,Z1212,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3936⟩,⟨Z442,Z1481,Z2803,(R Z4039 u109 109)⟩,⟨Z760,Z1636,(R u57 (R u29 Z3124 29) 57),Z760⟩,⟨Z1000,(R (R (R Z2141 u41 41) u58 58) u170 170),Z3441,Z1000⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1293 u28 28) u58 58) u154 154),(R u115 (R u100 Z2683 100) 115),(R Z3958 u106 106)⟩,⟨(R (R Z551 u28 28) u140 140),Z1500,(R u115 Z2838 115),(R Z4066 u106 106)⟩,⟨(R (R Z840 u89 89) u113 113),(R u100 (R Z1848 u99 99) 100),(R (R Z3232 u64 64) u191 191),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1069 6),(R u48 Z2332 48),Z3548,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z301 71),Z1356,(R (R Z2752 u113 113) u125 125),Z3982⟩,⟨(R u6 Z641 6),Z1539,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4118 u106 106)⟩,⟨Z889,(R u6 Z1924 6),(R (R Z3316 u112 112) u124 124),Z889⟩,⟨(R u7 Z1118 7),(R u48 Z2384 48),Z3824,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1418,Z2770,Z4008⟩,⟨(R u7 Z701 7),Z1579,(R u57 Z2923 57),Z4163⟩,⟨(R u115 Z939 115),(R u71 Z1993 71),Z3376,(R u115 Z939 115)⟩,⟨(R u71 Z1156 71),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3908,(R u71 Z1156 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2366449 ok2366449)
