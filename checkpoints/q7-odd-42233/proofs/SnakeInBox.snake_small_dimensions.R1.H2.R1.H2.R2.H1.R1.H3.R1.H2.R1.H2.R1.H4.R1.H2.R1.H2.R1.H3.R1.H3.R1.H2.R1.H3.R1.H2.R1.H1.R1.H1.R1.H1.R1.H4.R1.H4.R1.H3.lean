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
private def s2365967 : Store4 := (node (node (node (node (node (lf 286727) (lf 1450033) (lf 68725718605901) (lf 12885426181)) (node (lf 1450129) (lf 8254890027) (lf 59930565189677) (lf 16912621692)) (node (lf 2214830107) (lf 35738289143840) (lf 8523833435) (lf 16912449642)) (node (lf 30239321546787) (lf 16040714443) (lf 3211543) (lf 30239321546787))) (node (node (lf 1105927) (lf 8855234388183685070992) (lf 1135028616360984732) (lf 1187847)) (node (lf 46730922074131) (lf 8389107765) (lf 69826572574827) (lf 105564391079976)) (node (lf 2214846491) (lf 9445602263833815416992) (lf 2089087) (lf 2214846491)) (node (lf 26391030841352) (lf 6107586579) (lf 3195179) (lf 26391030841352))) (node (node (lf 9887797121271134814212) (lf 32988905898004) (lf 6376104017) (lf 14630838362)) (node (lf 30238247673875) (lf 139100905971869) (lf 1974385) (lf 139650057355316)) (node (lf 1318945) (lf 58829979623499) (lf 141304291885296) (lf 1318945)) (node (lf 4094009387) (lf 1818840) (lf 3342667) (lf 4094009387))) (node (node (lf 385055) (lf 104465954168982) (lf 1974505) (lf 12080783412)) (node (lf 396330512580509704) (lf 8523341855) (lf 9445818463007429755056) (lf 119860995244116)) (node (lf 2886000675) (lf 15906480331) (lf 3195149) (lf 2886000675)) (node (lf 3288719399) (lf 4501428942933745877066) (lf 3187075) (lf 3288719399)))) (node (node (node (lf 1204357) (lf 35737416605737) (lf 6241820701) (lf 14630469637)) (node (lf 1812111379) (lf 549473243426603050) (lf 62129722662989) (lf 98966247473176)) (node (lf 4093878293) (lf 141300197744829) (lf 1007707) (lf 139654889193596)) (node (lf 10846928735012479320070) (lf 5436465229) (lf 3195163) (lf 10846928735012479320070))) (node (node (lf 1122439) (lf 3557187619) (lf 6376087583) (lf 10201653272)) (node (lf 46731190542357) (lf 35738221977629) (lf 69826572574767) (lf 11275157544)) (node (lf 6375596059) (lf 46734412128323) (lf 572024230804963390) (lf 6375596059)) (node (lf 6789194545579406164104) (lf 51132995624981) (lf 3211569) (lf 6789194545579406164104))) (node (node (lf 1286277) (lf 101167217803412) (lf 6241787937) (lf 1106026)) (node (lf 10268893331) (lf 4362592311) (lf 62129789829168) (lf 12214632502)) (node (lf 35736342732825) (lf 120410416455883) (lf 3187075) (lf 35736342732825)) (node (lf 4094009381) (lf 1818774) (lf 3342673) (lf 4094009381))) (node (node (lf 1433735) (lf 106115288719541) (lf 61030211084331) (lf 12886089792)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 1007699) (lf 138552693194836)) (node (lf 55528088969251) (lf 14832738501) (lf 3326221) (lf 55528088969251)) (node (lf 4228243499) (lf 122060556427466) (lf 1106053) (lf 4228243499)))) (node (node (node (lf 73733) (lf 91880723694654925561987088) (lf 105181121517887267174711324) (lf 868357)) (node (lf 3422740499) (lf 549473242755448858) (lf 68726792429645) (lf 119856968712216)) (node (lf 12684861595) (lf 141300197744801) (lf 68727664771132) (lf 12684861595)) (node (lf 12282355879) (lf 12396716465226540220432) (lf 3211553) (lf 12282355879))) (node (node (lf 9740061023700435124228) (lf 3691405331) (lf 14967070927) (lf 12080701492)) (node (lf 83418980732527781374738436) (lf 68723570810909) (lf 13503584177088541343790) (lf 100067638165556)) (node (lf 12819112095) (lf 11953868503918561476612) (lf 140754603065534) (lf 12819112095)) (node (lf 8560118009301034107016) (lf 414379549934632980) (lf 3178813) (lf 8560118009301034107016))) (node (node (lf 1679517) (lf 34638307680295) (lf 51682952740896) (lf 16912539772)) (node (lf 12282159251) (lf 35738356211743) (lf 132507192107185) (lf 139650191573046)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 3260675) (lf 87045020344130017658339344)) (node (lf 11611234469) (lf 5973385241) (lf 3211615) (lf 11611234469))) (node (node (lf 927837191354318982) (lf 106115288719513) (lf 549498535348355114) (lf 14630920282)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 1040503) (lf 131956025983066)) (node (lf 55528894308389) (lf 6376005711) (lf 3260687) (lf 55528894308389)) (node (lf 7449600047) (lf 1810525) (lf 10200743941) (lf 7449600047)))) (node (node (node (lf 1122437) (lf 132504104607919) (lf 139103053717709) (lf 16912449541)) (node (lf 10403111059) (lf 4362575901) (lf 139104396091565) (lf 138548666662936)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 140754468831420) (lf 14832378013)) (node (lf 26940786647049) (lf 6107603027) (lf 3211559) (lf 26940786647049))) (node (node (lf 368657) (lf 29140480991253) (lf 17114587343) (lf 12886007872)) (node (lf 117110136348821) (lf 139101174472885) (lf 140203907735759) (lf 12080414772)) (node (lf 14966579355) (lf 127557309071496) (lf 141304359002353) (lf 14966579355)) (node (lf 10994736874783114616866) (lf 120960776315076) (lf 3227973) (lf 10994736874783114616866))) (node (node (lf 385041) (lf 4353710854812276670486) (lf 6778552356) (lf 10201735192)) (node (lf 18143619768341) (lf 4228309039) (lf 9445818464107210014896) (lf 12885770304)) (node (lf 864779649745617040) (lf 7315497029) (lf 3178761) (lf 864779649745617040)) (node (lf 15906218149) (lf 1777817) (lf 3285391) (lf 15906218149))) (node (node (lf 401425) (lf 106115288604825) (lf 62129722712141) (lf 1187946)) (node (lf 10404368998033204142098) (lf 1581121) (lf 8389615723) (lf 16107044964)) (node (lf 99517413531813) (lf 7449862223) (lf 3227925) (lf 99517413531813)) (node (lf 12819226791) (lf 6241869853) (lf 12080021509) (lf 12819226791))))) (node (node (node (node (lf 286739) (lf 35737416622121) (lf 68725718605853) (lf 12885991488)) (node (lf 1712273) (lf 4228276267) (lf 68726792478797) (lf 17046683665)) (node (lf 2214830101) (lf 35738289045536) (lf 1040507) (lf 17046683754)) (node (lf 30239724216359) (lf 16040845519) (lf 3227927) (lf 30239724216359))) (node (node (lf 73735) (lf 8855301943827497320592) (lf 1826911) (lf 1105937)) (node (lf 46731190509587) (lf 8389107757) (lf 62129856929871) (lf 116559507521576)) (node (lf 2214846487) (lf 5033730115) (lf 69826438225983) (lf 2214846487)) (node (lf 26391030824968) (lf 12470404363979179180050) (lf 3260715) (lf 26391030824968))) (node (node (lf 1286289) (lf 103916265447573) (lf 6376103969) (lf 819207)) (node (lf 30238650343447) (lf 864795044384964764) (lf 62129856946257) (lf 105565330604086)) (node (lf 2214846493) (lf 58829979639883) (lf 141304291885248) (lf 2214846493)) (node (lf 7315234859) (lf 14899937430) (lf 3178833) (lf 7315234859))) (node (node (lf 9961593105864873607174) (lf 101167352037526) (lf 16175145129) (lf 12214255633)) (node (lf 396334361072549896) (lf 69823216672815) (lf 1007735) (lf 14227898452)) (node (lf 225203073663139875) (lf 14027432133) (lf 3244301) (lf 225203073663139875)) (node (lf 4228259887) (lf 4501428942933745877018) (lf 3219847) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 62125695672361) (lf 8389369933) (lf 14630821978)) (node (lf 3422724115) (lf 549473243426603034) (lf 62129722662957) (lf 100065759117336)) (node (lf 6241361941) (lf 106115691389105) (lf 2072701) (lf 6241361941)) (node (lf 100617059377319) (lf 62127843434573) (lf 3244315) (lf 100617059377319))) (node (node (lf 1237127) (lf 3557187603) (lf 8523604047) (lf 11274616839)) (node (lf 46732801155093) (lf 68723839311925) (lf 69826438324303) (lf 131952670539816)) (node (lf 6375596055) (lf 55530505150531) (lf 141304358756543) (lf 6375596055)) (node (lf 8560118009301034123428) (lf 46734814781461) (lf 3244337) (lf 8560118009301034123428))) (node (node (lf 1417349) (lf 103366241058964) (lf 51683221241936) (lf 16107044871)) (node (lf 100615985504407) (lf 4362592303) (lf 508967238280806448) (lf 12214681654)) (node (lf 2214830105) (lf 13826097355) (lf 3195139) (lf 2214830105)) (node (lf 7315234853) (lf 1777753) (lf 3162451) (lf 7315234853))) (node (node (lf 1695879) (lf 101717107974313) (lf 549499634927362122) (lf 14227767313)) (node (lf 7969714099905612644488) (lf 140200686117047) (lf 1007667) (lf 139652204838996)) (node (lf 55528894275619) (lf 15906480325) (lf 3162383) (lf 55528894275619)) (node (lf 7449468971) (lf 122060556427418) (lf 1187845) (lf 7449468971)))) (node (node (node (lf 172037) (lf 91882494582086001678942224) (lf 139103053766869) (lf 1089642)) (node (lf 5570224147) (lf 1548349) (lf 68726792429613) (lf 10201366552)) (node (lf 14832345243) (lf 141300197728441) (lf 563017030879117372) (lf 14832345243)) (node (lf 1384489) (lf 16174948559) (lf 3277089) (lf 1384489))) (node (node (lf 11342651529) (lf 417827) (lf 17114587355) (lf 12214255623)) (node (lf 99516339626131) (lf 95509714830349899516968988) (lf 17114734831) (lf 105565196386356)) (node (lf 14966595743) (lf 14295867589) (lf 140754602934462) (lf 14966595743)) (node (lf 7181017131) (lf 396363501956268052) (lf 3309885) (lf 7181017131))) (node (node (lf 1679533) (lf 531458844581576742) (lf 50583441113120) (lf 17046683655)) (node (lf 12282224791) (lf 69823350956087) (lf 132507057856689) (lf 116561118134336)) (node (lf 106113677893785) (lf 6241787981) (lf 3293443) (lf 106113677893785)) (node (lf 11879686309) (lf 729113) (lf 3318163) (lf 11879686309))) (node (node (lf 1187857) (lf 101717107875993) (lf 1941613) (lf 819217)) (node (lf 1269787) (lf 140200551833759) (lf 974903) (lf 138553095848026)) (node (lf 55528894341157) (lf 7449747535) (lf 3293455) (lf 55528894341157)) (node (lf 4058562945784431853606) (lf 6241869909) (lf 10201636888) (lf 4058562945784431853606)))) (node (node (node (lf 1220741) (lf 106114751766697) (lf 139103053717661) (lf 16912523388)) (node (lf 84672462880915) (lf 8389140541) (lf 131957301805228) (lf 139648178307096)) (node (lf 12684861589) (lf 9445602264933595545776) (lf 140754468700348) (lf 12684861589)) (node (lf 216195324652584968) (lf 5704933443) (lf 3227943) (lf 216195324652584968))) (node (node (lf 630801) (lf 32988906012708) (lf 17114587295) (lf 14227767303)) (node (lf 6641530511650192507012) (lf 139101174472877) (lf 140203907735727) (lf 12080463924)) (node (lf 12819095703) (lf 127557845942408) (lf 141304359002305) (lf 12819095703)) (node (lf 1417261) (lf 120960776315028) (lf 3342661) (lf 1417261))) (node (node (lf 647185) (lf 105015777091751) (lf 59380406452260) (lf 11274616849)) (node (lf 18143619751945) (lf 4228309023) (lf 8892402629997261095088) (lf 131954281152576)) (node (lf 2617548835) (lf 7315628109) (lf 3211529) (lf 2617548835)) (node (lf 15906349229) (lf 14564368537) (lf 3309935) (lf 15906349229))) (node (node (lf 663569) (lf 864792845495992472) (lf 62129722712109) (lf 16107044881)) (node (lf 86871888846994) (lf 35738356162593) (lf 8389615707) (lf 16912449636)) (node (lf 94569275629700) (lf 14027448523) (lf 3277077) (lf 94569275629700)) (node (lf 16040452263) (lf 51133398294605) (lf 12080685108) (lf 16040452263))))) (node (node (node (node (lf 548899) (lf 62125695688745) (lf 6241820749) (lf 14227767301)) (node (lf 1204243) (lf 4228276251) (lf 68726792478765) (lf 17046839422)) (node (lf 4093911069) (lf 35738154827808) (lf 8255266907) (lf 138554572243056)) (node (lf 10846892702916925472774) (lf 1071978771065200842) (lf 3277079) (lf 10846892702916925472774))) (node (node (lf 188423) (lf 3691421747) (lf 6376087631) (lf 1187975)) (node (lf 46732801122323) (lf 8389107741) (lf 62129856929839) (lf 119858042454056)) (node (lf 4228128799) (lf 5570601027) (lf 572024230805094494) (lf 4228128799)) (node (lf 92919941079177) (lf 1744981) (lf 3309867) (lf 92919941079177))) (node (node (lf 1417361) (lf 103366442524836) (lf 6376071201) (lf 1106020)) (node (lf 10256524826167014998022) (lf 1135012671898615964) (lf 62129722499121) (lf 116560447045686)) (node (lf 2214846489) (lf 58829979607107) (lf 141304291786944) (lf 2214846489)) (node (lf 3288703013) (lf 1769622) (lf 3211601) (lf 3288703013))) (node (node (lf 1695889) (lf 855785096552431766) (lf 1908905) (lf 12215001142)) (node (lf 396334361072533512) (lf 69823216672799) (lf 974931) (lf 14227947604)) (node (lf 1351717) (lf 14832771277) (lf 3260685) (lf 1351717)) (node (lf 7449485359) (lf 4501419935184131276826) (lf 1105925) (lf 7449485359)))) (node (node (node (lf 9798992004) (lf 62126769446957) (lf 8389369885) (lf 819205)) (node (lf 5570207763) (lf 549473243426537498) (lf 68727060930637) (lf 105563317338136)) (node (lf 6241624093) (lf 141300197744825) (lf 68727664902236) (lf 6241624093)) (node (lf 11745435815) (lf 7583965263) (lf 3277083) (lf 11745435815))) (node (node (lf 1368199) (lf 450611) (lf 8523603999) (lf 11275395112)) (node (lf 46732801187861) (lf 68723839311917) (lf 69826438324271) (lf 138549740404776)) (node (lf 6375858207) (lf 55531042021443) (lf 140203773386943) (lf 6375858207)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3260721) (lf 8560081976655523119240))) (node (node (lf 1679493) (lf 846777897163456660) (lf 51683221241888) (lf 16107233392)) (node (lf 12282175639) (lf 4362592287) (lf 62129789599792) (lf 131953610063926)) (node (lf 4362346525) (lf 1679437) (lf 3219847) (lf 4362346525)) (node (lf 7315365933) (lf 729173) (lf 3342675) (lf 7315365933))) (node (node (lf 1695903) (lf 101717107974297) (lf 549499634927362090) (lf 14228267092)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 679987) (lf 14630551642)) (node (lf 29140078370853) (lf 15906611405) (lf 3211535) (lf 29140078370853)) (node (lf 4228243495) (lf 120960977551514) (lf 1089553) (lf 4228243495)))) (node (node (node (lf 303109) (lf 91882494649641645491191824) (lf 139103053766861) (lf 16107044869)) (node (lf 10134659219) (lf 4362575925) (lf 110016382146554406048989228) (lf 10201415704)) (node (lf 10805813397) (lf 106115288670369) (lf 141304224653533) (lf 10805813397)) (node (lf 26940786663461) (lf 16174948557) (lf 3178789) (lf 26940786663461))) (node (node (lf 6198790635083801870468) (lf 417811) (lf 14967070879) (lf 12214919222)) (node (lf 117110136283283) (lf 106115557138605) (lf 16175194319) (lf 116560312827956)) (node (lf 10671579287) (lf 116561924366468) (lf 1153061708313116862) (lf 10671579287)) (node (lf 7181033515) (lf 414377900465750036) (lf 3350935) (lf 7181033515))) (node (node (lf 918828892453732484) (lf 531458844581576726) (lf 7248584772) (lf 17046757502)) (node (lf 6715326495144419672198) (lf 69823350956079) (lf 132507057660081) (lf 119859653066816)) (node (lf 725166411895472272) (lf 7315529805) (lf 3326211) (lf 725166411895472272)) (node (lf 15906250925) (lf 1777877) (lf 3309933) (lf 15906250925))) (node (node (lf 139273) (lf 106115288703145) (lf 62129722712165) (lf 1187940)) (node (lf 6107144219) (lf 864796144030826654) (lf 8523800631) (lf 139652607492186)) (node (lf 88253503491431971867082756) (lf 6375989323) (lf 3326223) (lf 88253503491431971867082756)) (node (lf 11879702695) (lf 6241869901) (lf 11274616837) (lf 11879702695)))) (node (node (node (lf 1351813) (lf 132504104607917) (lf 995415378645057692) (lf 17046683653)) (node (lf 1220629) (lf 4094074925) (lf 138554371571884) (lf 98967321215016)) (node (lf 14832345237) (lf 9445602264933595480224) (lf 139104060407996) (lf 14832345237)) (node (lf 26391030841380) (lf 5704933395) (lf 3309863) (lf 26391030841380))) (node (node (lf 368669) (lf 32988906012692) (lf 1144036915530023070) (lf 14228185172)) (node (lf 7822122132367603810436) (lf 139101174472861) (lf 17114718415) (lf 131953475846196)) (node (lf 14966579351) (lf 127557846040712) (lf 141304358904001) (lf 14966579351)) (node (lf 3288703019) (lf 118761551593620) (lf 3162443) (lf 3288703019))) (node (node (lf 385031) (lf 105015642742935) (lf 1908903) (lf 11275477032)) (node (lf 144128933447761928) (lf 8523341879) (lf 9445818464107209818288) (lf 138551351017536)) (node (lf 2885984291) (lf 13758980293) (lf 3227913) (lf 2885984291)) (node (lf 1433647) (lf 1794139) (lf 3342703) (lf 1433647))) (node (node (lf 1187977) (lf 864792845495894168) (lf 68726792478821) (lf 16107315312)) (node (lf 119857371898002) (lf 35738221944865) (lf 1024123) (lf 17046683748)) (node (lf 1368103) (lf 14966989007) (lf 3326229) (lf 1368103)) (node (lf 16040583343) (lf 68725718605909) (lf 12214255621) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446959) (lf 8389369941) (lf 14228168788)) (node (lf 1543675923) (lf 3422904347) (lf 68727060930661) (lf 92369177608216)) (node (lf 6241394717) (lf 106115691421881) (lf 1007723) (lf 139654083887216)) (node (lf 10846928735012546469894) (lf 1712209) (lf 3162395) (lf 10846928735012546469894))) (node (node (lf 319495) (lf 434227) (lf 8523604059) (lf 10200743943)) (node (lf 29139004497941) (lf 35738221977645) (lf 69826572574799) (lf 11275108392)) (node (lf 6375612447) (lf 1613893) (lf 572024230805094462) (lf 6375612447)) (node (lf 128104984289445) (lf 51132995625029) (lf 3178801) (lf 128104984289445))) (node (node (lf 1679505) (lf 103366442524820) (lf 6376005665) (lf 868359)) (node (lf 10256632915856606773254) (lf 1564735) (lf 62129789829200) (lf 119858981978166)) (node (lf 4362346527) (lf 12175256455500821782594) (lf 3162371) (lf 4362346527)) (node (lf 4094042157) (lf 14899937430) (lf 3244369) (lf 4094042157))) (node (node (lf 1302663) (lf 104465886920854) (lf 61030211084363) (lf 12885426193)) (node (lf 84122774184073) (lf 106115691372719) (lf 974899) (lf 131955623329876)) (node (lf 29139809902627) (lf 15906513101) (lf 3293453) (lf 29139809902627)) (node (lf 3154468903) (lf 4501428942383386017818) (lf 1089543) (lf 3154468903)))) (node (node (node (lf 1089541) (lf 62126769446953) (lf 68725718556701) (lf 1089636)) (node (lf 1812127763) (lf 549472143243821082) (lf 68727060930605) (lf 116558433779736)) (node (lf 10537361557) (lf 141300197744817) (lf 68727664902204) (lf 10537361557)) (node (lf 12282306727) (lf 7583965261) (lf 3178785) (lf 12282306727))) (node (node (lf 9739988966106397196292) (lf 3691405347) (lf 12913288357382577569822) (lf 12080021511)) (node (lf 83417800140907063963435012) (lf 68723570810925) (lf 13503521126143666798638) (lf 139649252048936)) (node (lf 10805829783) (lf 55531042086981) (lf 140754603065566) (lf 10805829783)) (node (lf 8560118005452542083208) (lf 414379549934633028) (lf 3309873) (lf 8560118005452542083208))) (node (node (lf 1417373) (lf 1499191) (lf 51683221176352) (lf 16912449543)) (node (lf 10671546515) (lf 8523358271) (lf 62129655382064) (lf 138550679928886)) (node (lf 4362346521) (lf 5167996997) (lf 3227907) (lf 4362346521)) (node (lf 3984766962290204688420) (lf 5973385241) (lf 3277149) (lf 3984766962290204688420))) (node (node (lf 1695919) (lf 106115288719529) (lf 495455339819909162) (lf 14630469649)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 67078128812082) (lf 14630600794)) (node (lf 55528357437477) (lf 1695823) (lf 3244303) (lf 55528357437477)) (node (lf 7449468967) (lf 122060489179290) (lf 1187973) (lf 7449468967)))) (node (node (node (lf 565253) (lf 106114751783081) (lf 139103053766813) (lf 16107217008)) (node (lf 10403094675) (lf 4362575917) (lf 139104396091597) (lf 131951596797976)) (node (lf 12684894365) (lf 141300197695665) (lf 140754468831452) (lf 12684894365)) (node (lf 26940786663433) (lf 1080978823360118928) (lf 3227941) (lf 26940786663433))) (node (node (lf 237585) (lf 1482805) (lf 140202699612367) (lf 12885426183)) (node (lf 117110136316053) (lf 106115557138589) (lf 16175194287) (lf 119858847760436)) (node (lf 12819095707) (lf 118761216049288) (lf 140203706269886) (lf 12819095707)) (node (lf 7181000739) (lf 414379549934518292) (lf 3178821) (lf 7181000739))) (node (node (lf 253969) (lf 531454995955236886) (lf 7248584740) (lf 10200743953)) (node (lf 1253401) (lf 69823350956063) (lf 9445818464107210014928) (lf 12885721152)) (node (lf 864779649745649808) (lf 6241755205) (lf 3350935) (lf 864779649745649808)) (node (lf 12684992677) (lf 14564368537) (lf 3244399) (lf 12684992677))) (node (node (lf 270353) (lf 106115288703129) (lf 68727060930667) (lf 868369)) (node (lf 6107127827) (lf 1144019320927797406) (lf 8523849851) (lf 868452)) (node (lf 88255274378863047984037892) (lf 7449731147) (lf 3178773) (lf 88255274378863047984037892)) (node (lf 12819243183) (lf 8389369947) (lf 11275378728) (lf 12819243183)))) (node (node (node (lf 1613957) (lf 132504104607913) (lf 1135028616763637916) (lf 17046741118)) (node (lf 29138736029715) (lf 4094074909) (lf 1957999) (lf 100066832859176)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 1153060608667254972) (lf 8117414157133615939732)) (node (lf 22542538801160) (lf 6107586627) (lf 3162411) (lf 22542538801160))) (node (node (lf 630829) (lf 29140413874196) (lf 6376104025) (lf 14630469639)) (node (lf 1237015) (lf 139100905971885) (lf 17114718383) (lf 138550545711156)) (node (lf 14966841503) (lf 1663051) (lf 141304224686273) (lf 14966841503)) (node (lf 3020251173) (lf 120960574849172) (lf 3195211) (lf 3020251173))) (node (node (lf 647175) (lf 104465954168998) (lf 15973810342) (lf 12080021521)) (node (lf 396334361072549908) (lf 8523341871) (lf 9445818464106941382832) (lf 139650862661696)) (node (lf 3422855203) (lf 14832738507) (lf 3178765) (lf 3422855203)) (node (lf 3288719403) (lf 51133398278219) (lf 3252619) (lf 3288719403))) (node (node (lf 1319057) (lf 864792845361676440) (lf 59930565189709) (lf 16912449553)) (node (lf 1286173) (lf 35738289143856) (lf 8523833451) (lf 16107044970)) (node (lf 25841275035683) (lf 14966972619) (lf 3162391) (lf 25841275035683)) (node (lf 8781505959783715651750) (lf 51133398294557) (lf 12214902838) (lf 8781505959783715651750))))))
set_option maxRecDepth 524288 in
private def p2365967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c403c2cf0d852016028804f0935200e209851b10030fac1f481db02221c9c02a47ff881a1444082844c8ffb053c06f47fb89d608ea3fcc41b083201523fbc3f3084e14523fac249048a046c05e47f385d2032c13047f185361b623f7c22d0f511dbe016876e8fdb006c00f83bc8fd704ec1e4456b8bc215aa3f4c01b003e0efa3f3c22704751f9627c847d0a191f8627b850c8fb3083c26747d385ba0952342c14f041e0c0a340c3d50781010e340868500861f4c33283c9017e1f8427884e08fa7010c3e983c88d031f6433e80430fbe1a023edc0bf07911a063ec867d0966010c3ec867d0d020fc4297853d0fb51f8e27f85268fb31f6402286748fc30b743324073845a01ca3efc539096614ba3eec5010a491f563ea83c28fb71d7433447d980860f0233cc2cf0a4d011633c8475008a115a2b7c56f00c51e4629d87908faf13e423b850c8fab02fc12a47cf89fa14423d2c4fd0f491d7627e875c8f87121c286404380861f0c33287d70f9e1a04342842309ee1e323e1c7d50f851f5e02184f10d091f5639b87d381a21892021c7c307aa010c33e808300fa0cdc19386750f7219e23e8c2250475107e04e841e8f8303343c4451587a61f0220fc3270779010e02384330086107c25985148f87011c02187c3086610723e1c7c30f9f108c3e7867d0d0a13c433c868509fe149424f851588c2020c04084df0a2a136a3e7c685084613c433c85eb89fe17aa3e6c4f50f191f2e1e787c08f9302ac11f47c787a21e82077c0cd01dd1f1616785288f87011c02184208c4b18942f7800c8f83053c2264767841e13222f5c4a10a4915fe23a84568abf0a4c28e45498a7214622a3c2cf0a27053c18044e1845a09521f3c253032a0bfa121c34507cd01ce1648254808b0f6433c83d50cda0114340806589f211f4203850c808b011432e817102de05a428983d50cda196433086790796019402380430bde15fc04e8243017a021404b834b0ec218842f5807309c20cb400385470a92157c020840902960ec41cc86710ece0fba270c45509c21cd623983f10a3915fe33c80450cba05940b8816f0a260f5433687610cb219841e586210bd601cc125829305721cd4334827d014202a40a7824f00820c04182855f059a06642a480e30afe031a3dfc327077d1ef6239851c8f6f13e423e850e8a27011432e81710cc2059433c87b70d0213e423e83d50cda091414984070a251ede3db83d90cb11eee1cd839d0e291ede02287b70cb91cd614982b90e6a19a23dbc1710cc205941e5824505260ae43348735013a09223b0c47f065e115239ac14f060a066407244e188aa0edc1d7847f073618842f58073014202a438a41ad85260912022c1650cf2020403e87350f6e06b40be818f0cf21edc3dc867d008a1a1433284f309c21d8433444e18f7219f43db845501060204239847d09c214fc34047b988ea11523dbc46308aa11d433e4735864e1cd22a5c5e30a951cd6041807d08ca0ce2391c22d04ad1c7623281ac8a9b15341968722893b1c74031404581060204023804509661cd424e84da8f6b07240e283048f67089412a47b1828e0b4418147af814e08f23d6c29506011eae113829504751cd604180810a721cd23d4c2c904a51e9e2af80408f4b0a8428847a38542143a38bc5490e2d1e8605583b08f3f02ac11e479d80c612bc2b985d30bb51e6e0b8823e8b7b17842de47578a7e1e643a484970ead1e6628d851908361dea3a4c2bd0e911e5e1b483348e431e4c24c84970e4201543cac2bd0a351e4e28b851905761c82097c12f02760c72390c4170e411e4617585328f1f0ae4123478987ae0f123c3c0bf0ee51da608c836d0ed11dae3b585fc8f0b140439e47678846113239ec4f505a614a22bac575017e1d9c274801700261cf22bac7410ae91dae00a8013044a08fa2bac5750bfa1e2430080bf0bf21d44175861d09e20b1c3c585288e770dc43b54575817e1d9c2fc87850aea180439d86190572146c1f8801700261cdc3c34785817e1e2430087850c3214ec30e84f30f1d1e163b380bf0e771cec00b80130f091e3e3c5878d85ba14a23c5c42307911e263b38575802600443c1455780c6155c2ba4787876e18123c2c407076d1e0e0a780e48f0302fc39b477f8572146a3bec49709c11dee24b87688ef30bac3a8477788721dd625e852e8ee7063c3a3477180260044072476f83f201c23b6c42b08a21dae1b985248ed3126402a4767817e0f3c39d45878bc2161a3b2c52906f2149a3b1c2c906011d86169874c8ebf018c07c856d0b13178c2c4475d853614423adc26f04c91d6625985308eaf106428b4739802e004c39c4755844e08fa3a9c4270a511d4613482608e9f09bc17582648e9b08b4129474b886a0f223a4c2bb00a91d1e13582628e8b10cc1e4474387ee14422cdc5df0b351d06113873f802a004c11f473d87661cee39b86048e730e641d9473787aa0f1239ac4b309bd1cce1cc86048e63118422f472f857214622d1c58d0bb2168a396c227054208ea393c35f0e4d1cae23a846c8e5313c4293472786c2145a392c4b90a7214ba391c54b000d1c4e00381730e251c8620a80548e3f0f641e2471d8ada1c6e02087198a9a158238bc547000d1c5600387138082151c2f0855e8e2313d416e85268e1f0aac287470d8ada018a385c0cd0789) (ReplayFast.packedGroup 6 0x116e0b884568203089c16782950201046e43d84130a36145c14987e90236108c40186230ce9046e43d84130a360a4c29482cf0236188c20987e90cea1c8437b85eb0df1046e209851b0a2e076c3f4866905862004088811b07da19141df42bd82e2116a121c2bd0e921c9c1b583ed04860efa43dc4130fd2197440084230a520b3c3508721107720ec354475f83d61d7a080c23d05160bfc28983010112040410180b10af215ba400c51b1002145a43cc6e30c0e19b40b888290da61c84373857f0dc919161bf88208487025c3224187906e061c12186c10d6a1adc1f9886f8732109c1f18529050a13ba435c4a10e21090e1138187106e090c375886f0de9090e0c38837048621ac21388790dc121c620484050e35212e113884a90d7090c435887110f31bb443bc22702e221d6419823f10e70eac22c4871844e21be1cc84ee90d7090c371863b0cd6181442086e48f77059c0b687ba90bf0e6c1ce87168487089c35186a5073220aa0c3c83710be061c35c86b704861aea434c7c50d65090e213869d0cbe18bc2fc83a50a52149417082df095615bc2dc8243000a05a422b845908fe0cc2121c41f09da08d414282430a9d107e42a84ef07470e842a74187830e0e8c37b8171044e0f5420f43a38d52061e42f883707461a9c35284270c5617d432d886b049e1f7443484ad0b36061c11384ef10aa0e842a7816b036e058a436c7c10d0d21ae3c6869e90d3109c3ee84ad095615bc17085288747217c41b83a30de61bec21386190cfe193c420c17108ae21043f34867842a068a431c15506390e8e11383a5106e218c21386ed0c1219bc0b884ef08ae116411d823f011a11fc2408325053e0e8c3d3486387aa089c41b85290bd60b3c431886582e2107a431c3d50fda19d437c87570dad217e41b885f0de921860a780e290bf217c360441f88b2107c11f485f844e1bf435781710d0618741d2823b0e060a7c14e885508ae116423f885d8ac616e4198485b87ae216606683c290af108c3404855873e13ba429c15108a5214604e884f852a08f2426c0cd04c1212e14e816d047506260d181a102b60622305c20f0c15212637285eb0dcd211e16786d4908b083c17f484388ae1c3423f871a908314a429284ab08fe120414f883f85c20b7c24e4209816215442bd41cf82de0a5c10481b3039d20f607b8714907717ac355483980f601dc22846718ce2002c2df41cf8902073a41bc5030a121bd241ac5830add20ce11384ee9063101419783ae905f163c0a8482d87320fcc225844d0e7615942c9815102020f8a415c4f109dd1da62268769080a1272414c2950c4520761be833c900f0e3c1c6849c8edb02e415b82468ec71b2c23e86c88e5b13ec27c86ee8cab0b3c16e86c28ca314a43e688068c9b1c0c23e86fc8c931f3436685eb0d95191609c80fa8c8311542e646398c721bfc23e86f88c7b007400d82488c7311dc24386f68c6b0fdc2df4631829e1d8a316c1710e5918a605a81d78492091c0eb817a8c47089c0b8823a8c370b2417f460b829e0c12006c617001917be30386288bd3180c31145e58bfe17922f1c61b0bc5178630f85e08bbf184c2ef45d98bf617622e9c5f30ba5173630785cc8b9717dc2e545bf8c1616fa038c5ef00e116d62f685b48053006401440218bce00822d6c00f0b5900d600c8034805f01d4017403180ea00c2017c023005d00c6011803080e317a4038400b801601c2006c64d001918a631e800c8c4718e400645e58c6a00322f1c6510019178632a800c8bbf192400645d98c6200322e9c62900191736322800c8b9718b400645bf8c8200322dac623001901a6034800c80cf019c006402d805a0032014c02900190086010800c8b5b1794006406b80d60032015c02b001901062da8040800f16d4003457d8b6a15f2031c5d300c5154e2e985528acb17642b245558bb215522a8c5d90aa116862ec85ac8a9f177c2a745978bbe165a2c1c5df0b0515e62ef85788abb177c2ae459f8bc616fa2b9c5e30b410e8e2f083a28ae317842cf43a38b960e8a2b4c5cd0745018e2b980628acb15c403140418ad201022b1c563008115562b28040800f155400345538aa6001a2a8c551000d153e2a780068ed313c43b6407f80fe1da23eec4f10fb91c8629f87208fe713d440e479784e21fca062c0250189085603c8214842701e4109415180ee0542058c01301611c462818710842301e41084175802a05d20bbc01502ed031e01280c6830b009c0c24187804e061a0c4c02703110cc600b8330805f0044017439180f60e42018c011006102be00980ae872f007c3cb422181060e5a05dc01b017502f600d80bc81030204110415980fe056201ac0290069055603f815481ab00ac06a42238102088a0abc07f02ad0cd600f833482f700740bd482186ba0d2a2b6c38306fa137a078c03301e1158627b88250956018c2b685e30ac2208424284830081209e04f80de8ed314643b4851a8ad715ac0314825881a208e15885109043143c28682b1055e102c020481f83e207bc129481d85ca206e21685289033042c11e45678082174c2b3481787ee1b8238cc4f70a1d152e2a580068b53084402087190b5116e62ef85b8902b078c0f082529027027411e481188ea1b92407c4fb07ee14323eec4270fb9203621985369017063c12f48098e22)) (q (ReplayFast.packedGroup 6 0x20e408d844d0ad6040c417486d8baa209a434c6930cd21b22413c66f0c7e182443448018f821a423b8c1870dc217561fb87a487870f0c05085618d5e0a8440143c38786028427e85610baa1dc23c9c00b0b951dc6294842b085a209431585f50cb6072e15087a50a1e102c11387e70512149c0e588928bab13f42ea473f811202c22eac5a508d317541ee84690ed615d22eac3dd08d214a43d28423087e110c2ba877110b617c22d2c66b0c0a0f742bac22705421e94412828b0a52102c21688008ac30f0c05084fd0aea1a8c1ee849585ba1a7c31585f50cb60b7c1708227054221b41e987a5104a143c3f3823d0816072c04f85a50e3615543d385670a4a1c342c685710baa158425380f9092a0a3c0b581b88aeb028427e80008023004c008857501c1169616f82dd05c2089c21584430aca1c343b8858d0b0a1c6c0e1828f01f2225c4134001800211a615086230ce50006113873f0f261e9420582a10a1e209416f82e107ba089c43980250002008c1e9884b1002038c2b3828f088616942928469037121ce1ee88698f4a102c41282df05c2089c15087e7109620040b3871b0ace0a3c38685a5085606e42b085248a9b0b3c16f82e110961c6c386842b0a991e4e15088690f26188c32148698c4618323c9c7a508160a84287882505be0b841ee82270f2610fc292856110d20a3c0e1871b0ace1c342ea84a70c5a1252434c2e105422006113884b047a1554044858d01f11e4e17082df059e20943d2840b10021e4c2a6c5910a9a1c32400c2df05c210ac386879390961c6a2a6c73b02a21142270c227110208f405280f88787061c05042438846223a0c3c4070f49046e21588948143061c08d86c10bf6198435f850301421ad42098801084621a420985170a36090c40040a3900e112a050c5030cbe18bc2fc869d079a1e4c35c85270a520de4211842d09c21acc050816902de028c10183030786053c34440a3879a15ac386887111460ec41d7832f065a1e9c051854a8143197c31785f9113a1c341e18689029e0c0414c829711120284439854c89c31a743c984e102d205bc2818529085a149c1bc865f0c5e17e44418689065212b435d48838a0614a421183c289c3220c35f43c387b20f0c05f80cd09c21ac23c9c6bf0a060b8416f82cf0f261aca194c3cd0ad61c34438832911460ec2194c0a901421e9c194854a8f2719842fd86b90cbe18bc1ee87930e4211cc35e86bb09421ee43b0846b0bd60cb41ba83470b3e1c32063c2df05ba0b841e685030cbe18bc2fc84230856031c1d884430b071f6c06f40c78ade160c386858909da0e7422b80c701be052c44480f903860a3a2a6c4ef08b208cc2a645b1879a10ac2b5870d0ade16c42c188a7056621c40828109113e0ec2453c1cd08ad220e33085fb0d721e4c239845682db04ac12a411b823605b435688830e11229643887c711470e6c1ce854a912f023c06348838a0621dc37d4809910e1eaa3b4c84b1102140c0b3888710120b8416f8523033505b608d8187108205b43b486ae90cf1b7c16486d08ed321dc37e4669819a1c7a1f3c3c9086221ea0b6c22707ba0f9c17c888302da0f3439f8881109608fc05588770ce6190c0b082e105be066c215856b0e1a15642c785a70f4e21c40a88453071e00bc433419b879a225c0a8876882c3089c1e6823f0156029442588810e7e1ca4294842d08562274334856b0e1a15642c785a70f4e1624438815101f2114c148838f02c200bc10a819a914301d403c81a2913f0e7406380de913b07940f7819c912707ac24e416d844e0f7400a817102ce05b41e688810ce6190c40488870a460b8416f86690e76224c2254669879a19a2443c3cd0a5210ac21685271102059c00a8227110e00541138893880a22463dd84ee910f2264443839b09dd221e2a8854f0b1a15bc07c88909107089c35388750d4e18ac2fa865b110605ac4438808912307ac14848898ad61c343d38871065e0eda404c3cd11021494293842d08560b7c334c56b0ade1c343d38871065222642a743e787ba224c4448423085a10ac1f386690cce18dc1e688090a4621dc4488881044e146428b829307e20a2c14488990ebd20261e6884b1102180431b8667044e149c40482df0ad615bc38687a710e20ca444c854f02ce08fc055888f0d1922661ce80a507610ca61cd8329075d0f9e14a87e711262224216842b059e149c1f3842311310f9e113829507cd20d612a881f106a031244cc227059e0a5428983dd110208f4052889b111e18cc33188989137195c313889985161d7c144488f819a0f22444c2270a520b8416f82cf0cce18dc30083cd1102212c3b4889702a2222444748978b1e16442b58871112b1cec2254893844e0f7432d862b0d420b3c14a85270a5210b42158881047a0a2c14480a50ebd22463078801082e1dec44645a381f2168c0dc488f8a320a4c3cf488d8df2128437b488b8db2128436d488988e6116c36b48878bee197439086ab0d5312843544885852a051c180488382e61a9a440c227053e21fe056823c8237046c420c5030a0e1c0a08dc18702362104384487d82660c7243dc00b0059210642084230d021ba2420c6ad0df6186433f864f10821c0208dc11b0d5e1bac209851b0526200e31186fc8237046c401487989120e3c2634843895a210a401c8790d45) (ReplayFast.packedGroup 6 0xd4c22640f38a0614a4167819b03d6140c29482cf07a620e43d7874110960b7c170852501e612ac37f853f0db1066e1e987af0e82212c28185250a5217ac25384050c8e066a202c227082610fc0118027080a068221fc41310721ebc16f82e1044e1f4c403871b08960d6c267840587aa0eec04e823f0e6e066405f80e0853b201c38d815107ea113a0cdc83905be0b8440387d308961c6c1fa86ee81e7018c2ed80f30df205c442184ae8253043c04b80ba8203140c29284a70a520b3c16f82e1020215940948593033507ae325853f0c6d059e361853f0d99058642b805c8253089c0f540f38a7e1b5c36c80a382e2210a02fc227047a0a2c14480a502521d7a02ec5030142028c02e852905c20b7c167805f0cb618ac35286a307320fcc1e687a11059017e2818529059e0b7c170852501e6017c37486050cd618ec37086d307a614fc42586e7094e1ebc3e9871b100e0fd4225405f80be1aa2079c0f30a061f34362868f0a520b3c3698271058e2132080c5030a520b7c1708525094e15942c982cf044e066c417829f047903ce281852911560fcc20484050c1218fc33783cd0a990176213842d0856182431f866f0d4a1bcc37083cd00ba212c440816105be0b3c3e985650daa21c42c9853f02a21bc440384528147140c05083dd014603cc294852505c20b7c16781010d5a196c2fa862b0d461a8429f86ab094e1c342c48871053a089c3f384e1037e0a3a080c5030a520b3c080805f0dd21b4c29f884880bf102420280ab079e140c29482df05c2089c3a0823f1072059c02f88908203140c29482cf058e1f34080866d0c0e1a3c36288930da507ae14f8818833705444038450820310242818529059e0b7c17082c70f9a0f3442587411072066c2f386210c66189c449863681e70fc42818227084610b421581010cb617d431586a307d603cc21f8687015608f414e88710fa607aa21fc62b0bea196c215842d0a0610fc0f5c52703830a4414581c103d621c4386443f85ba22bc34f4101888210ac2168503099610fc37486050cd618ec42581010da61ebc29f86e71162148c3e984c706b61c6a21fc43f088602ac2c7807501c9163e1ee805c899710ac216842307e2140c11384cb0dd219ac31d868f109604041f586d301e614fc373888f0d8a0b74388874d103e0a4425081810e1a15cc0dc44cb88460f7411384cb0b1e198c16e87db04a9163e215822710961d04438865d05ba18cc3e944cb8846132c4478656899710ac21183dd10961d0443884cb114e0582265c8a70fa5028e28180a10996163c3e6869f0d8a198c1e680a30b21163e113842d0856163c32d85f50c561a8c34f83cd05ba1c4444c88350e9a207c05587c70e1a08fc0ad88a28b1f10ac21683dd0a06089c2c787690dd219ac31d86c510960b7438881010da61ebc12a874d103e14fc06081810e1a1b9c2c48573094203e40dc82908b1f10ac2168503044e163c335863b0d8a0b74388883504aa202604984ee8b1f163c03d8077079a114a2c7c3dd044e0f34440858f0cbb0584012802704b218ca0b0c7410a0620240b0458f8e8210ac216850305ba0b7c16786550d9e18cc29f856b0a9a1b342c7838f10a5132e281822701421974265852905c20b7c16780a30d5a196c2fa862b0d461a841e680ab0a7e1aac440823d08960a7440340a38a0614a416782df05c21aa437486050cd618ec36983d3109614fc37387af01451aa6281852905be0b841e7889b0a06046c0b344cb8a06089c44386ad0cb617d431586a3079a02ac1db8881047a0a5414e86a10a7e1aac26586a90a4d132e215842d05be148c3e9856b100e1c6c2d383590422132a443c42b085a140c3b486e90cd618ec42581010da614fc37387af110e22c629388ad89421b92443c63b0cd610ac21682df0a4615ac44347af844e0a7c3d748878cd618143d388790dc51da61ee83cf113601763b480ab085610b4281822702ce0174443823e8ed30b7c215842d02cf02ac1e7822710961d0411f81670652009401180e08cbb140c3b4865d0bee1a1c45888ad0a5122c61218686915f17dc32e88ad858e0b3c44986a08ed302843b488ab0cd21a3a455c3cd10721642449c2710e97033413281910e960f9a2c8c5030a520b3c16f82e1109622043a0819b089a112c327863702a214fc2c8864b071e1c6a3b4c4230ed2223c34747698a0602841e688930a4e226c3b44893879a224c44dc07b00ee114a3b4c881085610b41ee8503044e090c2f886271132058414a889a82c3140c3b481609127220442588929153201c4294893879a224c00b8013076d224e2118893114f223c3134893859e0b7c215842d084615ac2c7815108a6201c44787d58d321a3429f869683870a8c28781c305111f4e17082df0e190f0e11687d281430f0c05084fd0d82224c35a865f0c5e17e43ea83d310ae14a43ff82e105be227420588a70e1a1c6c151850f09261ae2453c6c109fa149444fc4ab0d75227629482df05c21444286844b02360a8c1aa849c851b0a24146823501f11f5634488930d6a1f5442dc7cd0f821ac23eac42307ae216c358822d05ba1f5244bc29b0a252256330800b0bb1224e203850d10e71ae423e86ba878702841e18560902f101c40b43c38786028443988898baa1a92439c3c3014213f443685d50aeb18243378574905f))) (q (q (ReplayFast.packedGroup 6 0x13406b827b044a180c00c801d07a6053c15585e303ce094c181817d040206a42e5820f032e185c07280ab0bde023c3f485bf07e2145421184270fbe187a155c5ff009a180c155863083cf013430182c90bfd070e255856a825713d41728255025614a2063c2af018d023e00f801b0b2501362ff804d0386079c2f9861f0012178c183850305ba13d42f685e7001e0b842938765011d0c1e00486610bb2187c16e822d09ea006c00c85ef000209e412a80bf07ae03b20f3c0090bc60c1c0f385ee860f00242f186610012176430f80ab0a060b7411684f50bda179c007823f0f9a149c3b2825504a6056c095881f02c21c320f3c61f0a06007c00d80090f9a109c33c41c3801219b4026861f0bfe140c16e822d09ea17b42f3801b001e007412582930a2205fc0e182890fe61d94129840b0f4e079c2b5404d860e1384026454186460d1a026c0090a82178c026864b0cd9013602685308a830134183853b0a8119e62c985be860f0134183852e8cdb19b42ec430780120c1c2ec853b0bc619b600481870f4a17bc1f887e8860f006c00e82490496192c18385348c97006c00e82490626092a026c0090cda0bbc036843b0a6614ec29e85e3001a0134309834b0c961f5a336c4bf097a01c2330c01b003a197615c824a8c9700241f883e90c691886166888485c3140c170881a8c370c0c08282fe8beb053414c83008bbb0a5c17f44cd899a0bec22945db8a7614622eac18b05ce09922d8c4fd0a1916960b982a704750b8e171881f0e51164e20983be8b23140c33c441f883e0d1a2c7c3d50fd912e625c84390a5d15d60a083008a9b217c2ca817483eb012c00c801d035e06c40fa82228a8314c4270c43b08720bb403844cb841e186a257c32f065a1c5224ac7eb05e9123e0b9845688d302dc12342bf857e0b0402a4441841e133221fc16b0e25103615784930a1d101611484ee86a712f429b4329826a035216fc12d0e190b0e199829c8177025405d42a5851205740df81b88523081c17f428183b60b0a121c1710afd085601180270c86082e0b8819e839701ec0e542058a060b7c2548526840722840b8867283d70fec1d7418990521bb206dc0db02fe1e9c205848d0a1905fe20682a50a21036e15180c7891e143a050c0c70a16036c36080a10a8615040bf81eb084610b421585030cbe18bc2fc869d0e520624358822d0e9a207c44181c303021a2419486810d6907ae0bf81c18a0614a20bfc2dd0d6205fc2118189879203442ec417f8a061a7429281c105ba0b7c17084c105f2197c31785f9113e15ac2b785590b4e166c0178189042a00f401f817e8383140c2fc865f0c5e0f4c3ff889d0816130444f817f85be0b842818557107e177415184af090a143a0a2c14f0605023e1e6822d04aa20d41ce8087011e07041d840c781b61afc0a286b5079a1b04063868911060b743588243059e1acc34482dd0d6209c416f82e1058e140c32f862f0cc217ec416874b0d6d031e06d86bf028a1ad436085030cbe18bc2fc869d0142031c2a286b309820b3c3fb814f0a8e14a43b2872906060a6414b842d04060ca43868557000608cc2c485dd01f20a440db84ae818f1afc281869d05f214fc35e817f0d7207ac38888790a4e031c105848b0991031e215865f0c5e1f4c16f8427085a17e4194871b02d202a42d880c683d7128435d414581b6051442b86890d82140c42d414581b6028434e86b9028a14fc35e865f0c5e17e436080d707a608141408423084e1adc20981ea8503140c08d85290a4a112c22687d3071e130c0a581630e35081606d86c107e2081421184270d6e07ae1f583d5025207aa102c0db0142051429f86bd0d8205fe2f586ba82c705bc22b414581b61b0428186b310ae1f1206dc0010ac2000438486af0d06194c30e82270142036c37583cd1096220437e81710c4621dc414823f05021b7c05580a508ae116429f8359065a0eb438385630aaa15742a78593005e058c0d1817f098a22a4225812708a5036e00087090142036c29f86af0dbe0a5440140f3829a042c22640db90ae0004357822701b61a6c37e83db10c9036e00086af0e0e212c38486530c3a089c1e987af0dfa05c411f80f307e21134225814501b6059c10281a281e7089c0b8823f013a03ca15ec3f1053b0f541dc40f38f7e03ca0f5c4130775072e03c84cc82cf01ec4034161914613ba058c295108901762bc80b0800301740008889030e1a8c31585f50cb6140c1ee84950a521d942168503104a072a000c05d030e140c0b080010baa169437040018a0600043b8416180ba140c0b0842702ce209c2ba41678a06000423441618a0614a4000886c81470fe40514101852a144a079c623057a0a4c3de40a381ea0f8a02ec16100ba03cc05186990a061f343e086ce814703cc35687af1096140c0b085250a520b8430c867f0c9e1c0437d84ab014503ce0b080f30142140c29482cf0d4214fc41d40f380ba140c0b085290a4a1f3405080f302ce129c3a0884b06a607ac08083cb080a0a7c14e86570e16198a14ec2cf05be0b843e985650b260a7440086c6880b140c3e6862310d10d4e42587410a061f34113841303d604041e583bb013a08fc0b88868820320e408041eb8c4e1f043194167814201740b080f30a0614a416787cd0faa1f040b3415182a215942c9419b88a2) (ReplayFast.packedGroup 6 0xd5422941c7838e084a20fc3f70fc9106e24587a6881f109c3c243e7844a08f21b8c40f0a21065e1038196866b13f414d850e863b0dc41bc84c6810712842c8407d89e21642023c4f10381011627885ea808701140238043063901160238043066a19d4041807d06721184022404380860f541dd8737012a18921d1c47d08ad0e5e1f084670a490d662e283908647101c3eb431d866a020c03e8336862b02dc1dd430b88ea11aa17bc39f07450b7e39b845f019200b215fc53b0eee0a9c120843b05de14ca153c53b04ff12fc138c2ed0a610906332800b0bc908a63408737027a03520fbc51103eb110c18041ed8a4e1d940f381e50e19075636e87a90d9d06be318822f0a9d06a632c800b0ba5069e0a684090899065e106849c808b011433e400980120afa0c5c00910f5060e00483e680d3002403440678012019a015c009005501ae004806a805b0024016414980121fe208fc0090fe90466004879881fb00243bd40c380121d5a05cc0090e9101560048054814f02ac0a7800f03160394452808f8ab600c203fc361069501c6004802b0e6d012e29683c8803b0024016802b00fe098c025853b0bc20074038800c8103127c388407f809614ec2f0801d001a09a4038c5e50e2212842ef404b8012007415c8069009601c413a808103aa1462038c04b003a0ae43bf800900d200a43128245048e074c08e80810ff201540d3839706ca0ce2025c2b90a360ae4025801d0a320db424d81d90489012e15c85df00960b1c00e800d004216d42d6827504ee09a42e585d30bca146423985cd0a0e08b427984ef08ae1154192874d04aa06540b481830186024c264854f094615ba026c2b90099012e15c831b063a09dc025804d8232146a025c00900ce055200ec0090572019c034853f0096007413b8269009a013c24c807110c5013629f82b90a360024025826904ee09d4312801d0a7e0ae40338069009a0c74038877b023a05ec12540718a920bda026c11902a90076004804b04d2179431287210a7e0ae41858315001216fc03380290c4a03f4026877b092e134c26a84d1003a047c05c83350671007600e85310bc1013628484f30a921784213878c80970ae4025821f043a05ec122404b801214fc15c807f0641007e1b882de803b00242ef84ff09e211cc31280210b6a16b400e877b0b9a003425084c70c82115c395846b0bd61ca439d835102ba07a4191812d0aae15bc14185c1083d00761f885df09fe13c420d84170bde21bc2df401b865e0cb421f401982de05a438a400f82d608a411f4009801e0f34004858f0bdd003e004860f009a007c00785f304da176413985cb02e209c43d58602801f013400f800f0bf609a4301814f003e013400785fb04d2180c038800904d6172c1808305059e083c30f86170032003c2fd801b003a092c00f804d04d212cc0cb80498a7214c200cc01f009a003c2fd82690091003e307800f02e6184c2408456801f003c14a80d7001e0be411b801f04fe01340c78019003a053c18282010e39003e004860f009a007c2f4826f0b9605c43f38009003e01342f4860f04de172c0b8804b0bde17b40078227047e029c047845708b20d64192885c811f0a4c004801f009a17a413785cb0292178c04781a9035e187c41b882a835f11cc2ed41a988b6183a0a4c009003e0134307826f0c5a172a025c60f003e013400480ab009617a413785cb02e21d52025c0ab0c1e062c02582f9003e08dc06b819304fd012e055860f0bda003c025823f055e05ac0a4832f0e36156c01887828293183c0d48454809702ac30785ed001e13b41d9832f065a012c2ac87a700620524072418b854e05cc1204071852a17fa00fc01f08ca06ba00fc0090b96007c307862d0c7a17ea00fc01f0012178c33080710c3e062c27880a1035f013400c801d035d062e00f80710c3e19842788465014101c602682eb0f2201c409e826080e3013417587910a76097c29881fb03ed012e2f3800f045608a438b401f8c0600240258071001a07d42e5820f0c1e007c00c800906720e1c26784750bbd01c630180090c7a176414a82270c1e163c303804d03da192c130825f105208f42fb80ab031601c42f9464b8c06002431e85d9052a012c3078019003a0b1c31185f70362080417f41ed8096007c00c83930671012e00d801d009607b2038c0cb00e1012e02584610c2d06a62f685e7001e0ecc1db84ed10be0d6c15787a6809700243078603009620a42e5404b898201340258019003a06a22c9c0bf058e0982111c5390a6507de1c1807083db09242fd41e1831e098a0d4c18f101607840d441e7824a049c29441e183ee088a0d7c18f035d065e1498603058e144a075c1ed03c20bfa026c1e7009a180c0cb830101d60134301800907b2164a318c231073a13ba0cbc1970bff17ec00d801d0526092a162c45306e20e42024c04b0092006c00e82c5049503ae2ff84f30bfe08b4075459b865a0eba075c04d0c0617fc16480ea82830ff427d851081d717fc12a80bf032e17ec026860300360064004801d04960a4c180814101d6164e0a785d289c30e641fe83b084770a9c11d8307838a0bfa0cbc04d0c0617fc27982c9055605042ff822504aa065c2f9801b003202fc1ec80ea85cb166c0c242af855221fa155c2c90f5909ee25087e2832f00242ff84f3046e)) (q (ReplayFast.packedGroup 6 0x11de38184770e0d13ce113829505150bd603782f489bb055c1e240fb8a7e137204bc09701f513c627e85070e01138e1e9869a892b18e437d870108ea1c121fec6fd0e061ee4383410f879a1baa07dc10f01f50da615a82db84d2091216cc4070dc50afe13b8468856f13dc27c870284b31c1438087b90df507f6387850d080e1b4a067c4f504b1028e16c82db0e19021640983be803f07f4279801e80930da415a401f814613c43688049003e1a043624049887210ec120401f8782012436684f10da2007c15f86cf09c61b2424383d9010a1d1436383fd0a19021602486cd09e21b4400f82bf0d9e1b2424384e3065214341f883fd07d61b1a00fc4f303fa028c27886d1003e1194042845f0c4a1252042c1fd09e6028c27886d1097a090421d80ce803f13cc0fe84f10da2028c30986c50d861a7c36484f303fa012436683cd041e18cc33185fd0d9611d43dc876108ae1f64264832d02d212942f28085056e00642a5801f034d125624a853689cb05e412640a389e607f427886d1097e028c18ac18d0c9507e61eb8314814713c427981fd0da2012436680a30d860afc36781f9090e1b220fcc1fd09e613c436884bf03f2203436380a30d860afc40786ce814713cc0fe86cb09e607f436484f109e607f436884bf03f214dc21180490d9a1a7c31e880d0d8e077431985fd09ca11d43ec845702de0b3405181668c7b13cc0fe84f10da218f436184bf03f2203436384f303fa13c436882bf0cc11a2e243880e8c7b13c427981fd0da212fc02486cd0d3e18a40fc853708461b2440686c703ba18cc2fe84e50d96083c0e780a30fb2181e30383028c531b2436684750d9503d607a883c8a5b02dc31e41f989e607f427886d105da1b0c0fc82c7097e012436685e5056e192c34f42b78d0a1a2c064871e809313c427981fd0da212cc02486c30a7a1ddc29882b705da0902024c4f109e607f4368852d0c5210ec21c84330c4a163c36380490cc31b3c1fb81fd09e61b243f286ca819f179406783c88c5307f427984f10da21f7c36786c909c617943658763079202541d1850f0e1e0594149824b0d61189621d86608c271a0439b843b0872055a16fc46105bd17ee01587448a5b13cc0fe84f10da2139e2598730823314e408c41fd8c52139c0fe84f301a319d421c80d10a5617ec0fdc1910269034633a8439087614b4068800b05e207ea296c675087210ec29685310c4a0bc417586130b6a20a42e6452d8cea10e425f852d0bf5125e29b849707911aa601583c8809312ec024468780e217ba314c04b09cd178633e843b0bc1012e232818f08be04d4025849781a6125a2f0c67d0872002a09ac267026a00aa273c4e70bc2034439b44e789e21bac27385e189e21782273c4f103fa1b0404286690d3602ac1e886530d06139c27283b1076608fc11e810d00361bf21c1c26f03c10d4e32c873683fb13c41a986750cd21a6c27281fd0bc2034409a83c50ea206441e586df0e6e1bac314800b027210d404d86f5013a0e0a314c42308621bd41f9851483fb13c433483530d3619d409f81fd07a609740c881830dea063c12d84e50bc2075c314809d0dd60e0e1f983b083fb13c41a9867503fa0b1c334869b08be1784068877304c609a434386de83fb04fc1c181fd0d47002c2f046878d0e118438346878d0a1aba33ec0d107910ba6174858f04d20b9c0ab82628ceb19641e443538cea0d4a33cc5970ac519d621d80d3079119b6259853d0a691996135880a86a70d4c32c86650a560f22332c659079219641a986650e8e1de417882c70cd2108c29684390866189400585b5035219c434288970a2a00342f183f3023217ba332c58f08720f221a9c65904ce0d4c0c886618872062a1a9c65904ce06441a9818a823b0a640b340bd823a02f232cc0d10055047e08f80bd009e05ea325c46508bd125e25e84bf02ad070e25681c2856f0bbc29842b5856e0ad402a41198232125c28c851708320022324c51b0a2e125e24b8008860f13c439487650f3907260e48306808713f43a14009808600220c1c0430305002e021800a8293010c0a441198086046207ec04301f9030e02180c28173010c05c4035808600d202ac04300a9190623084b508bd03be13980ee8c7b0f5c1de462d83b2092a0fdc53103f6099a312c0430a6214bc3bb813f05e21e4a30fc3810c2f0fbc3a283e90227044c04c40d5812a03520d7c4eb035d04d60688266813304d404c461385e60bc444a460f819e019a12cc2dd045a0962303c14702cd180e11686b086bf0d7c1a545ff87de0fa408980fa8843013c2104099813203ea0acc6b30d621a24164889682af010c005802a81db055c0ac8115006603b20d8c033036107ee0fd818b8086062a2fdc0430876002c120802d0056099a0d7c4e7035d036e27e80da8bef064c2fb4001846e0002247c481091d17de29080a08033005400c401b802a006a2f9c0150f75000629080008bdb140c324415180ee05422f3c4f10a49176e28187c482ff13f40bf40a38a12028a2ecc50510a9007e03d801e8bab140c3e645d384de1752194c099065116d6021800b0bd1163e021876e84bf09a4175825e8ab30b743a64557884e0fdc22544d5819a09b413144d389e210ac253852489a3101c3f0449b89fa1e8a245c22504ad056e0ad845688cf0f6419b443f86b6) (ReplayFast.packedGroup 6 0xbd40368280867b06d4144411f853220ca04ac1d7012a047a19dc7630d9d0bd6326870885031bb4379847d0ddd09e621386c6842f1c5402a41dd8912106a0d8c8170de60fcc37441ab90321c72078c3d901e1048e2f185cd001a16fc31a812281e303c41e2415388ca06c2092c36d0839048e27d87c281e30f64232874904f200cc078833d0676054c1b182b509ca0152087c0450d01039e092812304a90116211806d01ce1c2438080450e09039e140801f07ce039c0368707084617b2073c0e700da108c02285de81cf01b421884350846007c32986830da21c0c37e86eb021e1a8c2bf816507fa1d84193832d03ba1b0415c81ab0d5e085c28e84150442210407386310d361fc400c42178dfa1c0c2bf816f02d2059423a86eb0d06194c30e836701ce1a6c3f887a70ac6217c42082f481cf0f6438f8277066e039c12641dd8ec2077423a86830c3a0be424782430d5e119410b83150362127c34d84c90fe216a21f3c3e7084601b4219870687cf108c1f38433803e17b21f3c06d0e061bf420987b9064e0a72140c42300da0a0438386ff0db61b3427f873c85030a04036884108461774036842307ce08dc2ef806d1082108c219847500da210421186eb0ca61a0c36886df07fa043c197832d0afe069c3d243e78bbe21041f385dc8bbf007c2f687028bbb1bf440c85e687cf11d400f87b907ce17b436f82950d810f9e2ee86e50c8e19dc36586f70d760f9c3e845dd8bba1bf440c84ff0bcd177600f84570bd61e1437586530da21b041f3c36107cd0a06211806d10820a042ee8704850301b42a282808bbb1774384428188260a022eec701086712842f3430d82ae062c3a343098016177a17ac4550fee1f5a16cc1b7051101be25d82d880db10cc2ee861f101a01bc175806d0bfe0d2430b406f8bba10cc30f852f05ea0f043a280bf101a0c2418682c700de01b41ec832901aa0fac1f88247003e1e6221bc6e90dce1f0c371406f80de10dc2f085fa886f10cc2ee84370a760bd21dbc327076d1a3e1e983cd0d1d20ee259853d0a5d181e30d860684c3083423d84c88197032c130483985921b2a355c6ab0d9101be03785dd886601443a241978f3a065c2ee871a90670a5c38d4747912a1d1c2e5477b80161dea0d5c275042e06340d547a5803e08b4164863109de094c0e4801902b615323ccc19104aa1b3c3d286b08c5b1e64004862c905f0d5c1a8844a835711940d5467d87d604a41df40db8ad6036a130c26d04c10a0628b851b055e201414045ff88660bd433e85fe905b1bec35f845b0d590d2e29e827e813311d4263405182260d2c1af805101311e8e0a6830085eb12f417a45ff8f4617fa21bc4370ee9047e08f81d6905712843954827915a1b9a412c7070ece1aba40cc88d0df9204e36f88450d5d201e35c82250d91200e112879e893b184432386770939200630686430ce61272064c0c907891fe619e833b06c608821afc3ef06be0faa053c3cf014d1fde19681ae8feb08c42a747f18812052c22647ed840e13223f4c14f029a02ba3bec30b0ec20d1a104c7d1047a05ac104436786ce08821cac3950ef902b6056840907611f9e05683b08fcb0bc40fd4753803e1d4a02fc37900bd1f8625588428faf007c27741ed80f207b231ec4fd0c79153600a854c8003007c00047d582ae0f222fbc2370bed17a603585e88ea714043a946178866185a1e1c01f0f6503ee24c80fa862313d41e1404d8622013215dc53f05751e0e20983b8869f0d3c3c147cd84d21e3a2a0c34f0a8106c613c81b08f8b01dc03c83048f7b051c22642f585ea14da3ddc6b908ea1aea38ec71d0df91eb600585cc82270fa408983ee86c302b41b0438187020d2a17ac06d05e9044608880548b470bfc18081df0242168a1adc35706b51da62da82c90481189636d82950d79180e13a8624866b141c41942d985e214c20e7c1cf0ac50196278863d05b21da423e833500ca1b4a015c0c900550d86052801a855f104c28d851700120dac1b08603077d045e27682ae809314b40fc8049057d045608a8117048d0a3e166870c8007000c119815d05120a3c16680f88a3f04fc43e42bb89320aec28f479385461e4a3d4c40b09221f82151c49305461c623d1c06b0695113e0f3844e8f430f4c32b479d80ee01e418145cb8016172a3ccc0090a391e4e0bf883e8f1b170c1c8478590720dc61e6866a855b124c156871886b70d6c22a42b185620dc20e8c1d102f51e0e1ba854085d30ba4130475b8b221b4a2f4c0670bd201a4134875a8843014c21046558caa219a3bdc7d70bbd1de620386c48e171c2c35647718e0a1284384476f8dae11f436c4769880e1b9204bc06d012d1d6e0c5815704c911de38486df08ee0cd2016c02b005a1d6a3afc5b50bb61a8a3abc26b048906e6147828b03d206e233cc67902e91d5636d82c90d991d0e3a186c48e970ecc08583ae8e930254015474385921b4a390c27d03ad1c7638886c88e2b05e4122460387d204e41f64191844e180a09cc139012d060e0c881828e270b74367470f859e1b62385c1710d7d1aae16486d68c7b18f428887e50fe11a7e35e87d70d7519861358248826f09b4124409b827604dc04d806685430a8414d86b28c7b1d7436b4625856a091a10ec269048d03ee10e80fa8be30ad412544f9803e0282008c0110be1)))) (q (q (q (ReplayFast.packedGroup 6 0x7c30e865302c2217c00385950b8201120f9c38d02eb128c04c4045865a1c0c383847507ba1a0c32985410efa11c4252804503661c3434d8175059a1a120dfc32d08ea115c1198235096a001c20485c1095e06fc1308471094615020aac32d08ea115c0b286df0d061874329809d07561f5c1168233046a092c12486d10a960a4c135881302aa091c14740a58e061b041b580a50dd61b7c14a87070dfa1ee411e8327013a04c61ea83bc814b1b7c14a823d014a04c437e4155840e03ac16584a5036a07ca098c6df11021eac341865300360ff2082c10502120392092c2290249013618d8321026201340aa42b780ce075a140c18b0d01099e37884a10ddd097627f84a10615071626384cf038a07942d441cf884a0fd41c4844a830302fc03941598302056435f41818d121ac4359869d03021af416486848303097435886b30d3a0604360840f0d65060600f86890cbe17e431787df08461aec16087ef0d72060428a839707ea0fe417b81ce84bb1adc03684f884331c144158700842f1a4405586e083b30b5c40d41cd84da11a20bfc43903b1020620188228017142c00582c10c7a05fc1fb83628017142c0e6833b001618e4259808105e9002e005825d0c7211cc28582b704ce0bd4036853d04320a0426b842307ee0e1c225400b84ba18e4239850b0016085a15bc63907a60f342ab82df0b99002e29e83550015099e28581cd0676099c2e5828084cf142c036821785ea0adc0bfc50b039a0cec11682dd05c60b0400f87650a52085c216817e84bb118431c417f82fe121210bc49109061bda0f0c7510141073632c850b08e618e40e681e108c219a401a85570e6e0f241e285cd08460f2c20385150ede1d442258873070e02ac17941cd88c2085c0d4845f04ba163c1e481cd072610e42a1830f09b5078631c818f03c2034c10b826683c3063c186413b831e190440581e1027600340d4831489b310d4218800c84330bbc336400b8352002c10c84d8892708bc277427384e603340f04485890a1bdc249849c890b121423e88008b9b1b9423e86e28aaf1a5423e8692872f08b43eb43558a7a12cc26b837d10750736230839309ad046e0d8868f003e17342ee85df02361c0437486f30732109c1cb411b802206c41c185110706226c08d81cd05ba1b1a0e6c1cd0aae109c1aa87ff107e178616e86328bbf06c41c1850d0e2517762e681b10706177428687530de517761c1801f0b9a14a421382808b9b06c41c1870905ea14322e5c4270ba90b8e00f82e28b7f05ac27d84048b6b0de40f2856a8b5b0e643eb42d589520b54293459d885a079c226457584e60f64076423f8456029411f44fb89d213b443a44dd8b3a06121e7c20f0f62186c303856b03ba1f6219ec22d0a9e152c2b780a30679017e440805e872f13fc1cb40658a160192068c24f01a102d61e787f080cf02d403343c787b20f1a264c3d101560eca25bc3f30f7912d6276848b879a0ec2022c3d90cd201141e041ff857201a428c4137816e04da0e8c1d103fd10ee0d4845e883b053c34b40c98192019a160c2c100da21021dbc6d909fe1b7a1c1c72d0e02141437942bb80a6013c20e82ba827b04f406a83bc86e714c409f852e86d7089c36042c18a0e1424377418389aa03343cb8182823b0b2c16682970239049628d81250a3108a6160822885e70edc19c402980520f0204dc18f026a0bcc184826f0dbe1b040c7809b061b06a4325409b81360274113884e861319640f042f38cb21dca123c4c1104a1abc1b987d88453201428c41d98876003206dc42d01b5045608a8154817b07640bd40b38a1a1c22034c0f1016608a415c806904ea1dfc05e8246816708a415c82750f1e091405981d900aa0db43bf4229857209d429f853b08e61e3c12281650e920e0c22b81aa842f04fc3f541f18dda1bbc2bf86f080d301ac1b5836d00ce02d41df406780ce01a2035c2750eda0ad410b406980d601a400641a9896e12d4006418b887210ec18a800c831309b442640ef8baa0c4421187da81db00cc42c80cd01de04cc0764157804a009c2458632824714940f8852881d30bcc00640718daa0624352402d883a18b2014c81d0ff1008621385da803b2044371400d803a1eb2005c02d0d46002c038800d00da18d43bd401d805a1a8c005807100da048c01485cb00160c24038800d08ea115c0b78243112a16b4010801d0b6a083c3b387d9094a181c0c58157058e099c3b44071805a1a8c0c584e6805b00b401485cb003e002c26482c70bee0b7444a85e90bc900b616784c88053002c34382290d4601b433883f304521a8c0368671073201c401685b503261374005802902ae13ec2f2830d044e0a543cf83b103520274139857501d113ee11486a300da19c41cc801f09cb1424132c22d09dd0906211851480e300b416385b50326055c0c5800b0ed209941868273044e0a5403881a90f3e17ba114c02d09ca148400f875e805b08a4351802d048213942ea402d84521a8c005802d058e132628184c889cb108c3ea422982ae062c3a7806d0ce2007c00583090a0a139c00684fb0bc6007444a822709de0e6427282290bdd13ee1fb877a89cb002c0ab83990f1217ba26ec3cb09b9132600f800b0a52108c354441b8dd6101c38441d583aa08b436743e7813a02dc1d886ea86cf19bc036868286c7) (ReplayFast.packedGroup 6 0xb441d802d00da1a040278031870600c2027c06d057214ec09240318362125421b85b10d9e1bcc11685ac805b015c02d802d04ea0f2419480d50f1e013c018860306be0d241f7404f84ea11940d483150c9600341248393070a180c0d2835d067100c605980bf00b100b61e4805b0d02015c06a802d0cba17c408d80510692044a016c05b00ae0354340816502f6014c0278031005a046a018c68100a6015c19480bf0d1e014408983eb07020dec21080fb035600c422b83110c51016e30783c880b3007c2f6831104f10126281801f0a4a1c4413c403b806e000400f822d0e22175416e831102560de44048834804f1714087402587320fcc2454023879a1b12000c001004a002c327400180021a0421180250c9e00ec31b801f004e008c407863f00da136432984f70e3214942948293093e0c543158215033e18bc0b282db0bc10096321801f004a18bc0ab802700460124105862a809300ec03a8636804b008c01280490c4e0f4c02c809d01c1016601d8637003e009c01287cd0e4618ca024c03b0c6e0ae415f8000807700ec319801f004a01ca01dc0010f8200ec313400180ae189c000803b0c6d0006000862b0092194c013802500ea033c31940018326016431780490002194a02cc0590c66008c013819f02ca0124329863b004a140c02d863704d2049c32780770c7e060c347862701c202741268293080e144203bc63b035a050202dc0590c6619a401180250d1e21843134059804e01243298025019d01260248633003e009c01287228093009c02c862b0046016c317863b079a067c0b2804900da18fc1cc83b1013a190c036863f004600943238669083e189c32788610cba18da02dc059003e08dc068815680b318ec036863f07e601643178399003e1f1c313827302ad016632180570c4e191c036863f007618dc02c841f0c9d016629d81fe80af0f64064404980da0fcc31f403b804600941e98860807308bc3fa403780f219ec01c803b00ae016402d80371002127403b817d0092198c00f82c1045a1fbc2ac84ef0cce0d9c1cc866b0186107c33f4079807200ec02b805900b600dc400807900f6133c23a867681bb007c3f740778092198c06e865b0c96127c0e5867b035212cc30786830792108c2ea404980ee199c02480e50cbd01de06e865b00eb09bc184404981ba196c024807501e2199a03ac04900f201dc0a183028093195c02480dd0cb601d403b878701c501263d083cb01ba196c135804901d9052e27f852882870b1c0c4412785720b6a072c2950f89037609380dd0406197a06ec0390076015c02c805b006e20040a5867f0286037424e87b70526091404e807500ee054c07286670cae1e7405b826d0cd6198c270815082a701d403b827701ca195a0a5c143013a037401c805b0076016401b8057093a01e403a80770342039432b80b70cd6052c122827704da199c331879d04a20b4c1b385050b590546169836681bb050c04e80dd016e0dc206ec07500ee195c3478737017e03720a1c1430cfe092c0a5c29305721f1433341438072016c01d8059006e015c24e824b05261edc339413180161432024c3cd07a619ac0248656824f0594450410f858a1132083c0150aaa158c2c6854f09de0e7c07c40bb8016126a01ec32509dd00ce1c68425089500c6383803108ea1c0a018c0b3008a115c22a8165064e049c01e8387020e00c436082b90066043c1ea80ba821f011405982b900661a6c0a5844d08461bac05485828177091413a8035066d00ce13b824480630c9c0b286830c3a194c0b8816b0d5e02ec19683611132152c2ad8031021e1a6c0198466821f052c07240bb8d5e08dc07f83270dd60f5414e83bd0292086c0a980bb0e6d041e19383f108120a74375403d8e0e1154193845702ca00f41f8810707f2102422886f50dd6108c3c1810f07ae19f2087c50b05720b6c087403d898e133c0f2803d08ae059417c86830c3a194c229844b0296050c18e869b00c61c342d7821108b605a436082b904ee093405b83e711461baa093c70708ae059422a804505f2007c341861d0ca604c401f834d06ae0cac1a88879105e114c267831d024e07940a8856f00c616bc108845b02d20654360854f06d21b4411880c104ad04c63838455064e115c0b280b3008a0be4341861d0ca605bc0b8816b02e61abc0e287a70ac60e1c2ae803102621bac1b0885f07621124232833900660552098c327026202740d7869b02a60f6c10d8149077106be3c080e082df115c0b280b3008a1b0415c816f00ce092a0b7c0b30d82011415c870708ae05940d7816f0d5e09d412241af88aa1bac19686c10572115c0b2850b05f2007c341861d0ca61e9c2b185670e3616cc15982c1035e13bc1ce885f0032057435781c50eae0e3436880a3051106be30e8653035e091413486d082ab039434d40b38e0e1c2437e848702aa106c27e80b282ab1c1c37e8709090e0f5422a832707720fc4052c4fd0f85011623b86fd014a1b7c02283fd064e1bac296829d0d021a6c1f88240808b1c1c02288370dea02941e683f307320ebc1d881550e0506fe21484b682c308cc2774045814a08dc28586df0a8a1c1c341861d0ca60f7415786fd05821c0c375847508ae0ff40aa81bf0fae07cc022815d02d21cac23886af093e0cfc18a84d902260f22022c39d065a)) (q (ReplayFast.packedGroup 6 0x37c05f8455065e0cb404883a70f161452048c3cd003e13bc1d8815f0122102400c816e816f013c0c18579049102c605886c6811b0f6400786d5003e19a43638181078900be087802f05fa068a01ec03d0de6021435b808d0a220fc4049c3d503fd023600786d5007a0a6c379403d8dea021435b81190de2003c36a803d0d8e024c13580b70d22053c06582450cc20a4c0468593060102de09b80b702ca05e422c81490f7d024e00786d50c121a940498691016e09b40eb4093841e0f4c0a786850c160a4c08e84cf0e6a114a01ec22d0079023600786d5013a02dc34883d30ff900f637a80850d6e0464378803d08ea1bba01ec01f001e1b5427783a50c12115401e82c900e6014404980070ad102264178330810b003c04640298a3a0a4c042400f801e1bcc01480e0801f03ac07c8029003e0224378853f001e10f4050821f08c615b2007c53f01d603e437a800f027e04cc080821f063e09bc079410181d603e401484f88113130407580f90dea099c07580f90dea003c04440f9854e05fa075c0d90dea003c07580f38baa1b1a075c02901b2007c03a80a0801f108c340842301d6036437a842b085a1bbc41b86ed0dc200a435b801f0c1203cc363822505c613bc03b811b001e015c10b40f380521adc30480f300ea1a92079c01f02e213ec22c823f0b7e123c056818281b314ec15380d881d70f3402fc6810dc100a601486ee809b14f441d817f097609c2024c7db062100a6026824f00be007c01480490ab2127c0be873081b314cc17787750019017e378804d049e21ac014c0290de90136363805f024e013406540d384d206243a8831901a6045202fc2c10de6017c40b8130809b1b1c06c818f0d4a05f429f8127009a1a443e082bb02f501360938165057209a406b819d0402013206cc6c704d2196413140b183a203640c786a502fa03ac3c887df0daa1bc401b820f0d6e02c429b819d058e096c0b281ad108903ae37980bb0d6e03ac175805f0cda1b8437783230de1036606c86f109661f7c0e280eb8de61b54376829b0f6e1bba06cc0d90daa1e4412f86f301c302ec35b40d9806e1adc0588537058e036426a869081b300dc35b84c1029e1a1418086a505261d5c065c16503e102c601b86b70c12127c25e84bf01d2003433280cb0d4a1a442208685023a182a046c0370da9022641b85e680e30894171405f80ce087414982b50f9e0ccc15e405985ca018a028c15b045e094a01bc227052a017c17c8059108e1bd416486c705820b2c16682c7047a02ec304803705f6083c10680710d4a108c29b849f01120144070857504290146263801f0c12114c21f810b00a213bc2e783a9082100de14a805f05f2016442386f5058e0c1401b8423088a110c2238537093e1332038c2fb041e083405886a4806f0b0402c82c90d8e0b2c1668227052a08f43d5805f05f2007c30486ed00e205ac0b980b102060bec07084cf032e12242b884ef08ea06e4046803681630be4304808901e60842044c3d30aea1a4202cc2c1052a0c04113823d0206017c05882ff04761eac304828909e60574090808903be168c07c858b0b1a165c028805902ee0e2c0ba405f852a089c17c801f01b21bd441b88470b22176c18082ff03ce06842bb823d00be13cc0a6814f0e7d036637880d90846040206cc6f1052a089c00f824d04461b1c164805d0f5608f43f7807304760bfc0758195010e03641094223844602ec379424d81761bcc15582230d8d040614a82270982007c05d87ab047a1bcc2ed86210dea01bc36382c90fde01cc11d82ff0202065407580870427031410985a10b0901be29c806f02fe088e111872501d109261d9874b015d06ce28284ef046a06ca123c11903210846070845081cf1ccc0a0405d85a2039c1804053844a08f411d83c30a26013c043805c807f00fc0e7887909120e3c1fa84cf0896114c0f28429029e084402985ae84830d041fd83e08463021c12a4013802e004c1da41b389de11ac2368233068a0d040d9810684531cec02d878c843716ac10840d581aa137210ac7af0d2101a615c80690a39082e2db83308413007c2ed4207894e01da101c4750dad07fe03383ba83db167c03b40e985e203a20eec0210d5d07463f2817e8397211435341c58a7a0bac29a41c380f6018a0d7c2a90f45041e03c802c8073016c0164001800200e201bc001006e041a0d2c001006e0cf20d0c037000216d20cfc03700020f3a08fc037023d0476000811c832f00dc0ee40db800200dc06d4183800200dc257416f806e19e20b3c001032d055e000820882ab00dc0008792814f000401b80a682a700042a64151806e000418340a3806e000405140f5800200dc07a4143800200dc0e1414180020bda092c00103d9006600080370031006e00080370035046e00088a28227000442f40fb806e21c2078c03700021f8202fc0370002017a076c001006e1f4a072c001006e17ca070c00102cd03560008552800f000400340cf80021542064c0010a9501ee000854e80f3000438b4077800200dc3864063800200dc2b7405b806e00042b54059800200dc2b24053800200dc0314051806e1552020c0370081013e01b8562806300dc38d402d806e1e9a014c02d02fe0d2c02b84bf031600d417682a700da09fc01883d5056e019c0148317062611740e8824a805b) (ReplayFast.packedGroup 6 0x134c0ec82d500ee15cc2a2807d0e1e037c3a986bb0a32145c0a28008810f0114070808d01070b0400f860111161b6436d86d703e61cac17082050fc60a0c0db807702361f5a02ac02b008a03841e6802b011a011407085450582134c00f81d905aa01dc40284730106184437b870f010e14a4211811106da115402a832f0376047c0a340938a820972046c04501c20b0400f86ff01260f340ec85290e5205fc21185a7095a1be430a83c107920f6405f8697083a151c181808d01c60a6414b819901e1038600f88270eb5037e1138295054a1eaa06ac47301fa115407f81148183123c016409f87320ffc3f3409985c60542046c303038e0c0203ec4a100f9021e1cc805d023e059c18083ff02060ec202ec399065e07aa029c2c9052a007c043805d00a60e841cf81cf05b204d2044c09f0182037a033c2cb052100ae015801f00ce010c07582c101a2064404680890c1a1b5c35586f70d921be414a81cb03260b640304087852a007c02e8053092617640e7823d0f66021c09a408d81e6019a044c191008603ac1d28089079602341d0839f07a6026407080d500ae1a32070c0570d2903563dc832710a20ef204cc3a501aa1b6a046c191012d02263a08191012e0e841cf80890db61b640ca86c30f7205ac0468079071e082a044c39f07421d0406a80890d9620e414a809881130e7c1d0857f03e61ee423a816b00be050403c80630b6e10a404440d58e821b343aa8625013306bc28980e0812f0b043eb408d844a1b6c00f86d901d215fc0258243091e0264267816b0282207c10d406780ce1bf4015836b0d821b7c14a823d013a1eac02283d507760554284808d00ae138a033c06710ae14041a9811c80cf05541ea8066812303dc06a401180220bfc1808091029e1a6a048c01f03ce05340484093859e1c1a015c1970055019e04b83ba8057019c015873680cf019c049814906a605e204bc139012e0ee20bcc24b02f21c820cbc0f90011065636d857f0dad014e0d7805283171a0430984bf031505be276828507c5011e42b80468223145c28d81db02de056c3938110830711c423684ab068d04f62548206806b0f5414e852d0d0200d419b836506fa0882059c1830dfa1b04059804507fa15fc15c832702ca0afc16d83d50e6e04f43404183803e215c2f5415782ae060a0c7c47b08f200b20c6c3910895062609f83c88307051402a417f89fe07640a18526827f04fc09b800c82ef146428b81450171056629f872e827305bc09c800e812f1914410809702b5051e1808039829a051c01c40f3896614e429883730a7212e42c784e681d31b6c10186d881a303cc068877701d103ce068852b0ce903460e88496809714143eb40438096010c0bb801f01d61aec28284ef07321ad430984bf062a015c0ac404b80960342021c04301e605dc35980eb0d761af435c87bb0f720c9c0bf83f107e60a7435a417f80be115c0af85f90f7208d40bf8181068a0d04003c0070b760cc20c0c4ed09d611c414383e482ff0f3419681bf0385010e27684eb02ee1acc00f85f901d61aec02186b5004a0f341f9808b02fe1f7c211851507c2069c05783450aee058403c417f81d6010c35a83f302ee1acc3ae86be808705dc0bf80430d7d05fe037824681e713b427580eb06de10940bf86bd0d760d0c1f080f307e614e435a875901d2091a0bfc6b9071a03ac21284ed09d605dc35987bb08ae133c3ec84c702be08341bb83e106b60fe40854177809a03ac06c80f30d3e1afa0bac18d087505ce00f85288233141408c400f87da003a0b7c3e9001d056e1f5800e82af105c00741558826003a0a2c415001d04fe21a800e826f10c400741358a0e0692099c7a902a9049627882188243141c1cb411d803e194208cc3990481045600b8182821700540b7410789ea1562080c26905d103e620c82c281eb174c17381e081e70fdc35f406d8df620a4356404380da003c150804281530f441d783b10152060a06cc0f901b1036e21580da81d701b400740e1844a055a066c3f30da5032e1a28341020d03162eb804f039e11fc1a084b108d502c602b869a80c308b42ec84ef0742094c03980c90b0216640c28061102a0514062408d802a007c0b9816b02e2023405886550ea61b7c368829509e61c0c31080f70bb206940e780f48163063c04d8753058e04d2046c1dd0d41017e25287ec801f0b04007403d80620d6201bc08b0461003e04686f3001e1b5401b86b7007a017c1e683d30dc21a440fc84190012073401d86c681230b3c09282fd0b1200c40de828c80bf007c01e800f0daa02442ed859100be167437082cf0c121bb4058814f0a8e0c0c14b8299034200b4197843f08a902c601e801f001e1b542ed84230d2200ec44786c6812300f400f800f0daa215c2ed405f801e1b5401e82cf003e14a400786d501220a5c167801f0c12108c216842b0886164418181e500ee03ec02f4091859e007c0fa85da811b003c36a803d059e007c14d81f70a5100f601e86ec810b062407480cd08720f1a01ec085007a003c36a86f303621d72042c00f0daa0234348814f0dea02141498301059202c2042c03d0dc2003c36a808d0d22053c1e686f50c12021423985490a3a1bc41f88453098a0c1408e8302810b00f4370800f0daa0234348814f079a021435b860908ae05943da824b013a))) (q (q (ReplayFast.packedGroup 6 0x3c00481870df500261e682c10012003c006800b03f900360008009001e186436e800d0026064c02b80a70d310026007800901d60e6411380968013003c05d800100220024384807501de1b3a004c00f0026002400584d080270004160801f0e1621d2008c227001d003600082c109da007c00a800d00221c02007c00100861afc36084d10002002c35f400d858216fc277840d05620102004c0010ac21c22000c01f001a00040618008801b0024079800d0012003c260801b0b96140436580230d921b1421383f307321f74418859d0956050c2e180c0802302b4008400d8012004c0008127001a02f40ac4013801201bc050800d8012118c000821f0a7e0e5405c80130352137c18a83930019004e097851f0791003e000853f02ee126407e81570f29002600480d900010026000800f00261c1c37e8009024e05942bf87028013007400980170dd61bf436880090d5e1c1c30e801f00ae1a6c38183fd0afe07cc3b0832d02d20b0411681210c62046c00c85d1014602d40b6842e803b004c00b801b803e1b44375839909c9005e009800f046e1c1c059870280130004007800900d2000413a82b90e2a055a004c00f000209d400980090dd6009404e878e80130024007c00f00261bf4360870700021c0c12180750d5d003e02b80130d821bf4381870708ea115c0b582430da2187434d83d3001e1bac4018017015a041408d808e802f141c008400f80261a6c36086fd0e061c1c23a845702d60ff419382430da2089430e83a5000e055401483bf0252056c007837f00fd001e1e9801f0bb200fc02583a1000d004e00986690026006c00082b9024e005c0bd81d301a60b1c160826902e6108c1e480470129006e00f80a1002f004c03a8000802706ac00980ef0d99004e160801f0866134c21380ef0d9609ec022859f01d9002600080f900d5000e16e80468003000c068802b0002008c01580088003000c0758509000603ac009800100860e6400f809f09de01f4403822500221b2a009c0010006010c075802b0c0a1b9436986c50a0a08940294001800600ac0008013010a1a3a009c0010056008c015800100130154347801f00e602fc38f40018006034400f800301d600ac16080010dc6004c364400180060004160801f01d600ac00486e50d96004e1cc82648013000c07585050a7219241f8823700120e6400983970d85004e00180eb0732141429c84c1003e13bc00b816100ba0ebc009823509020cb405480b701920534013401781d60e640098505003e13bc11a83af065a08cc03d85c703020d0c02e80c10846043c297814d093e06ca004c00301d6141429c84c1003e148401586050da61b143a180dd045a17d42778083001211cc23f8519009e0a4c16c81408013141400f84ef0742020c02880cb01ce11ac0f780c48003007c00180eb0056000430686d70df21b8c37b86c907320fcc28283b1092606fc01986ab0bea1d3401b822d0bb200240648079052e01dc0c780cb094a06d42374001800603ac284802b000603ac11b8001003e005c1cc873902c2006c13286ca80370e641f983af065a00cc23a87d7045a08d4361807b00be06fc03140178056000c07582370002007c30286e50da6007436281f300be0b240418051033e0182000c01f0db6185437386ff0d9a0e641f98505004a124c31884ef00ba0ebc000832d0b8e033c087857b0fd10026116806709960244145400189da166c0004003805600e437583cd0dfa1c0c36f861d003e0024001850507320fcc02e84ef0762006c36080170021006e04586df079a06fc1f983990a0a130411b801b034e1f2c1f080490895006e21286fd0dbe130400d814d0212043c18283010b86078c02d401b8c3a130400d814f0161006e229803d09021ed422b4011810e123c00f85bf0155000e01c80030d8200ac37586df079a024c0d386fd0012023400886eb0dfa187427585a5098200bc357809b0da202c41e6814f01121f2400d84c8811b0f340d3861d09da015c34d814f0f92029c0cd80e480231bac37e8703003e1014277822d04561b4404d80af0d5d000e1608009012600ac01c86df01621bac38186fd0ec208dc1e681a70c3a035c0a787cb07e200441cd839d074e116422a87b5003211cc01681530a3a161c149800280231bac38186fd0ec20f3400f84ef02c208b411a86d10136023435782c7019a004406a855e8157044c2778041845604541d9823908b100be1e684e9106213ac00b879b02e2010402780ab08b21fec2e4855d075a00ba066c48102c5024e2118675012502be2478171022a1162049c0390dbe1b44211801f0fb601ca024c343072202bc2be85c88073024c2808039003e0024260802b0246012436986d9019a04641e6844b0b3a08a2060c3f3079a0632049c09300921b6401c801f02960b1c0464093809200e41db811c811b19d40fd813e8093082401cc423007219d402486c28073108c01c867500921b2201cc01f00721642043c761018100e6216842b0846148c33a803900921b2a01cc4ad00ee050c01580090cea021c1e684c1009217f401c408780921b1201cc5c30ec2020c1c88038810712040e48456802f045c0564015802e005422c407d8ed617e201cc03901f6114a02ac3cd0da5011604987b8801300ac043804501c2020c02a8045058200ac0708083003e) (ReplayFast.packedGroup 5 0x44004801f0006003c1cc8007001a0054000827b0506006a00bc00b0022003400b80088023002c01180110012007c2c885db093e108c398817d0cea0072011c00b0006003c00480230732007c21383f30ea6009c00d40238012008c07780128047007c002826900ea008c3a481d6804703d40c44003801600241a980030025002e005802b01d5006613e82b68017006403280190016009401180ef0ef1002e00282690cd201d4005880f012a0f2409b810080430c9c010402b8016203a014c399012d009e160816e804b0b04098400180020492011c001083500860008258803b00040ea401b858213ba00ac0010e01004e00086ce8023000436e400f80021ba2006c0010e0900260008708800f000437d40058002001c002800f0085001e00280430176004400a8005008600241d2800d0002064c26080eb003e1254380825908ae004c0b584ed000e015c34c401380020cd438040118022001405d804280230014004800d00021c142598280801b000400280430d5a003414f8622801b000430c8701105a11fc240804f0b72010c385845901d6007c00483a5044e1764198400580020014009801b0022003400bc01f00021bec260870104b2049412e85eb04f607a41ba834f025a07b2008c00d000a005c1608081018e1a2c1608011003e183401883f7084e1f74407813d0986113a00bc001001a13043ee87710e010046160848d08021432006c001001a006c384400d801a000400d8704801b003400b802100110036006800501760004008400d802e002427c800d00421be2006c0050176000400284f903261c1400686cf003a0b0403887f3003e0b0416e81070eca014402c402188c61a0439b860f02ea04fa00ec00109f20014382800d0d9e000416087f30c320b04038801f05ba1d940a8803b00b6123c23f87af0059005e00080170e12002c000880f0e11005e00b801b8176001200cc2c107aa1cdc098874907e20eea00bc4f9002e000436e801f0041005e0008705001a172c367401381761c22008c06d0db9001600086bf0bf21ae436080050d6213e40c98011058202942438012802313e400286c10326000416086b10d7217e435f80110a1a004e287810d08160a8c160801f0062166411682dd020e0b8c02881848023000416086b10d721afc23e819105ba04ac04c40058d821ae4002800105821afc2fc801f040a036c26981330381001600082c100221acc36086b90bf21afc00f82ad09f2064c35d800b02620e8c3db835b021a00b408585bd000a057c0ae84ef03060f7c23840118d7a003427c400f81761bea006c26f0275002600480010dd202ec35a40098002)) (q (ReplayFast.packedGroup 1 0x3c01080348013004c116801a800f03ac0c58029001d000e005800101a2004c116801f0036001425980eb0732003c16f8281009a0062000c0170016) (ReplayFast.packedGroup 0 0x16000c00080d1002608b4003800501d6002c00f80090732)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2365967 : (runProg 6 (evenMask 217) (s2365967,get4 s2365967 0) p2365967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h60 h64 h100 h107 h112 h113 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have good : Claims4 f s2365967 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1163,Z2337,Z3913⟩,⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1437 29),Z2760,Z4012⟩,⟨(R u6 Z635 6),(R (R (R Z1610 u28 28) u64 64) u160 160),(R u57 Z3117 57),(R Z4160 u117 117)⟩,⟨Z900,(R u71 Z2000 71),Z3424,Z900⟩⟩,⟨⟨Z88,Z1212,(R Z2381 u112 112),Z3940⟩,⟨Z425,(R u29 Z1488 29),Z2808,Z4035⟩,⟨(R u7 Z688 7),Z1639,Z3211,(R u7 Z688 7)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u57 Z2083 57),Z3519,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1295 u28 28) u58 58) u154 154),(R u48 Z2437 48),Z3962⟩,⟨Z477,Z1526,Z2859,Z4062⟩,⟨Z739,Z1860,(R (R Z3311 u112 112) u124 124),Z739⟩,⟨(R u6 Z1065 6),(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u123 123),Z3670,(R u6 Z1065 6)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1371 u89 89) u123 123),(R u115 (R u100 Z2679 100) 115),Z3984⟩,⟨(R (R Z551 u28 28) u140 140),(R u29 Z1550 29),Z2911,Z4114⟩,⟨(R u1 Z804 1),(R u70 Z1941 70),Z3373,(R u1 Z804 1)⟩,⟨(R u7 Z1116 7),(R Z2297 u173 173),Z3866,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1174,(R u48 Z2342 48),Z3921⟩,⟨(R u1 Z373 1),(R (R u29 Z1450 29) u157 157),Z2765,Z4016⟩,⟨(R u6 Z650 6),Z1617,(R u57 (R u29 Z3124 29) 57),Z4167⟩,⟨(R Z924 u51 51),(R u48 Z2013 48),Z3443,(R Z924 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1225 57),(R u48 Z2386 48),Z3944⟩,⟨Z434,Z1493,Z2815,(R Z4043 u117 117)⟩,⟨(R u7 Z701 7),Z1698,(R (R Z3234 u64 64) u191 191),(R u7 Z701 7)⟩,⟨Z998,Z2124,Z3546,Z998⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1319 u89 89) u122 122),(R u48 Z2450 48),(R Z3970 u117 117)⟩,⟨(R u107 Z504 107),(R u29 Z1535 29),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4070 u114 114)⟩,⟨Z751,Z1880,Z3318,Z751⟩,⟨(R u6 Z1074 6),(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u123 123),Z3696,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z309 71),Z1402,Z2704,Z3990⟩,⟨Z574,Z1566,(R u57 Z2924 57),Z4121⟩,⟨Z849,(R u70 Z1949 70),Z3380,Z849⟩,⟨(R u7 Z1124 7),(R (R Z2323 u105 105) u125 125),Z3898,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1184,Z2354,(R Z3929 u117 117)⟩,⟨(R u1 Z382 1),(R (R u29 Z1454 29) u157 157),Z2770,Z4023⟩,⟨(R u70 Z667 70),Z1623,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u70 Z667 70)⟩,⟨(R u115 Z942 115),(R Z2034 u36 36),Z3470,(R u115 Z942 115)⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1232 57),(R u107 Z2419 107),Z3948⟩,⟨Z443,Z1500,(R Z2831 u51 51),Z4048⟩,⟨(R u71 Z720 71),(R Z1715 u36 36),(R (R Z3259 u123 123) u125 125),(R u71 Z720 71)⟩,⟨Z1003,(R (R Z2140 u58 58) u170 170),Z3598,Z1003⟩⟩,⟨⟨(R u70 Z278 70),Z1333,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3976⟩,⟨(R u107 Z516 107),Z1540,Z2889,Z4076⟩,⟨Z760,(R u6 Z1918 6),Z3323,Z760⟩,⟨(R u70 Z1089 70),(R u60 Z2239 60),Z3752,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1407,(R (R Z2725 u49 49) u181 181),Z3998⟩,⟨Z579,Z1578,(R u60 (R u57 Z3000 57) 60),Z4136⟩,⟨Z860,(R u7 Z1967 7),Z3386,Z860⟩,⟨(R u7 Z1130 7),Z2329,Z3903,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1198,Z2372,Z3935⟩,⟨(R u65 Z405 65),(R u29 Z1484 29),Z2794,Z4030⟩,⟨(R u70 Z674 70),Z1634,(R (R Z3206 u122 122) u125 125),(R u70 Z674 70)⟩,⟨Z963,(R u57 Z2070 57),Z3500,Z963⟩⟩,⟨⟨(R u6 Z256 6),Z1277,(R u107 Z2425 107),Z3954⟩,⟨Z466,Z1520,Z2840,(R Z4056 u114 114)⟩,⟨(R u71 Z727 71),(R u100 (R Z1848 u99 99) 100),Z3292,(R u71 Z727 71)⟩,⟨(R Z1027 u5 5),(R (R Z2164 u105 105) u122 122),Z3635,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1348 u155 155),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3980⟩,⟨Z528,(R u29 Z1545 29),Z2907,(R Z4097 u117 117)⟩,⟨(R Z790 u112 112),(R u6 Z1924 6),Z3351,(R Z790 u112 112)⟩,⟨(R u70 Z1102 70),(R u107 (R u100 Z2258 100) 107),Z3823,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1418,Z2756,(R Z4006 u117 117)⟩,⟨(R Z602 u5 5),Z1587,(R u57 Z3110 57),(R Z4149 u114 114)⟩,⟨Z882,(R u7 Z1978 7),Z3415,Z882⟩,⟨(R u71 Z1153 71),(R u48 Z2333 48),Z3907,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1168,Z2339,Z3914⟩,⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1439 29),Z2761,Z4013⟩,⟨(R u6 Z644 6),(R (R (R Z1612 u28 28) u64 64) u160 160),(R u57 (R u29 Z3118 29) 57),(R Z4161 u117 117)⟩,⟨Z903,(R u71 Z2004 71),Z3425,Z903⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1213,Z2382,Z3941⟩,⟨Z428,(R u29 Z1490 29),Z2809,Z4037⟩,⟨(R u7 Z691 7),(R u1 Z1647 1),Z3231,(R u7 Z691 7)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R Z2086 u43 43),Z3522,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z271 70),Z1307,(R u48 Z2439 48),(R Z3965 u114 114)⟩,⟨Z480,(R Z1528 u93 93),Z2862,Z4064⟩,⟨(R u48 Z743 48),Z1866,(R (R Z3313 u112 112) u124 124),(R u48 Z743 48)⟩,⟨(R u6 Z1067 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3689,(R u6 Z1067 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1372 u89 89) u123 123),(R u115 Z2680 115),Z3985⟩,⟨(R (R Z552 u28 28) u140 140),Z1552,(R u57 Z2919 57),(R Z4116 u114 114)⟩,⟨(R (R Z814 u49 49) u145 145),(R u70 Z1944 70),Z3375,(R (R Z814 u49 49) u145 145)⟩,⟨(R u7 Z1118 7),(R Z2299 u173 173),Z3868,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1176,(R u48 Z2343 48),Z3922⟩,⟨(R u1 Z376 1),(R (R u29 Z1451 29) u157 157),Z2766,Z4017⟩,⟨(R u6 Z651 6),Z1618,Z3158,(R u6 Z651 6)⟩,⟨Z929,Z2014,Z3445,Z929⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1226 57),(R u48 Z2390 48),Z3945⟩,⟨Z437,Z1494,Z2820,Z4044⟩,⟨(R u7 Z704 7),Z1699,Z3247,(R u7 Z704 7)⟩,⟨Z999,Z2126,Z3547,Z999⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1320 u89 89) u122 122),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3971⟩,⟨Z506,(R u29 Z1536 29),(R (R Z2883 u64 64) u184 184),(R Z4072 u117 117)⟩,⟨(R u48 Z752 48),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3319,(R u48 Z752 48)⟩,⟨(R u6 Z1076 6),Z2223,Z3697,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z310 71),Z1403,(R (R Z2721 u49 49) u181 181),Z3993⟩,⟨Z575,Z1567,(R u57 Z2925 57),Z4122⟩,⟨Z854,(R u70 Z1950 70),Z3382,Z854⟩,⟨(R u7 Z1126 7),(R (R Z2325 u105 105) u125 125),Z3900,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1186,Z2361,(R Z3930 u117 117)⟩,⟨(R u1 Z383 1),Z1481,Z2771,(R Z4025 u114 114)⟩,⟨(R u70 Z668 70),Z1626,(R (R Z3183 u58 58) u190 190),(R u70 Z668 70)⟩,⟨Z951,(R u100 Z2043 100),Z3472,Z951⟩⟩,⟨⟨(R u100 Z187 100),(R u57 (R u29 Z1234 29) 57),(R u107 Z2420 107),Z3949⟩,⟨Z453,Z1507,(R u115 Z2837 115),Z4050⟩,⟨(R u71 Z721 71),(R u100 Z1730 100),(R (R Z3260 u123 123) u125 125),(R u71 Z721 71)⟩,⟨(R u29 Z1013 29),(R (R Z2141 u58 58) u170 170),Z3603,(R u29 Z1013 29)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1344 u28 28) u155 155),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3977⟩,⟨(R u107 Z519 107),Z1541,Z2898,Z4091⟩,⟨Z777,(R u6 Z1920 6),Z3325,Z777⟩,⟨(R u70 Z1095 70),(R u60 (R u48 Z2242 48) 60),Z3756,(R u70 Z1095 70)⟩⟩,⟨⟨Z315,Z1409,Z2753,(R Z4001 u114 114)⟩,⟨Z580,Z1579,(R u60 (R u57 Z3003 57) 60),Z4138⟩,⟨Z863,(R u7 Z1968 7),Z3388,Z863⟩,⟨(R Z1132 u151 151),(R u48 Z2330 48),Z3904,(R Z1132 u151 151)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1200,Z2374,Z3936⟩,⟨(R (R Z417 u89 89) u105 105),(R u29 Z1485 29),(R (R Z2802 u114 114) u117 117),Z4031⟩,⟨(R u70 Z676 70),Z1635,(R (R Z3207 u122 122) u125 125),(R u70 Z676 70)⟩,⟨(R (R Z972 u28 28) u148 148),(R u57 Z2072 57),Z3501,(R (R Z972 u28 28) u148 148)⟩⟩,⟨⟨(R u6 Z257 6),(R (R (R Z1291 u28 28) u58 58) u154 154),(R u107 Z2427 107),Z3957⟩,⟨Z468,Z1522,Z2841,(R Z4058 u117 117)⟩,⟨(R u71 Z729 71),(R u100 (R Z1849 u99 99) 100),Z3294,(R u71 Z729 71)⟩,⟨Z1057,(R (R Z2166 u105 105) u122 122),Z3641,Z1057⟩⟩,⟨⟨(R u7 Z287 7),Z1353,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3981⟩,⟨Z538,(R u29 Z1546 29),Z2908,Z4098⟩,⟨(R u1 Z795 1),(R u6 Z1925 6),Z3352,(R u1 Z795 1)⟩,⟨(R u70 Z1103 70),(R u100 Z2264 100),Z3824,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1424 u124 124),Z2757,Z4007⟩,⟨(R (R Z627 u69 69) u93 93),Z1595,(R u57 Z3111 57),(R Z4151 u114 114)⟩,⟨(R (R Z894 u81 81) u114 114),(R u71 Z1988 71),Z3417,(R (R Z894 u81 81) u114 114)⟩,⟨(R u71 Z1155 71),Z2334,Z3908,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1170,(R u48 Z2340 48),Z3917⟩,⟨Z368,(R u29 Z1440 29),Z2762,Z4014⟩,⟨(R u6 Z647 6),(R (R (R Z1613 u28 28) u64 64) u160 160),(R u57 Z3122 57),Z4163⟩,⟨(R Z921 u51 51),(R Z2005 u99 99),Z3427,(R Z921 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1220 57),(R u48 Z2384 48),Z3942⟩,⟨Z431,(R u29 Z1491 29),Z2810,Z4039⟩,⟨(R u7 Z694 7),(R u1 Z1649 1),(R (R Z3232 u64 64) u191 191),(R u7 Z694 7)⟩,⟨Z980,Z2117,Z3524,Z980⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1317 u89 89) u122 122),(R u48 Z2442 48),(R Z3966 u114 114)⟩,⟨(R Z496 u43 43),(R Z1531 u93 93),Z2875,Z4066⟩,⟨(R u48 Z746 48),Z1869,(R (R Z3315 u112 112) u124 124),(R u48 Z746 48)⟩,⟨(R u6 Z1069 6),(R (R u107 (R (R Z2220 u99 99) u105 105) 107) u123 123),Z3690,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1373 u123 123),(R u115 (R u100 Z2683 100) 115),Z3986⟩,⟨(R (R Z553 u28 28) u140 140),Z1553,(R u57 Z2921 57),(R Z4118 u117 117)⟩,⟨Z845,(R u70 Z1946 70),Z3376,Z845⟩,⟨(R u7 Z1120 7),(R Z2301 u173 173),Z3896,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1178,(R u48 Z2345 48),(R Z3925 u114 114)⟩,⟨(R u1 Z377 1),(R (R u29 Z1452 29) u157 157),Z2767,Z4019⟩,⟨(R u6 Z653 6),Z1620,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u6 Z653 6)⟩,⟨(R u115 Z931 115),(R u48 Z2019 48),Z3446,(R u115 Z931 115)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 (R u29 Z1229 29) 57),(R u48 Z2392 48),Z3946⟩,⟨Z440,Z1496,Z2821,Z4046⟩,⟨(R u7 Z706 7),Z1701,Z3257,(R u7 Z706 7)⟩,⟨Z1000,Z2135,Z3548,Z1000⟩⟩,⟨⟨(R u70 Z276 70),(R Z1321 u122 122),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3972⟩,⟨(R u107 Z510 107),(R u29 Z1537 29),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4073⟩,⟨(R u48 Z755 48),Z1905,Z3320,(R u48 Z755 48)⟩,⟨(R u6 Z1077 6),(R u60 (R u48 Z2235 48) 60),Z3706,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z312 71),Z1404,(R (R Z2722 u49 49) u181 181),Z3994⟩,⟨Z577,Z1569,(R u57 Z2928 57),(R Z4133 u114 114)⟩,⟨Z856,(R u70 Z1951 70),Z3384,Z856⟩,⟨(R u7 Z1127 7),(R (R Z2327 u105 105) u125 125),Z3901,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1187,Z2363,Z3931⟩,⟨(R u65 Z396 65),(R u29 Z1482 29),Z2776,(R Z4027 u117 117)⟩,⟨(R u70 Z670 70),Z1630,Z3198,(R u70 Z670 70)⟩,⟨Z952,(R u100 Z2049 100),Z3488,Z952⟩⟩,⟨⟨Z188,(R u57 (R u29 Z1235 29) 57),(R u107 Z2421 107),Z3950⟩,⟨Z457,Z1518,(R u115 Z2838 115),Z4052⟩,⟨(R u71 Z723 71),(R (R Z1744 u97 97) u114 114),(R Z3262 u123 123),(R u71 Z723 71)⟩,⟨(R u29 Z1019 29),(R (R Z2142 u58 58) u170 170),Z3613,(R u29 Z1019 29)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1345 u28 28) u155 155),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3978⟩,⟨Z521,Z1543,Z2901,Z4093⟩,⟨(R Z787 u112 112),(R u6 Z1921 6),Z3327,(R Z787 u112 112)⟩,⟨(R u70 Z1099 70),(R u107 (R u100 Z2251 100) 107),Z3816,(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1412,Z2754,(R Z4002 u114 114)⟩,⟨(R u29 Z590 29),(R Z1581 u93 93),(R u57 Z3012 57),Z4139⟩,⟨Z866,(R u7 Z1973 7),Z3390,Z866⟩,⟨(R u71 Z1142 71),(R u48 Z2331 48),Z3905,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1204,(R Z2377 u112 112),Z3937⟩,⟨Z421,(R u29 Z1486 29),(R (R Z2804 u114 114) u117 117),Z4032⟩,⟨(R u70 Z677 70),Z1637,(R (R Z3209 u122 122) u125 125),(R u70 Z677 70)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u57 Z2074 57),Z3505,(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1292 u28 28) u58 58) u154 154),(R Z2432 u112 112),Z3958⟩,⟨Z469,Z1523,(R u115 Z2849 115),Z4059⟩,⟨(R u71 Z730 71),(R u100 (R Z1850 u99 99) 100),Z3299,(R u71 Z730 71)⟩,⟨(R u6 Z1060 6),(R (R Z2167 u105 105) u122 122),Z3661,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 Z293 7),Z1365,(R u115 (R u113 Z2624 113) 115),Z3982⟩,⟨(R (R Z548 u28 28) u140 140),(R u29 Z1547 29),Z2909,Z4100⟩,⟨(R u1 Z798 1),(R u70 Z1938 70),Z3353,(R u1 Z798 1)⟩,⟨Z1110,Z2276,Z3825,Z1110⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1426 u124 124),Z2758,Z4008⟩,⟨(R (R Z632 u69 69) u93 93),Z1601,(R u57 (R u29 Z3112 29) 57),(R Z4152 u114 114)⟩,⟨Z898,(R u71 Z1993 71),Z3420,Z898⟩,⟨(R u71 Z1156 71),Z2335,Z3909,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1172,(R u48 Z2341 48),Z3918⟩,⟨(R u1 Z370 1),(R u29 Z1445 29),Z2764,Z4015⟩,⟨(R u6 Z648 6),Z1614,(R u57 (R u29 Z3123 29) 57),Z4164⟩,⟨(R Z923 u51 51),Z2011,Z3441,(R Z923 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u29 Z1223 29) 57),(R u48 Z2385 48),Z3943⟩,⟨Z433,Z1492,Z2814,(R Z4041 u114 114)⟩,⟨(R u7 Z695 7),Z1693,(R (R Z3233 u64 64) u191 191),(R u7 Z695 7)⟩,⟨Z990,Z2122,Z3545,Z990⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1318 u89 89) u122 122),(R u48 Z2444 48),(R Z3969 u117 117)⟩,⟨(R Z500 u43 43),Z1534,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4068⟩,⟨(R u48 Z749 48),(R Z1874 u5 5),Z3317,(R u48 Z749 48)⟩,⟨(R u6 Z1071 6),(R (R u107 (R Z2221 u99 99) 107) u123 123),Z3691,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1374 u89 89) u123 123),Z2703,Z3989⟩,⟨Z555,Z1565,(R u57 Z2922 57),Z4119⟩,⟨Z847,(R u70 Z1947 70),Z3378,Z847⟩,⟨(R u7 Z1122 7),(R Z2302 u173 173),Z3897,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨Z35,Z1181,Z2348,(R Z3926 u114 114)⟩,⟨(R u1 Z379 1),(R (R u29 Z1453 29) u157 157),Z2768,Z4021⟩,⟨(R u70 Z664 70),Z1622,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u70 Z664 70)⟩,⟨(R u115 Z933 115),(R u48 Z2025 48),Z3469,(R u115 Z933 115)⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1231 57),(R Z2408 u43 43),Z3947⟩,⟨Z442,Z1499,(R Z2829 u51 51),Z4047⟩,⟨(R u71 Z717 71),Z1710,(R (R Z3258 u123 123) u125 125),(R u71 Z717 71)⟩,⟨Z1001,(R (R Z2138 u58 58) u170 170),Z3550,Z1001⟩⟩,⟨⟨(R u70 Z277 70),Z1322,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3975⟩,⟨(R u107 Z513 107),(R u29 Z1538 29),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4075⟩,⟨(R u48 Z758 48),(R u6 Z1912 6),Z3321,(R u48 Z758 48)⟩,⟨(R Z1079 u150 150),(R u48 Z2236 48),Z3746,(R Z1079 u150 150)⟩⟩,⟨⟨(R u71 Z313 71),Z1406,(R (R Z2723 u49 49) u181 181),Z3997⟩,⟨Z578,Z1570,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),(R Z4135 u117 117)⟩,⟨Z858,Z1958,Z3385,Z858⟩,⟨(R u7 Z1129 7),(R (R Z2328 u105 105) u125 125),Z3902,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1194,Z2365,Z3932⟩,⟨(R u65 Z399 65),(R u29 Z1483 29),Z2793,Z4028⟩,⟨(R u70 Z673 70),Z1631,(R (R Z3205 u122 122) u125 125),(R u70 Z673 70)⟩,⟨Z957,(R Z2061 u112 112),Z3491,Z957⟩⟩,⟨⟨(R u6 Z255 6),Z1269,Z2422,Z3953⟩,⟨Z463,Z1519,(R u115 Z2839 115),Z4054⟩,⟨(R u71 Z726 71),(R u100 (R Z1847 u99 99) 100),(R (R Z3263 u123 123) u125 125),(R u71 Z726 71)⟩,⟨(R u29 Z1022 29),(R (R Z2143 u58 58) u170 170),Z3632,(R u29 Z1022 29)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1346 u28 28) u155 155),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3979⟩,⟨Z527,Z1544,Z2906,(R Z4095 u114 114)⟩,⟨(R Z789 u112 112),(R u6 Z1923 6),Z3328,(R Z789 u112 112)⟩,⟨(R u70 Z1100 70),(R u107 Z2253 107),Z3821,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1413,Z2755,(R Z4005 u117 117)⟩,⟨(R u29 Z599 29),(R Z1586 u93 93),(R u57 Z3106 57),(R (R Z4148 u114 114) u117 117)⟩,⟨Z868,(R u7 Z1974 7),Z3412,Z868⟩,⟨(R u71 Z1144 71),(R u48 Z2332 48),Z3906,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1207,(R Z2379 u112 112),Z3938⟩,⟨Z424,(R u29 Z1487 29),Z2806,Z4033⟩,⟨Z682,Z1638,(R Z3210 u122 122),Z682⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u57 Z2081 57),Z3517,(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z263 6),(R (R (R Z1293 u28 28) u58 58) u154 154),(R u48 Z2436 48),Z3961⟩,⟨Z474,Z1525,(R u115 Z2850 115),Z4061⟩,⟨(R u71 Z732 71),Z1852,Z3305,(R u71 Z732 71)⟩,⟨(R u6 Z1063 6),(R (R Z2168 u105 105) u122 122),Z3663,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 Z294 7),(R (R Z1370 u89 89) u123 123),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3983⟩,⟨(R (R Z550 u28 28) u140 140),(R u29 Z1549 29),Z2910,Z4101⟩,⟨(R u1 Z800 1),(R u70 Z1940 70),Z3372,(R u1 Z800 1)⟩,⟨(R u7 Z1113 7),Z2281,Z3854,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1427 u124 124),Z2759,Z4011⟩,⟨Z633,(R (R (R Z1609 u28 28) u64 64) u160 160),(R u57 Z3116 57),(R Z4158 u117 117)⟩,⟨Z899,(R u71 Z1999 71),Z3422,Z899⟩,⟨Z1158,Z2336,Z3910,Z1158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2365967 ok2365967)
