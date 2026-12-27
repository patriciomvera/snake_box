import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2476516 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 8707709976289488486564) (lf 188024407965718) (lf 141303419347121)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 12819161239) (lf 69825364451359) (lf 14093884496544902398014)) (node (lf 14832345243) (lf 68723570810909) (lf 130857454813350) (lf 3178785)) (node (lf 125905692598437) (lf 125907840344261) (lf 68726792429613) (lf 3359083))) (node (node (node (lf 6198790635083801870468) (lf 12080021521) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 122610379350227) (lf 15168323762)) (node (node (lf 152834129723415) (lf 14631370842) (lf 152834129723415) (lf 152834129723415)) (lf 1515689) (lf 1585320401457348688) (lf 17249067261)) (node (lf 6375858207) (lf 16980091037) (lf 16712016073) (lf 3211569)) (node (lf 11745419427) (lf 129207314784459) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 918828892453732484) (lf 16643981329) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 53332555816989) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 8302034753247350751392) (lf 17248952545)) (node (lf 10625756950164884652048) (lf 17114325151) (lf 1630370142700273771) (lf 3547567)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 132507192090831) (lf 3391869))) (node (node (node (lf 270353) (lf 138548666662936) (lf 270353) (lf 270353)) (lf 11363464596172608782372) (lf 123709890977949) (lf 1711436586065559612)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 195720318328868) (lf 3326221)) (node (lf 15235113123) (lf 17248542897) (lf 1071985919098699946) (lf 3440987)) (node (lf 3020251173) (lf 123709085573321) (lf 62129856946281) (lf 10201636888)))) (node (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 136903761928345) (lf 9445818464107210014896)) (node (node (lf 3557007381) (lf 136351522422836) (lf 3557007381) (lf 3557007381)) (lf 104465954029718) (lf 123710025195679) (lf 141304358887647)) (node (lf 12684861589) (lf 12685107373) (lf 1908841) (lf 3227941)) (node (lf 8412490009117514285188) (lf 1026932878649892996) (lf 139104396091627) (lf 3309933))) (node (node (node (lf 368657) (lf 1638417) (lf 368657) (lf 368657)) (lf 62125695672361) (lf 121510733373595) (lf 2039929)) (node (node (lf 711652314142883974) (lf 16107765872) (lf 711652314142883974) (lf 711652314142883974)) (lf 16711622825) (lf 123710025212121) (lf 141304358904033)) (node (lf 14966595743) (lf 1564735) (lf 132506789388489) (lf 3424565)) (node (lf 57728185999399) (lf 1679437) (lf 9298240007368016167084) (lf 3506547))) (node (node (node (lf 1302673) (lf 17046683665) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 68725718605901) (lf 8389615707)) (node (node (lf 7969822190145161560200) (lf 139653010145376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 9445746396616225063072) (lf 3416479)) (node (lf 15100813471) (lf 140200551866543) (lf 131407546245323) (lf 3375445)) (node (lf 102816082665643) (lf 14966989007) (lf 16175194287) (lf 3506557))) (node (node (node (lf 1319057) (lf 13423149096) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 139103322218653) (lf 141304224522429)) (node (lf 981871590655615122) (lf 855787295844221098) (lf 128108474179749) (lf 3260687)) (node (lf 55528357437477) (lf 12685025441) (lf 62129722712109) (lf 3375457)) (node (lf 7315234853) (lf 132505178579145) (lf 13577312605488510992464) (lf 1638533)))) (node (node (node (node (lf 1351813) (lf 16107233392) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 136354006106264) (lf 9445818463007429755056)) (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119913) (lf 140202699612319) (lf 140754603065566)) (node (lf 1302559) (lf 103916399665309) (lf 66528037642281) (lf 3408169)) (node (lf 1368103) (lf 1044953874766045380) (lf 130307900350669) (lf 3342703))) (node (node (node (lf 1286289) (lf 15033171985) (lf 1286289) (lf 1286289)) (lf 132503030849709) (lf 999920078253867210) (lf 1693419988264484920)) (node (node (lf 18143619768329) (lf 123159932829786) (lf 18143619768329) (lf 18143619768329)) (lf 16711622837) (lf 141302345490649) (lf 141304224751841)) (node (lf 12819095703) (lf 1564859) (lf 128108474212521) (lf 3309881)) (node (lf 89464347826477860678582280) (lf 14027432139) (lf 9298240007367613317292) (lf 3424633))) (node (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 6510321693) (lf 8523833403)) (node (node (lf 1270046982769180699) (lf 138553766936676) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 94905178124558541550665770) (lf 1925347) (lf 3547567)) (node (lf 8264866511433774596240) (lf 12819341497) (lf 130307900137643) (lf 3490133)) (node (lf 129205167038635) (lf 16040845519) (lf 16040943823) (lf 3408255))) (node (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 846777897163571364) (lf 1826911) (lf 140754468700348)) (node (lf 2214830101) (lf 855786745484361882) (lf 1044961022799544484) (lf 3162391)) (node (lf 1315106069726691365) (lf 17248493745) (lf 68726792478797) (lf 3490145)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 13577312605488242360368) (lf 15704563818)))) (node (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1558312547588472923) (lf 203417839386674)) (node (node (lf 810733704834072708) (lf 131953878499386) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515701) (lf 1144037465621381278) (lf 140203706269886)) (node (lf 2080595991) (lf 12685058221) (lf 15638241449) (lf 3522857)) (node (lf 11745435815) (lf 1044953874766045320) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 1679493) (lf 15704342545) (lf 1679493) (lf 1679493)) (lf 16174686381) (lf 999919527894007962) (lf 140754200363224)) (node (node (lf 119307817394327) (lf 136354072559706) (lf 119307817394327) (lf 119307817394327)) (lf 12416524441) (lf 123709890961569) (lf 17249050849)) (node (lf 1318945) (lf 1564847) (lf 136904835670185) (lf 3522875)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 69826438324271) (lf 3539321))) (node (node (node (lf 1695919) (lf 125354526933016) (lf 1695919) (lf 1695919)) (lf 33538661834773) (lf 8389369885) (lf 2072701)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 195720318353509) (lf 3195149)) (node (lf 11476983971) (lf 12819308721) (lf 1071986469458690250) (lf 3424599)) (node (lf 129205167022243) (lf 1513262256791060496) (lf 17114718415) (lf 3539327))) (node (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 846777897163456660) (lf 6510338079) (lf 2089087)) (node (lf 6241624093) (lf 68723570860085) (lf 15638225063) (lf 3490073)) (node (lf 99517413499043) (lf 1153025970829459616) (lf 62129722662957) (lf 3424613)) (node (lf 15906250925) (lf 14631461010) (lf 132507192107185) (lf 17046741118))))) (node (node (node (node (node (lf 1335429) (lf 12080701492) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 136904298930377) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 104465954128038) (lf 8523603999) (lf 14093884496544365527102)) (node (lf 10805813397) (lf 11658617006051033448476) (lf 15571108006) (lf 3211553)) (node (lf 125906229469349) (lf 112163609419908) (lf 110016382146554406048989228) (lf 3391851))) (node (node (node (lf 7379382255801213173892) (lf 12080783412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 122610379350171) (lf 8523817079)) (node (node (lf 10268893331) (lf 15034024032) (lf 10268893331) (lf 10268893331)) (lf 1515673) (lf 1585320401457348640) (lf 141304358969585)) (node (lf 10805829787) (lf 139100905971885) (lf 16712016041) (lf 3309873)) (node (lf 1368227) (lf 129207314800843) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 253969) (lf 16644186232) (lf 253969) (lf 253969)) (lf 1482931) (lf 6241869901) (lf 1153058409375531192)) (node (node (lf 7969822190145161576596) (lf 131956428636256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399027) (lf 9445746397716005191840) (lf 9482770506747171700960)) (node (lf 88521357631641) (lf 12819325103) (lf 13355992209000642732074) (lf 3178833)) (node (lf 1400875) (lf 15906611405) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 401425) (lf 139648178307096) (lf 401425) (lf 401425)) (lf 11363464596172608782356) (lf 139103053766861) (lf 14020088513050138345532)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276715) (lf 128108474425541) (lf 3162383)) (node (lf 8338730055520019054755) (lf 17248542881) (lf 1941613) (lf 3490139)) (node (lf 7315234859) (lf 132505178595529) (lf 62129856946257) (lf 11275378728)))) (node (node (node (node (lf 89070240841860) (lf 15033491552) (lf 89070240841860) (lf 89070240841860)) (lf 4228243495) (lf 136354476007624) (lf 8892402629997261095088)) (node (node (lf 1243022086335823893) (lf 138550545711156) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 104465551376534) (lf 140202833862863) (lf 141304358887615)) (node (lf 14832345237) (lf 12685107357) (lf 66528037642341) (lf 3309861)) (node (lf 8412526037914533249156) (lf 119311039013061) (lf 132507057873101) (lf 3342701))) (node (node (node (lf 630801) (lf 1638545) (lf 630801) (lf 630801)) (lf 11215841098488869093392) (lf 122610245066955) (lf 206716307161192)) (node (node (lf 1253401) (lf 16644636792) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 123710025212113) (lf 17249067249)) (node (lf 10671579287) (lf 69823216705583) (lf 132506789388457) (lf 3473717)) (node (lf 89462576903014139050622984) (lf 6241787981) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 1433745) (lf 17046839422) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 68725718605853) (lf 8389615675)) (node (node (lf 1269787) (lf 128658162139236) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 1876195) (lf 3449251)) (node (lf 10805813401) (lf 140200551866527) (lf 131407546245291) (lf 3391829)) (node (lf 129204361732267) (lf 16040730831) (lf 140203907735759) (lf 3539325))) (node (node (node (lf 1450129) (lf 119858042454056) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 1008927827197264028) (lf 139104127525053)) (node (lf 1286173) (lf 855787295844221082) (lf 130307497435301) (lf 3293455)) (node (lf 55528894308389) (lf 17248526513) (lf 68726792478821) (lf 3408225)) (node (lf 7315365933) (lf 132506252353741) (lf 13577312605488510992432) (lf 14630821978)))) (node (node (node (node (lf 1613957) (lf 16644104312) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 1117015867454455960) (lf 1007735)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119897) (lf 1144037465621479630) (lf 140754603065534)) (node (lf 2214846487) (lf 139100906021045) (lf 16175145189) (lf 3424553)) (node (lf 19730382887) (lf 972891882211803272) (lf 130307900350637) (lf 3375473))) (node (node (node (lf 1417361) (lf 15033573472) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 999920078253867162) (lf 206716307046456)) (node (node (lf 10330320810210796666888) (lf 125358956118106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973658265) (lf 123710025113761) (lf 17249050873)) (node (lf 14966579351) (lf 12819325103) (lf 136905372803273) (lf 3359035)) (node (lf 89464347826477860678565896) (lf 13758980293) (lf 1957999) (lf 3449251))) (node (node (node (lf 1695879) (lf 13423018008) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 68725987057741) (lf 8255266907)) (node (node (lf 1270064574955225115) (lf 139653278580836) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 94905178124558541550665754) (lf 1859747) (lf 3383707)) (node (lf 11208532131) (lf 12819341489) (lf 131407411962059) (lf 3539285)) (node (lf 102816082649251) (lf 1071978771065200842) (lf 16040943791) (lf 3441023))) (node (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 846777897163571348) (lf 6510338139) (lf 1153060608667254972)) (node (lf 4093911069) (lf 1548349) (lf 1062975421309026468) (lf 3227927)) (node (lf 1315106070263595045) (lf 17248493729) (lf 68726792478765) (lf 3514795)) (node (lf 15906218155) (lf 8855446076609906966672) (lf 13577312604388730732592) (lf 16107217008)))) (node (node (node (node (lf 145137145610249) (lf 10201735192) (lf 145137145610249) (lf 145137145610249)) (lf 12819226795) (lf 12765696389844770185242) (lf 1859795)) (node (node (lf 810733705035423876) (lf 136351925076026) (lf 810733705035423876) (lf 810733705035423876)) (lf 12416622761) (lf 1144036915530023070) (lf 141304359002361)) (node (lf 4228112411) (lf 12685058205) (lf 16712081641) (lf 3162411)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 1417373) (lf 15704662122) (lf 1417373) (lf 1417373)) (lf 16174686377) (lf 1810525) (lf 140754200363192)) (node (node (lf 119309428007063) (lf 138553095848026) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 141302345474257) (lf 141303956250849)) (node (lf 53328528793625) (lf 1564831) (lf 9150666052578913616040) (lf 3277117)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 1648379043718709294) (lf 3187075))) (node (node (node (lf 927837191354318982) (lf 128653061865496) (lf 927837191354318982) (lf 927837191354318982)) (lf 29140480991253) (lf 105181121531399715726917660) (lf 68726792364093)) (node (node (lf 120407060603027) (lf 139653681234026) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 1603340847951945764) (lf 3244301)) (node (lf 12013854883) (lf 12819308705) (lf 1071986469458690218) (lf 3490135)) (node (lf 837765199746654370) (lf 1513271052884082704) (lf 17114718383) (lf 1106053))) (node (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (lf 12819308711) (lf 69825498701855) (lf 69826438225983)) (node (lf 10805813403) (lf 68723570860077) (lf 16040927399) (lf 3162395)) (node (lf 125905692565667) (lf 1153025970829394080) (lf 68727060930637) (lf 3457381)) (node (lf 12684992677) (lf 2785372) (lf 141303419363505) (lf 1105937))))) (node (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 123709622395033) (lf 132506789224625)) (node (node (lf 1946361877) (lf 128654940913716) (lf 1946361877) (lf 1946361877)) (lf 104465954128022) (lf 123710025195727) (lf 14093884494345342271550)) (node (lf 12684894365) (lf 11658900734477227884572) (lf 15973810342) (lf 3277089)) (node (lf 125906229502117) (lf 125357748953220) (lf 110016824868412175078228012) (lf 3441003))) (node (node (node (lf 7379454313395251101828) (lf 12482723857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 121510733439179) (lf 991351)) (node (node (lf 10671562903) (lf 15302459492) (lf 10671562903) (lf 10671562903)) (lf 2039993) (lf 1585320401457250336) (lf 141304358969569)) (node (lf 10805829783) (lf 139100905971869) (lf 15638012073) (lf 3375413)) (node (lf 1433767) (lf 119860593524939) (lf 139104127590573) (lf 3424627))) (node (node (node (lf 385041) (lf 16912449553) (lf 385041) (lf 385041)) (lf 12550840499) (lf 8389369947) (lf 8523849851)) (node (node (lf 7969822186296669536392) (lf 136354475212896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 9445746397716005126304) (lf 3219847)) (node (lf 10805829789) (lf 12819325087) (lf 1630363545496281130) (lf 3211601)) (node (lf 1342104577880981547) (lf 8707854109071898132676) (lf 17114734831) (lf 3441021))) (node (node (node (lf 663569) (lf 98967321215016) (lf 663569) (lf 663569)) (lf 11363446580124630417428) (lf 139103053766813) (lf 1711436585126035516)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 130307766132933) (lf 3211535)) (node (lf 1351717) (lf 12685090993) (lf 62129722712165) (lf 3195229)) (node (lf 4094042157) (lf 132506252353743) (lf 62129856913489) (lf 12080685108)))) (node (node (node (node (lf 1122437) (lf 15301927012) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 123159866572952) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 1515577) (lf 140202833862815) (lf 141304358756543)) (node (lf 14832607389) (lf 16980091067) (lf 62129454227497) (lf 3211559)) (node (lf 8412526040113556504708) (lf 128107132035269) (lf 132507057873069) (lf 3285391))) (node (node (node (lf 630813) (lf 14630469649) (lf 630813) (lf 630813)) (lf 11216124826914795126800) (lf 122610245066907) (lf 1693419988264484920)) (node (node (lf 18143619768341) (lf 16913072252) (lf 18143619768341) (lf 18143619768341)) (lf 12416622761) (lf 141302345490653) (lf 17249067233)) (node (lf 12819095707) (lf 69823216705567) (lf 136904835899593) (lf 3506485)) (node (lf 89464347826477860678582308) (lf 7315529805) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 1466531) (lf 6510321741) (lf 8523833451)) (node (node (lf 50031738724379) (lf 131956697071716) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 15772459235) (lf 3482023)) (node (lf 15100813469) (lf 17114325167) (lf 130307900334283) (lf 3424597)) (node (lf 102815948431523) (lf 14966972619) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 1712273) (lf 123156577386536) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 1135028616763637916) (lf 140754468831452)) (node (lf 2214830107) (lf 855787295844155546) (lf 1062977070778040516) (lf 3326223)) (node (lf 55528894341157) (lf 17248526497) (lf 59930565189709) (lf 3440993)) (node (lf 11879686315) (lf 132506252353737) (lf 111225344864161882050265136) (lf 15033475168)))) (node (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 1794139) (lf 974899)) (node (node (lf 702645114753925252) (lf 125356808634426) (lf 702645114753925252) (lf 702645114753925252)) (lf 66524279021593) (lf 1008928926708908190) (lf 140754602934462)) (node (lf 4228128799) (lf 139100906021037) (lf 16712016101) (lf 3457321)) (node (lf 11342766243) (lf 1044949476249731208) (lf 139104127639757) (lf 3408241))) (node (node (node (lf 1679505) (lf 15301640209) (lf 1679505) (lf 1679505)) (lf 16174686383) (lf 999920078253801626) (lf 141303956185305)) (node (node (lf 10330428900450345582600) (lf 128657491050586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614280873) (lf 141302345490593) (lf 141304224686305)) (node (lf 14966841503) (lf 12819325087) (lf 136905372803241) (lf 3391803)) (node (lf 128104984289445) (lf 14832738507) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 68725987057693) (lf 8255266875)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 94905178115550791936065562) (lf 15772442787) (lf 3227913)) (node (lf 11476967587) (lf 12819341473) (lf 131407411765419) (lf 3359063)) (node (lf 129204361715875) (lf 1712209) (lf 140203773485263) (lf 3473791))) (node (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 828761849185206420) (lf 69825498701915) (lf 139104060407996)) (node (lf 4093878293) (lf 33539064504365) (lf 1062977070777794724) (lf 3277079)) (node (lf 99517145063587) (lf 855787295642878112) (lf 68727060930661) (lf 3375461)) (node (lf 11879686309) (lf 8855446076609906933904) (lf 141303419363565) (lf 16644087928)))) (node (node (node (node (lf 145138219352073) (lf 11274616849) (lf 145138219352073) (lf 145138219352073)) (lf 16040452267) (lf 12765696389844770185242) (lf 1859763)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 1843297) (lf 141304359002353)) (node (lf 6375596059) (lf 16980091061) (lf 16175145161) (lf 3195179)) (node (lf 1384615) (lf 120410416455883) (lf 132507057823917) (lf 3506545))) (node (node (node (lf 1679517) (lf 16107044881) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 6510321755) (lf 140754200232120)) (node (node (lf 119309428007061) (lf 139652607492186) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 123709890896033) (lf 17249018097)) (node (lf 53328528777241) (lf 2089151) (lf 1925227) (lf 3277119)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 16175194347) (lf 3219847))) (node (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 33538930286613) (lf 123709890977997) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 1603340847951945764) (lf 3260685)) (node (lf 15235080355) (lf 17248542905) (lf 1071986469458493610) (lf 3359067)) (node (lf 1053937981860438178) (lf 114912858317001) (lf 9372026984762365821102) (lf 1089553))) (node (node (node (lf 14161240211) (lf 13423247412) (lf 14161240211) (lf 14161240211)) (lf 12416508055) (lf 8523604059) (lf 14093884496544902529118)) (node (lf 10537361557) (lf 68723570860061) (lf 16040878247) (lf 3195163)) (node (lf 125906229436579) (lf 1153025970560958624) (lf 68727060930605) (lf 3506533)) (node (lf 15906218149) (lf 22817767444) (lf 132507191877809) (lf 1187975))))) (node (node (node (node (node (lf 1335431) (lf 1638535) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 136904298930329) (lf 9445818464107210014928)) (node (node (lf 3556974613) (lf 131953475846196) (lf 3556974613) (lf 3556974613)) (lf 101167016493206) (lf 140202833862875) (lf 115457101795695841518534718)) (node (lf 14832378013) (lf 12685107381) (lf 15973761190) (lf 3195173)) (node (lf 6641602578041397330052) (lf 125358017388676) (lf 132507057873125) (lf 3457387))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 62125695688745) (lf 121510733439131) (lf 1040503)) (node (node (lf 10671546515) (lf 15705112682) (lf 10671546515) (lf 10671546515)) (lf 12416524441) (lf 1585320401323032608) (lf 17249067257)) (node (lf 12819112095) (lf 9298010295745849426076) (lf 136905372803301) (lf 3391797)) (node (lf 1384489) (lf 128656686547147) (lf 9298240007368016167116) (lf 3473779))) (node (node (node (lf 148437157003280) (lf 16912621692) (lf 148437157003280) (lf 148437157003280)) (lf 12148170915) (lf 6241869853) (lf 8389615723)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 9445746397715736690848) (lf 3350935)) (node (lf 10805829785) (lf 17114325179) (lf 1630370142700265514) (lf 3342673)) (node (lf 1342130966160048171) (lf 14027448523) (lf 16175194319) (lf 3473789))) (node (node (node (lf 1187977) (lf 102265856147496) (lf 1187977) (lf 1187977)) (lf 11363464594523139899412) (lf 139103322218701) (lf 141304224653533)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 130307766132901) (lf 3244303)) (node (lf 29140078370853) (lf 17248526521) (lf 68727060930667) (lf 3318163)) (node (lf 4094009381) (lf 123709085556937) (lf 62129856716849) (lf 12483338298)))) (node (node (node (node (lf 1220741) (lf 15704580202) (lf 1220741) (lf 1220741)) (lf 7449600047) (lf 136354476007576) (lf 9445818464106941382832)) (node (node (lf 99516071190675) (lf 13423296570) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 140202699612367) (lf 140203773386943)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 66527500738601) (lf 3227943)) (node (lf 8412526040113757855876) (lf 128107668906181) (lf 139104127639781) (lf 3309935))) (node (node (node (lf 1207006484530167824) (lf 14630920282) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 11879702701) (lf 120410684874907) (lf 206716307161144)) (node (node (lf 31337759301653) (lf 17047289982) (lf 31337759301653) (lf 31337759301653)) (lf 12416622745) (lf 123710025212065) (lf 141304224751857)) (node (lf 14966579355) (lf 1432179320012783646) (lf 136904835899561) (lf 3522869)) (node (lf 89464347790445215167578120) (lf 7315628109) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 1302663) (lf 98966247473176) (lf 1302663) (lf 1302663)) (lf 1466515) (lf 8389402717) (lf 8523833435)) (node (node (lf 50031738740763) (lf 136354743648356) (lf 50031738740763) (lf 50031738740763)) (lf 94902964506261946789871642) (lf 15369789603) (lf 3514795)) (node (lf 15100813465) (lf 17114325151) (lf 130307900334251) (lf 3473749)) (node (lf 129204227498147) (lf 16040714443) (lf 17114718443) (lf 3383707))) (node (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 6936804533563976614036) (lf 1135030266232406172) (lf 140754468831420)) (node (lf 6241361947) (lf 846779546229620890) (lf 1062977070778040484) (lf 3195157)) (node (lf 1315079681447624741) (lf 12416589985) (lf 59930565189677) (lf 3473761)) (node (lf 11611234469) (lf 8265082710607389065360) (lf 13577312605488510795824) (lf 15301910628)))) (node (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 52233044189211) (lf 1007667)) (node (node (lf 810731505810817156) (lf 128655343566906) (lf 810731505810817156) (lf 810731505810817156)) (lf 1405154423310975000) (lf 1144037465621479582) (lf 1153061708313116862)) (node (lf 6375612447) (lf 139100906021021) (lf 15638241481) (lf 3506473)) (node (lf 11342766243) (lf 1044953874296242312) (lf 139104127639725) (lf 3441009))) (node (node (node (lf 1417349) (lf 15302008932) (lf 1417349) (lf 1417349)) (lf 11879686313) (lf 990912328639266970) (lf 141303956054201)) (node (node (lf 88520954929301) (lf 131956025983066) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 141302345474265) (lf 17249050865)) (node (lf 8191210140627843104918) (lf 17114325179) (lf 132506789159081) (lf 3440955)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 31339638579221) (lf 8389369933) (lf 8255135803)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124557991190806554) (lf 1876069) (lf 3178765)) (node (lf 15235063971) (lf 17248542909) (lf 129207851638955) (lf 3408215)) (node (lf 129205167055019) (lf 62128917192781) (lf 140203773485231) (lf 3506559))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 8523620447) (lf 1153060608667254972)) (node (lf 6241361941) (lf 33539064504349) (lf 16040927459) (lf 3424537)) (node (lf 125905424130211) (lf 1153025970829459632) (lf 62129722662989) (lf 3391845)) (node (lf 12685025453) (lf 14698569875) (lf 132507192107217) (lf 16912523388)))) (node (node (node (node (lf 110512261243017) (lf 11275477032) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 1558312547588464666) (lf 1728691)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (lf 16711622837) (lf 53332690051153) (lf 141304359002337)) (node (lf 4228112407) (lf 16980091053) (lf 16175145129) (lf 3309867)) (node (lf 11745419427) (lf 129206509478091) (lf 139104396091597) (lf 3539313))) (node (node (node (lf 1679533) (lf 16107315312) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 68725987057755) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 125359358771296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 9445746397716005191888) (lf 17249018081)) (node (lf 10625473221738958618640) (lf 17114325167) (lf 61030211084331) (lf 3350935)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 140203907735787) (lf 3375485))) (node (node (node (lf 139273) (lf 136349643374616) (lf 139273) (lf 139273)) (lf 31339638464533) (lf 139103322218715) (lf 1711436586065690684)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 195720049893412) (lf 3293453)) (node (lf 12013887651) (lf 12819243169) (lf 1062978719843958954) (lf 3391835)) (node (lf 1053944579064430763) (lf 123709085573325) (lf 1974385) (lf 1187973))) (node (node (node (lf 7748434236364146507923) (lf 119858847760436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819259543) (lf 6376087583) (lf 14093884496544902529086)) (node (lf 12684861595) (lf 68723570810925) (lf 15973810402) (lf 3277083)) (node (lf 99517413531813) (lf 1153024871049330848) (lf 68726792429645) (lf 3539301)) (node (lf 15906349229) (lf 2785300) (lf 132507057856689) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p2476516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c18682ea9397092c14289c986ce0baa4e3c62f138b260434049c3863a0a641bc49c184760df24dfc31305d526f612582849377189431749b984860a7c14247158d9a1c524dbc6190e4a1f3c3d049b58b4a01024d9c52313630aec31d49af8b8a1a4a4d6c7af13571f0c3e049a98d7e18e24d3c97f0e492696158863a93470cdc47e49a188ea1a024cfc24305320a124cec6ab06f925ee4bd8714933708ec1bf49998b6614024cbc6d10e5d265618f80409327090c14d82868d9f1b3c3a849918d6618f24c7c3ff131b1dec3cd874e93171d444c4c7730e59261e3e1874a930b0ad431f498392621caa4c0c7ad12ff1f3c3e6497d8f621ecc3cb497b8f361ed2387c7ab0e1d25e63598977854a18ea4bac2d10e671b4c39949738d4219b24b8c58f0cdd25be3ac87b30fa525b615886bd0c7525ae14c896492d3132c28b850292cf1714307493f927e1c9a4b2c31d06fd258e121829f050d2586350895f863a19ba4aec24105f209824adc3bf008125261da894892b313c427783c10b3a01024abc4f109de0f041c1495583b215824a9c5650a8525460cb85230a05253e2de8560929b188c33f494b8ad6150249bc5410f7e1a8e3e787808d171a8c34842e389a6002a16ec2dd1182193446482e30d1624961a386989213056428342e385ba230432388c70c9a2324419865311621a2c405892506920b8a480c3b7086d1a2e16e88c10c9a2324345880b1066194c45885db12491a2e48082dd118219344648647118e194c4588833101624dc3458909079e10d416d867092930edc33649478c3e0b7c219493785ba230432688c90c8e231c350869492130d2c1a4805a92032424129880b0fda2402484c2dd1182191c46386531162118c41987ed08ca010418a880b12120ba417581cd01ca002a484c90905ba230432388c70ca622c423188330fda119402083150c9a23244058349124a24dc177842701ca202c3f6800b128b134c3104943899e18824a0c777127f1f0c3d7493d90ae021c4404937839a0b94486843892130b744608647118e194c458846310661fb42328041062a193446484291265154604083fc85c71a8434942dd926e231c1868937118e242416e85510cea24dc17188c6927710ec1fd493785ba24240eb81d903a220cc40587ed0c8a192446488b107460e84486800b00b6010449b80e504a60d2c08682ea85c7242416e855503ae0744419880b0fda0ed402084651162193c46486a10d261a441a582e292730bac09a8432926f24240eb81d91066202c3f686450c9223244588925001624d6072843292230cd417542e3879a016a16ec90903b2202c3f682dd05c6187c48688b10c9e23244888933868e0baa498c6cd0ef524a648f87549227142427f49118fda202c48481d905c601f400542e392120b8c173892685c7244c48482dd122210e4458864f1192192446382e31252199c348492f8f5e24b6364874b07f524a6489891589a21562489c911087222c432785cf11910b8e17186750a961a62171c2e30cea153c310491185ba24240eb81d903a22444458864f0c92232446389291256244c48a868d0ce1245648481d905ba202c3f6891505d524ae2a586890cdd24a630e854f0cde1a3417549138ab2199c34982e30c412446419880b0fda10dc49288c90c8a231c488846500810b7648481d703b220cc40587ed05c2244c46482dd118e1924458890d08722496248848f00b50b7648988c912120b7441987ed12422494493c4d10c41249630d89238b9e156248fc6d30e91244e48482e103b20744419880b0fda191432788c711620c5c020891188c610dc486c3f70015242641987ed1212243430d861d05de244c48888c90c8a193c46388b1062e0c5421b891d88c60102488c9131212243430e82ef05e2186c419880b0fda0d2c1a4891100b6157449088c70c9222c4247843892272424486861d05de0bc4419880b0fda244c464834b0692016c1cf83a3123d2436484880b0fda24744058833121a232449289110ac2156c48487ed1242231c32488b10746016c1a48922924b2434464890910161fb41a58923922e0bc2490c31711fd247e4588649118e0c5c18a8040921b2424419880b0fda191432788c711622434489891d85de245e128891584a6002a489c645118e0c5c48a490d8abe23fc18b846505de187c21b49099066202c3f6890901fe245c07180e5121a246448888c90c8a245446388ff122524662ad856103fe0edc0204917922e242641987ed1212039412980d911620ba43248919118e23fc48dc4d10ab52426419880b0fda243448480e301ba002c12882e91232156c2b088ff0746231c02d8645123524263f6880b1162193c464800b04a2242248dc34911912466096883310161fb4111805b0baa0f3c46489130c8a193c46388b101ba23fa48bc8b10c920c34463491590661fb4322864f118e22c418a83a10081244e419880b0fda157c2ae84d50016039406f88b10c9e2324488c5d70baa016a487c6e50d8b00bc36286d8921b1354005490b8a16136a484c34705d1241e34d8690920b1ebc364877709b1240e37187bb0e852406128800a91ff165c2ca804091fb091418382ea91f7187447848f98dca011a47bc65d11eb1b2c3e248f3832e140a478c19d0a0523be285862c91db092400548eb82ea09d2474c6250c59) (ReplayFast.packedGroup 6 0x2c063e286cb0ef2138257fc83b0376293441988470c8e136c3bc86cb0f8a2ade227865c8f03211c01a803309ae16bc41d8ab71096188c3c08af79436136a3c0c6230c8e01b403585090a16143c41f881f0c1616cc3c08ae980d6019c1468a44956f135c57485090a162ada574c06b00d2136c3bb86c90f5e18cc146833d06e9104e57486a108252bce28586331563250426d441389ae02ac3938ae9156200d4019866f0ce216ac55485c50a3a1a442548412956300d4019869b0cde2ac42d54ae983762ad4574872715e62bdc57c867095fb068c2834afb8346140a528c06d00ce14245284af9806a00c42354af7837602ac3938ab515d22bcc0268049006a00c43ef809500ea01c41d3849908712bce579882f15eb117c3384af3882a020426b806d00d2019c0268049006a1f7c1c3882b0936131421d83fd0e9e1b343bd84db15e314241ca4aef8e922bb63698aeb8eba1062574cae90d66210a574c84b00d6019c3118ae90eee1b243d7862f0c560a542848a8695d32ad40dd84e0956b02ac41d856b0aca211c41f8ab50d5e1ad42074ae7874e10e255ac83b0aca20fc0558a630a3a146c2084aaf8d3a19ba393c83b156a15ac423831d156a2b8c42182f3010206ec411829304d21c9c36487af0c6620ec2b2883f0a122aba55acae310860bcc04081bb156a208c14982690e4e1b245424ab585e609b41358ae509b61de436587c5063a2ad2572c06b00ce142428781c1103d2b8e56784d715c301b4033803515bf1f7c415838707292b762da862715492b6e22783fd15b327ac3314ad790362b56204882a95a7146c41f4ac99056100c41941bb9592210c0dd82bb0562207c0b58822837720ec0b281bb0d922b244218ad315aa207c0b588230dda209c32a87d115ae18ec35f86a71066212c56c86bd107d2b662da8aa495af2b24567884295ab01ac0338ad495a72b24421816500d6019c569882302d6207c15d8ad58a460702569c2b115a123d647a877895a301ac034862710960cf4353837c959f14844154ac983761b243d78ac8959b0a641bf4ac982ca01ac03386251592207c315850903822b2e14689ba9593143c3154ac78d3a26ba55ec24304e12aee1218274956b2ad441d41bb8e960fec41d874b0eee06ec40f816b10462af4421850f157629ec423883308762ab426c883f0ac62b1635a866c9577059424e840f053a2aea561c5630ce923b612388ec958315b426c4abf80621f7c13882790492025255ec1bb103e05ac411874b02ca0a7c55dc24315730ffc040827494c701b403585630aca298a55bcaa9107d2ad64238ab38c8e15ac32f4ab18a362aa254dc69b0cd906ee3bb8165107601ac0338a9b033a06ea557c06d00d6158c2b586110d6e211a556c5651557142c26c4a9b8a12147c54d490f921e011a554c06d00d600d401985c5154616bc3054aa780d601a452e40838106098a552c4770cf92a8e036806b0d3a259a550c52510552a7e12d83fe953b10f41fd4a9b907e2a662b284d8952f18c454ac7ad0f431b4c3d086188daf1b5c0174a9380da01ac284850b14c52a464158405151f29d440d4a8d8a3a20aa545c06b00d20a34198837495130a4c4dd4a87948e207a542c7af13752a0e4d689ba91ef23dc3d84a81866e0dea53fc08707f929f6149862e8f0318bc3d686d30f02252a53dc56b09b129e63d78a778d921d2c53ac08707fd29ce526884294e31ebc364874b07fd29be40d8a6d880a20aa535c56b0cb929a61fd874b0d92299e3d7862a94cb0a34179837e94bf297c3db4a638c2220fa530c50b107d297e36783fc94bb0cf41be4a5b810e098a52cc6470ace295e32e8a558f8a294e365874d07f529461ca882a949f11bc526c403105526364c683fa8f1f011c2dd86eb0ece1e3a4c1c16b149a260c26d4a4d8c2a292e043816b051e0992524c3b3070d27c61f589f0948f0a84522c19d037d2656190899494870ef41dc84ec948317240d08500947f0a841414a3b947628f623385a30cd928ee4da866d0cde11a44ca4a398786010423485ae946f0efc1c14a35877e0e1a519c8a910d214344524a318b92183a517c033006a01b42d78610944f288c2d185a5144d28b63f4882b145128ae26584f09453288c2d0859f144f24740208a25864219c2511c66d0cde0c7c48ec4651239288619e8694943f10142634a1d863a09ca397c5c509fd1b4639786d10c59286e4a0862a94331f4c4e8862a942f11cc2514a15930e1eba509c1fb0081284615b863c941f134427f4a0d8cba282e4bf87be934f269c33e4a098da61f344f347598f661d6239ec7cf0ea90cbe023832f0dd21e3439e4a0787be0f12502c4cd0c411bc637887bb0e01280e15689c093370ab44cd46d18da21ee2376c245060e09c2363c0470d8e1bb2500c9f70cf927fe239841a93fb039417849fb8b3601024fcc31d0ce11c6636887188e271ecc38949f792fe1dd24fac77509bd27ce2cf861093e3166c30849d38b3e274a4f7c33d133d27b647a872893d723d43a649bd866226f24f4c19d0a0124ce125893293cf11dc313868093cb275438849e38bb21a424f0c97f0ed1277e10f805a93bb1b2c3b6491f923e1f324edc51b0c712766158863c93af1f0c39349d58f861dda4e9c5a100811be63b986f893a31b2c3d846fb8f761bea4e7c53913091bf63de86fc939b)) (q (ReplayFast.packedGroup 6 0x57c2d985cf1096189c23b867d0ca2140c4138153122e2dba0afc4d10a0218d40af47558e9a00c401a865908dd1d36567806d00ce20ac366c403073119a63d9874c8c6f173c348427b959e09ec4c7463582a6243213dc4ad017609ec30d861d15ce132c41b80bd0c6a293c3668ad700d2019c3348637017e1d5440d4a5194a2197231ac27b099618d2528c8f509b509ee13d8a4f806200d452747798f661de213dc7df006a2db413d8b4d155220dc209838714a109ee5b6804b009a09ec34d85dd09fd2dbe486862084f702ec5b6863b0096013428184ff0bba09ec34a4ad78c761b3414f8823010e2b5a5b6c5150c6b18d441b4ae7809a00d417184d115cd1bde3d986f696af1a9c31e415f8c42156c0af8b5695cf01dc5734b6b8c9a19fa5b4c04900622d6612780e696a7132c57cc2430c4112b605d806d00d200c401a843b105e2be4235846d098e1ad45a98b59107e212c421862309592d9e34e85c50d212d963278b64931f01b44c74b658c562d8e4c0867c966301ac034832916612c5e2d98b16931f019c4c74b6180da01ac2b1856b0c1616f441d4b5f95da19725aec6250c4e210c352884a96b7132c27f44ad80d6019c5ad862b0c5e1424288828d09592d6e23e84a98f5a1f3c25447998f361e625acc6b1098d2d5e48b81da96ab145c4154b538d3e131a5a8c2490c412d362cc806d00d61abc29386109313132c0c1851909e11d463a8898904c52be657c8b4d14e525960358069056225925a7c00907f12d3657c84b7006200d421d846d08461b225a5c5290c211b9e3738046969323dc3154a6f8a2613b2211ca6f0526108c411496780da01ac2848966968f1ebc5a2c7c30ebe10625a1c29906e92d063508a208ee31dcc3b84b3f8c8e159c32e4b3d81ca2b9a59dc56509b52ce63fe87df122d2cde2658836966b059426d4b338d4e01ac034833d16630a941be4b2f8c960be43304b2d813a1002595c3470d252bb657687be8f271f343e787929653282c3304b27941619f2210c06d00ce14242104b2593561daa591c06b00d21a8452e4b2184960ba258fc16b09bd2c7612582ea8ccf01b4035860f0cce182a58bc06d00d61abc28d860e961b19345864b0f8ac61362585c08704c92bae3eb8aa78d9e0fea4b5c08709ef297c31844a98c9e2baa211c06b00d225aa05dc04d009202ec254849884d7090c17540bb806a00c405d846f090e11b205dc0bb049a1ff43ef824f001502ee1358049009a12a424a8423163a1a84310892709960b8c41b80bd00fe02ec27b89dd867a1a4a05dc8370d4200d40198aa90b5619bc18e882313ba103c05d8aa693bb1b3431d8087161d18d62848634895b291440f42e38ffa1f7c17144a9895212b2364c92f137512b62568b1710862c2c21d89dd10361b243128ae98c5618bc284874b852a2ba440f46c980d601a43d786c90e961f041fe808710460a641be837f06620bcc18e8827108e192c3304b1d895a2c5c4218b0b08760134024849913ba206c58c89bb0f5e1b243a58b1b87fa021c4f78822963301ac034828d14b92776312806d00d2019c06380c1051a02041fe874b0d921ebc3188509131d12b60268049006a00c425684990d4211ba3d8c9dd0f612c5e0268049006a00c458a84ad09321a6c2374b15854a18f2589c2f30cc12c460b58268961f0aac40d4b0b813a11c421d8b0f1616210a587c06d00ce00d43ef882b073214b41c3839296171894569c6d3080110861cd882a84d70134024803500621084236849b08d61a7c1358ad295ff1004572c73d0f592b4e5698ae500d601a41bd4ae58d1e186c13d850695a701ac034837e95930ff43a586c90f5e18ba3aac081010e1d3e139882284d7108401a803108d612a42368049009a126c34f874f0c3e11c421d833d04d61dec56446d38eaa1b4c3a483fa95931a4c0368067051613ec4c7c39910551dee02487fd00f202a2135c06900ce1ff43ef826b131e030403c800a84d701a40338a1110861894135829d019109ae034806701020ff41358749018e1b4c04e877a94c70aac31e498f80621f7c03a80988ef71d54200474f801210841fc44139592212c313883b0c9a18d40dd84d700da01ac23b8a01107e104c26d87750da61f343a7860f0b662b923a7c83b0c9a01b4035803500661abc33e85af0b66182a365c43b098918d60dd883b0c6a211c323856b09b61de436587c51056100c55b88328c6b06ec41d863509b6159456946358c6a14cc41546358c6a00cc26b80350b5619b421d898c8d9b06ec41d84d7006a00cc415840310662c3c4c786350a6620fc2d5856509b61dec366874f07fa10ec227866d108d263e587883b1616263c34d88470ad62bfa4c7cb0f037620ec531898f09b52c3e26b850916162aa4284883f0a1a207c035806705522912585c82b080620cc41d884b0c9a189c23b8b07161620fc586c5b50cf92c2e0dd883b08260ffc3a786cd0ef61382584c3f701cd2c1e3e686d316071d241ff4a018aca16d450084da95bb193456e4ae58c9a2a92209c56b14c61abc42340bd8826206c56a88430826206c04080bd09ae01ac03387fd00661f7c55a85090a1e2b9440f81bf02a60634047800a956b18943c0ca710c551c9e365874d07f9104e0dd8727156a104c42387811606210a582c2b50c752c0e41d81bb149a20cc323844f0cba) (q (ReplayFast.packedGroup 6 0x192432388b4982b305460cc8db0ad6234a60bc12f01cd305626c88d2817b02f441b4c03980623542b588cc95af004456b4c138022003c13a4c1189aa125e12386208927125c02b8492981f014c0278498981b192c322889e981704cc0544c098a1a14444674c0784e609e41238188980b019c0124c038ace15d44654c0190ea226c4448815119d2ffe324864b112128ee11e81f9139b07b42ad48178c962cbc32e85751105205617c864b0aea20144f6865e9027005c00c8288902300f4073480f8022003c13c480d8032141a405c5590ffa16c2404c7c302b20a0a3fdc1550ff5201e28888e8900b05ac4ae480384ea09cc0fd81889003148431f47ff8a5a18fa3fec55903e615823fdc1ef030d1fde35c8a3a80171fcc00547df8fee1fea3e7c7ed0f9d1f0e3fa87c28f7b1fe43de47bb8fe21eea3d9c7e90f651eae3f287aa8f531f843d447a78fde1e9a3d2c7e30f491e8e3f387a28f1b1fac3c647db8662273202dc7df00b51dce3ef87728e7f1f7439f4015801a0052012c00d00490086006802080470034011401b80be006a00ec05f0039016e3ed805a800f001c02d4005800a016a005c81100151fee40a800a8f9f202c00547c39026002a3dec81700151eee407800a8f67201c00547ab9006002a3d4c7ff00151e9e406800a8f4b200400547a3900a002a3c6c80900151dce3fe800a8e7f1fec005405180a2002a027c04f0015006600c800a802b0054005405380a6002a00bc017001500be39f802e808f1e3402346dd8f1a1b72384c7ab0e111bce3d586f28dab1eac36a47658f7a1d9238ec7bd0e391c1e3de87068ddf1ef4377471b8f761c6a374c7b30dd11d7e3e187a28ebb1f0c3af47358f861cd23a0c7cf0eb91ce63a087388ec71dcc3b1475b8ee61d6a30cc7a90c311ba63d286188dc31e9c30c40478dd2011a017c6e1005d1b6e36d802e8dbb1b74017495589aa25525c9c627172528063268a00945b1adc5164bfd8c5e231257fc62715fd2d963118b6492d70a4c4b54b3d87ee2cf2514c6b714511d563138754945f01ac51749cb868e272a5fdc6230c5926c629789b096eb09345ba4ae185462b824dfc245137d259e34e89669483134c520422d80c608b24a7c4d1129d04fe030813e828301840a0422b80c608aa1ecc06507b12546269895087b701941ed4bf98c8a25324a5c64712952fde3598ba4971b0ab45c649658d6625921f7c06d07dd28de0098a36946b004c51a43f580da0fd21c2c0130709009600a802487e701b41f943f180da0fc204bc00f012d025600780948133003c04c423d80d608f2010c0150041008e00a802282a301a40a840a9802e02a21c1c0130705026e007809a831f00440c7438780260e1a1c4c01307110636008818c831300440c4418b8022062a0c3c011030d2e2e0348b8a97eb0ecc1d34a49802629225f9c52f0c7d2fc6266859109dd2e261988b8897df007c0634bed874610c25f5c3a30abd2fa623e868097cf131425f814f08212f962c4866e97c70ca44f34be187a20f243074bdf8c120f2c3084bdd930226ea5edc3a309a217442ac4bd989a2141a4f0c01f07311e6e4f084a48f0f1e6c3c347c18f8218ba5ebc97f0cf92f5623b8b0c97a7007c0644bd18322140a5e7c54b09dd2f363d6897f16191ca63d98728979706042774bbb8f5e1e0e3e187828dcb03ec1bc46d98c8a2efc02386e50f7a1b645dd85730ae200ba3e0c7c10f5d2f262c5858d00812f1e0e882e8978b03dc3304bc383e607725e0c48b0d2d2efe22a8bbd860219825ddc65f0cba0c0417f8453005d2ee623d86808ecf03dc13146df805e1d9c36f4bb78c8e2ed62b3865e976718241de860e97632c345d7ca0b167d2eb60a6837a9757191432f4ba983ae0ba25c8c16517210f761ee8394974f24143154ba5861a19ba5d1c7010dc71eec3718046974304e41ba46eb8ece1bac023415b82b605641744b9f8b6613fa3c9c7930bd52e763248b9b887e19725ccc62b172f1ebc3bbc7c30eee137a5cac5d109fd1f063e187c10cbd2e4e57f862a896b12d41ba4b918ac613d2481c903008d2d9623a8b64971f07641744b8d83061bb25c5c12301f605425c4c2a1170f092c5bb4b858d820fb43074b8388ee10025c0c04116ff0e042764b7d85e20ba407f891896f70c1c1ba49fb8ac617ca2d4c59d13f5169e2d3803f0b512de6323895296ef06741414b7583460a2a5b9c03d007616aa5b8c4cb0a0503ce3e2876d08aa198407984a295f7134c57d4b6f8c26185c317893f04c12db6233846900812d361b3835705052b9e13a827102120252570c33b014a0a124abc95715af004c27843ef877a0fba3d1c7a30c31277e00c89de955317341a48692954b0d3c34a4a6b9026016a4c7c98f14d6212c41b815f10861424285850f107e207c2e28aa909a227a2535c667108e057c42188370c4a10ec3228a690a12142c41f8b6114ad199e0af8843106e189425680bb0876117c419898f0a12142c41f8b670cce212c2d985bd08ee20ec3268a4f95d619f24c7c15f1086245e312843b14d11bd602380a10dd21e3437a490d84820982476c34705151f363238a6a8eab1914552474d8c8a197231ac24b0515057e0af8acf15c109ee3ef87fd11d9057e13d8acf0e9a20cc26884ad009600cc3ef87fd08761d54423858f09de0fec3a487cf0f9a) (ReplayFast.packedGroup 6 0x23fc3374caf879a2fd2655ccab05a532b62de84fe99571ce43ec4c95992a29fa654c451089a1b12653c29118a309046284ca5851e262a651c13f094d32865b1862c99330a443174c9189e213b4640c1fd030d2f365e6862a98a30bd40b3826096b7064c0d8408b98c630fc0458b5b1176231c445884510ee239c21e824118aa1a04196832b1926238c148862f0f5e1edc4c3877107fa021c6284b5b98c6324c5ad88e510f231644464b5b992630fc6318c8119222d6c4328881111221fc442843d19321f4c3e887d70eb227443ae8771080226ec20d84a3052a1bc264cc67d161a16cc44385990c12132c64c4b5b98c630fc6498c8116b5327e4bf8c9e96b709046318c5518c62d6a64fcb9f0cf9326628084ef0472323e0d1818696b72d6c33e4c818a123264440888910fe32045b288850b66323a64cc5090482327c64c8c9d1189327e28488b9193b2a543154c998482315428486810cfa0cb419585b3191e144c64c8517193716d44534c99887a237441e862b0f6e25ac3b88c50991f13342c785590cda19bc4a48c8e992f0ff464ac7a10e91324e28a8976992313342c7866d0cde13b41df8c8f821a11aa646cc550cf9322e4b7867c99130af43214c878b663216265851509fd320e28885b516c932062848b650b6a144c4434b5b8b662d6a63fc4cb09d931f62898b5a8117124c160808a98f7089c2f84c79865a0cac4874c778c3a0a1263aca090f5931ce28d863a98cb09046324c6f8a12136a636c09d0509319662a89e6968f04e41be490780ca018425247eb91fe2654337408b81160ca43f5890716822272577c2ab081218f2483caef168e31d44838c650cae21ac45c816b18e531965a38c6f08e631b2483cc650cae195445d8907116931d645f8473116531965a3824118ea11cc4358c65117531d612088c710da31960b58c6495df2bbc32b8655116621ac43f88bb116a05ac48388b918e70a442878b970c5d241e2e7890698e320bc00280070f191bbe37787ae98df21ac62c88b898db21b44628c59110131ae290863895df2bbc45f888318da22ca577caef10d621fc45d816b048231963d087750e9231941fd4aef95de31aa636c43d04822a9e553861898d7231c436888102d6090430c86e10ec624c420c8c65887619b42b184e08fd71fac63246ef8eba1bba632cc3f18c91fae61f8c630fd622f443f824118d3315434047eb8fd622344408681087a2baa3f5c0b10d021fac46440b184823152045c08b0d2a30fc0588c659126227c448843d125a224c3138891188210f441287570ed61f4420084a30d0219f4089820f008e1bfc068841b14a61d82068c11301da0342058cc3f18c602c463286271179319e31388d298cb189c4648aef887a2bbc1fd4c61855618ea058cc63187e02c4446888110fe10f44968881087a20846304c638ca2195c45e45e78cda19c419088fe8163090461f85e710de22fc46988b30ebe02c262fc32b0de902c621e88350e221d5c3b587d10802128c340809d0272044c1958c51054a0df414780b10c760a241128509032206c22f3cc5f0bcd31863ab876b0fa21004251868102260cac62882a5015618ec31e85210819317e61f87eb0fda311c3ab8401013a0a94142824d049e204a3f5c43d0fd51bc608980cd027e1bc405047eb84821ba43b084188e0b1b7438245e7987e22f4458886b1176179c146828f10aa18f420488a08bcf05ac41787eb105a311c38887570ed61f4420086810cfa0274196832b054a1b1c31d82890e8e14240c881ad044a0df41bb8139132a12941d485e707b5317622683fa81171a540454c598522312a626ca950c5d2d1e44082c788e621fa045cc3f18b2310404588c510ea233c45c889b1112189c1208c551136090421e816b10820b1c14682a310be262e043826513160ff2045cc59188230fc3118b4718b2188c6208c3f01160a346264c5b887a0ff262cc8e5119230b445e8c578c4a10f4534408b9882022c46288751082233c45c889b1112189c1208c55058d314e380813e858f189c120843d02d61a04196832b058e0a3c6298c51887a128c0238705027e03b40788c4f88360ff43348760858f1a04627876d0ed61ca43ae82c71219313e12084a302720de417989b71219022e620862301162d1e4498867112a2244287843d168e18aa045c623189e022c436887710de2194435824118a2315637487d298a310f43f1881f0c4619f42d98a950c561424285887318a2314e374876c98a3128425183d50272181c1bc832113a5022e31182911102220c43f850f087a18ac3d787ad0f6e261c3ae873d12fe1dc420d8681019e0cac0454c4f8c46313631787af0f5a1edc4c3873d12fe1dc4340832d0656313404546ef887a1062045c881104221fc21e83fd0946100407880ad11f21bbc0454c4d8c46312e3178c498f5e311e120875e988b08940d68191165a0a22621c4a3089a243a163c2c708353106328864f112130fe61f847708fa22c261fc8c908e622f261ec1cb0ab930ee462843f117130e61e48398986f07645be4c35918a210446e885f0946128409e813b18670f5c4874c31935a2aca617c8c9087e22f2616c8d30a1e21e2615c21d0442058a614c1a10a0d309e0ec8bc90ab530965e48558984701641e685610ffa076a610c51d09fd307e3258647112d3076312862a9837)))) (q (q (ReplayFast.packedGroup 6 0x34664118005000e1eaa686c8811a1a22242278d1915d6279a68ccd131a2f1f1468ac6691a11344e195832d089e2084330865d05f60bf4487857f0af6220c29388869a231d64687cc5f08013436440862f0f5e342e4c38d0899471b8c4878701075a328a684c44f07f5341e25180ad0801341648384a318a71b8c0788c529a07048447c411b8236331a680c0070f4925d636e86ff12e933ee00387c292eb25d40694cf98f921dc425145278a4e25da67bc2390c2133c6195832d11f1331e62886dd0dfe034a653cca7127e18ba0f1c08b03c6315612f88c89413045425141e38482022c1608c0d198e28240f1848318d125d608c840083c733dc12081e318aa16cc2db85b911862304268851b09fd078e67b883105f21b8c6778b2f0cbe115c22c86d70b02324c45f404784820be402386e30dfe33c4597865f08ae116436b8c5103c625d43924cf184821f143df87290e6633c41694cf790da090417c88c505221b4445f8bfd0f5e1eb44d5873512fe197c168867f0ac614fc0e185b30996156c4604a09889e2cbc50487be811302241334cf19986034a670c08907f9331e160808b181a0cb41958cc719ee21b467d828f10ae090417c82c1181a338445f8cf108ae116467e883119f2197a67fcb2f19fb1ba43e24cfb84820be467d8857010e26dc1314cfb90da20c417c8ce1117e20144cb87cb165e197c22b845919f316044874ce199c2228a67bc44f19e32cbc677ccdd0f7d331e195832d065219641608cc710da207443a844f165e1f143e489d10ee218bc53e828d1401331e12f88c518930a446248bfc961f071c16a4a0188ee128c09c837906fa1b8c0fb8701064e03ac09f425f889e2954597408b8116097c446888b110221946638889140233bc4418cf10ca211dc34087d30ef22c3a67acc3309412c3e41187e5161e288a679c8850b6a221a678c8230fca1434514888699df208c3f28a26968f132c2774a018ca2208441187e511022194194832d054a25dc5138a2314521fac28488830ac6221c44285b519da19f450087d50fae05a43cc8771199617ac2288225168e128a676c4771101331e328888b110221946638ced0a1e31d43154ced90461f945138882998f222c41088230fca0cb41958a271106143c31587af130e331c0b48ad4998f208c3f2888b144e220c2878b9884bf022c12f88c71192331c4364c5598aa19fa663c65110661fb41208a27117e05ac5148a231186158c2868cc68c7b18f43d64c4b918616d4460463d8ca21e8212fc25f10ee239c31e8c4b10c133ae6548a7e9897312c471897719d314844564ce7844a0df2672c4cd09dd312e1478c4a999b05640ed463d90ee333414682910c7a238a62fc32d18bd18f631e84091159333643b8c4b11c60af4666816b11a2338e28a863a999b338c666890c99c71c943288cdc999b21dc62588e305e61944120847718d20af4328832906ee0de41128b1512ee02e428482890322311c38881ac98971944625425f8116097c32886550ff2212c3f588da945b234c6168b1e84bf090412f887918b22394666828f145933862048cd0999b21e41208ccd10c6021c42587f9144e234c66dc16b19a726dc1324ccd90f2316447282ab0c7a102445747518ea20ff2516c87910961fe45138a2311a6158c0b58a2d198f1e843ba84da95a7034c169425f84be2b4c43a881f0fc6289c4378241145221cc58bc50b19392b4e569825f0522090423b8c55162e19f2632c4010ebe1d5a58bc8430fea333c5148a2311ba23fc2da88d695a7097c58b8c4b15a5310e5d1813f188506ce02f806303652b4e632832d0656331c05884770cfa210412086e70de626dc1208265199a021c0508ad2841b081410681ac999b10ec4208c51121a32a417988f90ce616e42db88d70b122372663c16b18963112637c7af130e2b52622c7f51086289c4674b17989621d256ac8f919520fea12fcc45198e0a3c12f881b15aa2c5212fc241198e3334147825f18de2c5c577caef192f1e843ba4c6f8cde19b418f8c6e84bf05ac12f8b170cda10ec64b4ccd88ee3232577c56315dd31be48e87e1162a10243f44c45998e334c66d8477198e311458b8c6f02be2cc4338868105e61f4c394890c98df331c6228563199a19c4179890d0e5624c46374cdf8a421fa2637cc6f12ed33366638c45199a1a04194843b0cd60a941bc81390946311c3b54ccd8ac609043e987790e5233341324c458cde19b4179843b121a1cac392872d0e2a1cf44bf87710d020ca415289770a12128c09c8c4506f9337612087a099b705940b58b170cde19b418f815f123a004c3f7851509e933660438cd784c61cb43678a7e962f336466b8837162e163c41f85b5107533663f7858f0b321fc42da87f299af333c5138a2911fe335646685b51195334e23b8cc499a314b431c4ccf88ca2892666c08715df136c516c4d70a1a2bbc5168a290fc210244ed4aef94662bbc42e4ccb8bd617a41138c32998f11dc6634cc989aa073c2ad4cc7998a1f8c40f8a2910e616d43f58870998b02c433e4cc384820bdc0448262998304a41bd4cbf800a00622bbc57709b9320627884ed02a6320265ec6fd0e3a071c06982d4996f132c2c38cb6997713342c984f29973132c65bc51309dd1b460b5850f0da2243265ac9d5196705ac26e47eb8bce118c23287ea9963) (ReplayFast.packedGroup 6 0x1f443ea87d713561e643b88d1b089e198417e8cf4974316cc2da8d0d1109178628688830e3e213c22785e10cfa1f4c3eb85e58cd21d643b88d0707f917862f285e109422c96592865c8bf72b5432c82cf111a220404586c308ee17ec32886810fa61f443eb89d113561dc467c887d11122084440886518aa17242e38d190222113c31786610cba0a5417d82fd194517ee440847710fa17ec67c87ad12fe2e8267cc62b11112e8644486511042220431587af0f6e27444d5877101e6113c5c045fb86522224328888118aa16cc2fd867d0fa61f443eb89d113561dc4227862f0cc2128c14682f31741315643288890a1e220c2658c2095ab0b3c045888b0d660b3c444888111162194446808b15aa0a5435b88870a2218ac3d6873d12fe11dc32888210de7343c34040a18dce1bcc050840095ab0b3c444888110fa2234045888b0d6e221c23b88650a2218bc3d6897f0f5e261c4ea865110421a0433e8b0d065a0cac2d9888519c2220c62a8ad499c313442c7851719c2156a66ec3b3071131562bc816982d2136a167c02d18aa0b3a653c779196528b667c8b2e859f00b404588e70d660b3a500c6c51a051e2636a86da8b0b145427742cf805a21e44728c990f5e2754516802d11ce022c35b802d11ce3484464887911ca32643d687b50f321ebc39a8987127621e4470851108e2135c6538a0111ce212c42487f90482337432a8c6311b6163c2668c5f05e626541d483a10dbe157c2ac84350f12070c2d980cb0b0a0b3c0908cca9a4300b404586b711c2232443c88e519321eb43d7898713ae1edc3b88a750e7a329c5008291109621243fc824108020f5c21d8c6511b6163c2668c5f05e626541308165115e0e042794c65848219543d0420982d61dda016c08b005a1af4632808b005a1acc463865111860824058867f19de16d446084d10b660be4328865f0ac615d445f855b0a2a3382104cc650412230a68fc3d90bdd0826632802d01161acc4638651048233f410447ff84820be452d8d0e84130be4418865104111c7e20487fe82371b7c38f82f90482046a682c2f90ca2265c3e58209965e197c22b84591a3d059e33f811d041223e42da816698cb00b40458c651a0a113c59787bf12fe194435e887308ee19f458685b310e234344344d0598ca341423b86510d021f444d58d2093db27b45974d0585f20904196832b089e2cbc3e287c90cd21ca43b88a5b07fa11dc6824a5b851e296a691c9ed04c534862278b2e9a3f15f463c411b82362c3a68dc2290afa17aa48dc1c30b6616dc0e3871f0dbe246c41c4c3380ca30ca68bc5150c7d32a63bc84da98cb00b404586b318ca32a443088ad1a270af44004c6588ee1af446f86510cfa2c342d988d909a23194456480188122002686c4d118cb148427f4083851e020c62886c484bf19444f340ed98ca10c2016c0ed005a097c4624c498b0231e2016c651005a3124436402d811603b432c86c30bbe34341488293103a113c59787bf0f9225fc3b884770ca21a04195832d0942128c37187010e8604fc01683da9a1b03b4675c44f0c5e26b45974ce18ff613ba661c45119c132a63e9866914e91c161fb824f0c4103b665280ec8883144c265859909dd033622080cc87af128c2508113027e0f5c3824ca58ca202c2637c24d09aa1882066c0cd0835107e3ae841e98cb04bc21b4ba3974604fa489c1a50a0d1d9e120876681db03b448988c498b31ebc61ac651188d244e43687b18ca23162076c241011603b423b87b110ee21d435b8873161a21c4328867d09a216cc31e89130c551ec63d88c3498bf163c33a47b1851e1944340832b065a021c3d8884111f232a4628872d8e5a310e36783fe8f631944340832b065a29f43db8771120e1ec23b3c2f70ecd30d632886810482114461a884118be319261ac6510d020cac1968a0119321edc3b889071885059e38e81c681db1944120808b01da11dc340832d0656059c43b881d10ea0a4c53e80870d6e1ebc3db887313ae1dc4661826309420bd46194167851e1944340832b065a09040438c6f1a1a238c35b8cf1186a059c6524c35851e021c63780ab186a1db43348cea9a1b0a3c0438c6f0f6133b62c784f28107090417b808298df0194030805f094e02d437b876c8f6329f45008c6e81db194404587b110ee207440f87e308ee1a0433e832d065616cc35b8873161a03b443847b1811611dc67688410f62241a676c6510cfa16cc340832b065a33b447187f510861adc46e8b0d11ae03b6371870109a2344412087370eda128c09f80eb05ee03b447f82d585aa070c2ad4ced8ca21a04195832d1402329c64c87b70ee2310a3d8c7b11931329e148862f127e330a500c291194d022e160808b181a078c500888c98f716dc63d4ca38946128409f83ad0e092e06340832b065a198432e84a105f60eb44874a019102113c500888917021f443eb89ab0ee2198432e8ced05f60bf468d4b819102345c4408a011112344c6768680940334341468881089e219414a8a0115d6279c4404a01889e208432c82c106520cb41958b810f921dc45004b8186560cb4194884f089e2084330865d05e60bec17e856306f20ddc0a58b810eda328a5c0c8230fca274431585090a1e1444441888710fa132c11c8b809a3b02b41fe4d1b9042113c25083ad0d8a1d14649881707b5)) (q (ReplayFast.packedGroup 6 0x1aec4e9814d054a0de2168c6bb13b5034e00d808b05a2034c179865104821ec43d087250aed04764db8a5a81a70ca408e88e301a629e464c411d8652194412087b102390b4e25c837b04722db2168c32900361944120808b0f621fd442188e30d6a0474179899508ce0fac2cf84bf099211c41b4814f0c1a217c2d989a714b5047635a86e710be021c147811d19b6233a012c14f05460df40fb8327021a042426480c907da00920e3c14f0546032208ec6b50b3219ba077c47d1175034e43086c10dcd022611c860c8037006c02388730c7a207417c8651048203bc20b87c50f7e1ca4399897f05a20b4c56a867f023a16d447c86fd0e3a071c044847d01a5105e40e82f90ca209045978cf5082e115c22c86dd0d8a1bfc241871a8cf7021c53e893f04c503be40e82f90ca2090407741c783c2071a31ec873103a1ee2195c50b10dd059e31e87c4823705b426d40478036022c08d832b194a1bcc68a840708061ce441482f90ca209040b3867b0e4a011a33dcb2f088a19ea023cb2f08b2115c222804682cf1f143df87290e66059a379cca51a2a101c20187391052341462886f314aa1c3236ac6510e6e1f4c525432b85f219441208d15080622a441486d501df1a043e987d10eb226ac39a8b2f0cbe33d4169857b01de0caa39cc28f10a51b5612082f910521c343e2872914b61b520c9c1f70479046e00d811b032515de52d8974823715dc23e8cf9023619442418cef10820be43288241165e197c67a857b08b21b7436286ff0e3723e456a87d10e6a2b4a20bc48105f219441208b2f19ea105c224844b05a61b1439c88f90fb22b52023c48305f219441208047198e32ac56a467b85f21944120873312fe0b4c56a811d008d15de67c87ff02370be43288241052214442bb87af0f6a1eb44d589d70e6a1e644bf8b2f0cbe33d456a87670ac615ec2b3811b05a2246c33f411b8ece090417c86510cf62d6c36b811b0e36105c5874a4b85a214fc33f497590be101445546d58e1a34443e2419380361b54328824118d2064c14887ff90821ee6328824119fa1c363288b2f19ea1bce22c845718f10b56224844b18f1064e17c865104820b5462881930d021f4c3e8875913a226ac39a8577165e0b4c420845908ae0cae22289748327064c328844515da2cba0c9c32b18a20be432881930fa61f444e889ab0e6a15dc597865f1082116422b85670235064e195832d0ca22c343ff8c5110821bcc2bb81930f5e1ee438647ff8ca22c34195832d18a233c43dc87570ffd1ee612082f913561cd4597876719790b5617c865104820b0439289970e6625fc3e587b90d0219f45868b2f0cbe33d42bb85b311ae158c2bd88411802133463c80ef05a91bce02f8063108214442bb897b03611b5646e883d05f219441208c990f5e1eb44eb873d12fe296c379401b8116006c36a88771496100c4344a4b8d622c5236ac01b0116292c6868ca51a2a100c6738a3319ce345420184070d7e11c4328824108fa1b54681828f10b21f8442a816b15de288a681cd031a521cac4988d1c9a5334a43e987791a3934a62da86510cfe22940b58d0f121a1dd416286a312a5340e68188a69a4f14346874d2585e62432690c4690ce1292e00d808b194a292c686cd151a0f100c4564a4b848232346738a331a0e34343e987790e5234542038a4b1a3b343c4524a4b9196292c42d4d158d7e2c52687c16b1675343658688a69a0f323435f82411a0e1f4c39487e905ee057c0418671080e0bcc52d881a9a0f1afc32886811662340e3f482f699cf1afc6494cd188063342652c8a9191b1afc635c40318d518f64e8862e8037006c434801b10ee022c35c887310ea18f43f1881f10ee1944120847d10d6289c58b886e8c7b21cc31e808a85ef179c23482f698b32ab44fb8b0c8c7b1ae43f1881f048218f44378d0310e22c343e986690eb2274420089bb14fa0274146884d029e10140618c4581020ffa31ec651162d006e00d863d11512d6e03280630be12b56328832b136b16dc33f482f8b4626d2387c1b302d620d2373c14f05460de236ac06900da20bc22f84c48c7b18f445540bb9a0613342c78011002613ca041c08300d201b405d84c88037316432882410116006c67c863d11c611c423e88b908be31140b586e7080a1b52373c16b0986053c36ac85f051e021c66942f78bce32c418f8b6c810701a403684c680373164328808b19f20bdc42288e315aa0a4428887af0f6a1eb438a897f0d0219f45868329065a0cac2d988d90dce23e436a870f09a2020c430801b029e0a8c6738b5a85ef19440458c8d0c7a217c0a78ca510861fd4340867d161a0ca42d988d705460de4268837d064224641088a3a8113090417b80888c7b0904148863d0aed340e4b883210fed323668186510482323414782410b6616d446b8ce1010e233c604816b04ca1cac49884de9a070a3c53c857699f31ec446e4c5998b2022a0b3c97f18a20b4c0b382d098b31ae462c8ad591c6237c14885778a2218b2041c9d713aa144442280830aee23442f0c51709fd15de0b585768117022c2fd86bd059e223444084770bc1115622a82fd0cc1178656a82cf110e17ec44688810bc2219267ac2fb194715f432f45e190fa1784328868118ab34543e94ba18eb219a468e84008bc31944410832d06560a942f08ba10cfa) (q (ReplayFast.packedGroup 6 0x1f9465e826f0fbe0bcc18385751a761f9a379c4050de5351621883d10ab1045e2ea848f0d31045608a81170d01350e0ce81bc9a8301540544d3f817202a269ec2a3029e0dd269dc64b0cbd34e632386609a6f1aac4ee4a1383c60a341488a129a6b0cf43fc4ced899a33b2555c575155534ce18982769a63111432486609a5f11141fe4d2d83ae0d241784d2b8b6a2daa482c905137534a6291863e99af021c2278cd69a471f845e187e89a07101c6814bc3881214845e14d1d8d7a14cc3214d119a46197a687c5b516f134362d985069967004c0088a2b0a2e1fa22bfc57f1965328e17f8ca29887310c30c4d0788ea193c340841b0652341606582ea9a070af43794cf988ae1972379c00f001a1bca677c6a70d252826007800d06aa0d4405f447988f22822181c6dd0e760c0a39ac50d0e6919de043867695a7176c5694cc7861a0ba265ec1e3001e0044598c31d04ed284e60987e48bff0c1c17441e383c61ebc65585fe934f085c11e45ff8002000c50987c30c4a17fa407c19d0a0d17fe2ff87e103c61eb439e880f16621fe465e8b2d198e0a8c5a0833d07a2269a663c80f0d42277265ecb310ff2203c2388b40977319445dc45ff83c61ebc4eb80030002284c3e182430f56203c11f8293010e098c17986710bfe1a8459887f897730cb45dc4b3184961f9c3288cbd03c519ee149867a95af1a7c34849db87560fea07ac0f901ea0ff2407c00300021f7c66380030002284c3e1880f13b61f144e8862515ad276e32589db1662197a407c64b13b60a340f187af1356197c17982f9101d078e001800114261f0c0f185ff0c55339e35c8670994b0be43e047f183320ce414441e3800600040f1800b14261f0c30e85090a161fc24edc0030002078c005861d002600444ed480f901e1f920f1c0030002078c65286b70fbd337e3d78cab930e24ea652c1e3194a1b043f64ca58bfe000c0008a130f86329456b862b051a32aa652c44f194a1fe432287af1356198412587e716630be45984cdb83ae156a652c6ab03c517fe0018001142618943e141e38bfe078c00180010c9a191432887bb0fbe1e8c2c48ba483c7078c14680030002284c3e18623197a2b5e0018001142618bc3e147f195ae1fba0f1c1e30bff1fe413fc33d135d078e001800114261f0c12187ab03c60a44132c7e304ca32920f1c27f03c6099629b87e883c7000c00082430f56284c3e1862319b61ebc4eb89ab047e187400980110f4a078c179826102d61fbc27985630b0e16643f887df0c9a197a0f1c0030002090c3d58a130f86188c66d87af04fe1e944eb823f03c61ea404382650f6605ac29487ee83c7000c00082430f56284c3e1862319b61ebc13f87a50bfe0dfc33c814f03c517fe4eb80030002284c3e18623047e187400980110bfe13cc3f7816b04c20bcc33787df0c8a1d7a13fc0030002090c3d58a130f86188c66d87af13ae08fc30e800f001a2b5c3f78ca50f4a05ac130826505e6021c3f08cdf029e0de413f80be99bf000c0008a130f86188c33c87ab03c7078c6634ca5801a00446524cab8006000450987c30c3a0034008850915ae1fbc2878caa99b7000c0008a130f8618bc001800114261f0c006801105221f8c11d81c10a1218aa663c24b0f4532f611f8a948c5b143c0b58ab10c5932b609a812f05d932ae3f18ca58476070264cc5cd0b96016a4ecc6bf13b1325e20386f298d31afc4d94c518a423126359863a980316242ac4bc3802600341cb4b3184861f92587c5210f652bbe2ed869295a7176402d4a7d866e1a9c34a4a1399be284a525c5750015284e152824b0fce000c00082430f560034008863b0d4e1af43fc862705a2006a4edc5630aea13cc3f749b7801e00340a380a5017d269e007800d051202fc110814700b525d614a89ba92b7164c2c88040923700f401d85ae8fff0c8c19280408fb319bc3368323064a256a3e5c66f0cda13bc0868a128f73040417747b185d607c417847678bd225f4316475184d60bbc10d8bc28e73060c2774735992e343a399c29f12c60a0c037834501511cb664b84d88e37060c2c9859104e209d408480408e1b192c37fc2dd11251bf64198007000a1f3a376c4d119591b9e17f85810cbd1b4614f82828cef0be422287508a4f0abc376441789a61eea168c19d055206f208ec6bd0a4d034e287862c804b034c04580250f6204744ba4167800e005a08ec2f904821b9a012c1670036022c16080d30cb20474360808305f20ca416880250ced0b460b3841701a5059e00d808b0582034c32c811d0d82020c19486d102ce009442f41678da2006c04582c101a6196408e86c10652059c60282d110a5059e14881668de7053c06442d18546053c1be80c903ee0424193411d81a60be400d86510482022c08e832905a11b9e043872d14b5105e17c865104820a3c33d8a5b1082233c4cb87cb165e197c22b845918910b463d886c1082d059e0b3808b00361b0404183ed165e10ec264814f00420b42368c0d305f2006c120808b01560a3c33d884300420b44455467790be2164320c2910da118f62de85008aef147430344178dce217a168c3ed0a520e62069c01b0116034c16886bb1a0e0a9432082d38a6622b2168c65104820b4c1688403080e0bcc4db8a5b10a50b4e16884030d760ca459887e90d76105c1698676882f) (ReplayFast.packedGroup 6 0x1d404b496784ea01d457346f392ce29820b6c16d0de51f6626885cf09fd000600087d88fff00043ff41678002059a417c001105d256e000895a99630004658471b80021c6a3e5c0010f951fae00087ea944700045114cbf800232fa2f3c0010bcd309e0008c26986f000461b405180020142612c0011849013e000804e802f000400b48138002204a029c00100a500660008018901b000440645a9800216a25b6c00116d92df60008b7c979300045e44ae780022b9a51cc0011471274e00089d2944f000451347f780021fda4cac001132928a60008a28923b000448e495980022562020c00100812466000891891ff000447f4921800224826a9c08707fe261c5424d47821a04041764d438c9e11f433e4d3f8c4a327269ac3b3074932ce000861d003232ca607c001181d335e07f80e6997b07bc0ed4cb38a12140a64cc0010032014402985dd0a0d304e0008019002e0a641218286978716843374b97820e0542569c10101d1284e146828893db1f4c4dbc77909b125762d98bd8925309cc13b82b503110bde00082f68ff311dc25047f580020064284863d89a218f217bc6b905ed1fce1988b868fdf000400c8017047e090447687a28fdb0cf43f4c2a105111f8620186388fbb0fb4132c51d0729004e2018d1c801b27b44ae400389a2174c66d40018006000400680130fc20aac3e18cb30fde0a743d582a70f4a05ac13287dc8fcb13442e785068027003400982990fc91f9e2e786928fc7143c48247dd8a1e1cae5cb86328de71b9c17f8b6e8aff04ac054447f8f5e08b64ea8aac841311f458642058bee13120f1c50b0c65016e28d86ec8073143c01bc63304121eba009ccb30fde0034132800300020a9415087c30f4a143c53c8632801f027c23f8400801b078c00180010fd2003c3fc833d050a0a0c01b82050f861f8c3d6873d045a0034349869502662b4a006c33d0d561ab43f68013001a00e40d2805b0d3217641f9839480b70274001800100b508b600787f9067a000c00087e9006e08143e187e30f5a1cf40f18285013a0a0c11686ad0fda069427d869900b704cc02d848f0f1a09be31282ce845b003c3fc81e3067a0a0c27d8692840b148435381e3067a0a140008c991a8d00de0f187f3001f1fa400785251425003e4db864519661fbc3f4826503c600dc00180010f4a08140058575001e1fd460985210f5620543d18331137a0a0c04e81a5047a34fc35f87ed089e19743e280118eb22e0a007c00300021e9465987ef040a002c4db85750c8a09940f1800f0022188c3e082f304de18b43d54205800600043d289b704ca32cc3f782050e561ed41168cbd0fcd08b64db87e90006000419889bd0fc602743fa8bc312521ea2102c5df136e1fa413281e3000600042bf8bc30f86188c69a862f0f461ebc3d68331045a26ac4bf82830f56064410286f30fd915fe38a85df136e1fa41328cb30fde078c00180010f52335c3d18331137a0a0c04e819112521f0c28787e30f5e1eb44d5897f045a1eac0b58205035a1fb411286c1015205241be422d83c6003c008830704dd081665987ef0a1e1c5449886450fba05ac2bf86e7177e06b436f8723045a08141018bf89253000c0008c131a3a1eac20187ed089e2e0c4948a7e99af26dc3f482650006000469a87f5182634743d5840304820be466b87ec9a6b26dc65987ef04ca188c31787af13ae32f64028c130fc926de0018001136e1f7a509c00d0022350a4dbc0030002284c62487c304ca32f43fc8623136e18ba509c7e9142614843fa4cbd83c60cf45a08d3502660a12509c2650a1218cc4dbc7ad12fe1cf44db87af0002000c3d48987197a29d43d549b78fd226dc69a86f3142534d60f1833d16821a841418693044234d2509c7ed03c61fe45098d4b0509354619d80a89a7f0004321837d024a34fa6a7c47d080135361f286069a9702745c14d49889e29fa6a3cc0b0d29348e2908394941302745044d038b9e1a625f4c64f17d1282619482848fc7099465987ef03c618cc2878b770fc50b3e239840084cb09943e287bf0eb227444bf8a090fea348c1678d031a8d0b3e6a482ce9a8f0cf45094d238006000414682650f8a274450487f51826348c3d54a138ff20cc43f3865114261fb2167cd4b0fc509960018001051a09943fa8c130f560b3c3fc8d471a471ea41478d229a8f0a3419e86a7136e351a64cc9b703c60cf414286a7006e190c05c869306fa32644d34d3587a2016a691cd350fc50b3e69182650fea0cc43f38679000600041468c130f5634d43d2828f0fc2189c68182ce9a47000c000828d04ca1fd460987ab1a961e941478d229a97078c1468b769a930a340f18285013a000c0008c130f560a3c3f08d03136e1fb45c187f90d4e351e56986929707189c5c14c1383c6304a69ac00d00220b4629182d084cb0994504c28d001a004469a87e3033a06f42848a090c5534d66a38cb30fde143c31586231a69351e65987ef051a078c001800116ee1e9469dc50f1839284e194833d13ce1fe2504c1e30c461fce3fc833d16ed09963d68a090fe60a345098264941332cc3f7828d03c6003c0018001002228245bb87a5052234ea504c97f051a078c007800300020044194833d06621fe43f386230ca219fc2d985b50f7613442838281033a1e9414882950fca1f84504826e9a77))))) (q (q (q (ReplayFast.packedGroup 6 0x90c1388165158611e4421862315ed11e6041883300ba2b3c423864516de113c3a687c50f7e1f24334897f0ee211dc31389e70eaa0ff42518479041e2e846294acf854a2b3c6244bc5965219fa132c0bd0a12143c13246d184861b425bdc44f0e992dbe2ba883f0a362d825aec56b1566136c179816504e12c6e0a9818895d3079c26d4a73809200c4539800903b2039a539c04b00661dcc07281da94cb16dc2f84449889611243624a4d8012039a411c6810d9b047c20041bb86622dea041c1bb0105104e22c8660815f020405f40838d9a020c057862514e502be057884b0d9a104c5ae8843163226ea209c6cd0f5e104c238806d00d232ac26244138f5a1cf43d78987015e212c366881b00da01a4200809d0826131421d8b1a8827261c057884b1036104c4238d87163502be36680830826211c036806b00d2189c3228823107e29942628471015e19f42d9860f149a147420840af80da01a43668a65098a11c431380830fa619a43ac89d10802293440d8843137602bc1ff4a658826211c32286cd00d601a421d815f10862ba43e987d113a226ac4dd8a650cc12ba60af8cdf0d9a020c2088843104620fc20988470c8a189c0358069137618ac146850906fa2e1419485b31299208e5748b6f10452ba640d86270826211c5ae884315d21eb439e809f0c8a25fc3d789ab130e1b34036806900ba29fc651843b08b2115c36284c511f211c42db867c96df206c3138413108e2d744218ae90f5a19143d789870d9a01b40348b6f08e224ec2624b6f92fe189c03580690d020ca414c837c96bb360c366c6cd0d7e210a366cb5d0d821b3441f8b490c552cde28488f08d9b1eb439e87b50f321ebc4d58b370826211c366845708b22d7440d849d00ba1b04356883f10962d245b785b7013e23e437186c50e8615f41ec865f03ca17ca04fc09f090610025b7c7ad12fe1ed43cc87af1356104c423849d0cfa120c5b7857d0cbe07942f54b6f8f5a25fc3da879900ba00bc362874711f20f644da85f096d30a845bb4b4980d6019c2848511150d24d61fb8934966f0124025804d0826211c366844518e2191432586471096209c41d84870e970d1c68146cd925e2d7441586cd0a1218ac29088428d9b206c03680670e961b34421474b8e9626ea578c5750a162d22562c44507f529b605e84330c4209145b449e9812a09da209c6b90825108e31083f70129104e0418d831086108c209867113d229b254dc7ad137527a66c18843137627a40414a93867a1f9a548c51911e129b618e882293d31ebc4c38a90895b0fdc3b9441388be12b2132c9e9103d06ee5368d7e817b20ac6c6826509a2132c41b81bb006a0e1c209884300da019c312882b017a2bc457b40bd89a220ec05e88470996199c41b85630aca2b1441f42658826132c549883f006a0e1c036806704ca102a549c4d1099620dc0dd883b0826210c4c7c50b0aca1c9e3128af6827704ec25144218d6e27e2171c08f017d02f605e84cb131d030607282ee817b132c549806900da02f42608833089e03040408413108600d441b838708421c9c3e283fd130e1ebc315861309a219742b5883a81832a4c034806d017a130441984131086187401a844f0182206c171828d05260a54411881f04e609d418382f302ca060c4138837070e192c210866109a21f1441d8779151f15ac26d42e3952601a403680bd098220cc22784130d92210a060c069017a019c06080a305c502f626584d1017924c63aa884a8e9f275c4d5830104d22dbc5e240bd951e20dc20988430c3a20ec05e81bb0ad6136c49887b50f8e18cc559828d05e636043a74a8f80da019c01a8a8e9527104c42186590092013454d884b0c4635fc265883709a22cdc41d81bb0ad62bdc54984b1093131663118c589537196454d8b37806600d426884cb0b5d2a6e59b883f151a2a6a6c3c04b0092013422784451066121c6384b37966e104c59dc8430c4a142c2ba8ba695bf15d46c484d8953701b4035860b0d121842209cb37082620fc26b806d00ce00d46c3441389ae01b4033803508262a3e2848ade88272a3c41185df09ae36440af861d006600d426884d3107616ac05e892905e6104c59d89310f8e2acc54d8846951f364454784d1167720ec0dd8b3a951f36443be86cf105610245474d919b1a20aa6c7c44f167d363601a84cb070e01b403383929b17039421b4d8992621f1c32e4a8180d601a45404d878a362b7a6c2c37d066e0c9a6c1ca4d0105360601984d30996134402581dd131e0bcc01a8d81108e19c433a86b70b55360630e82f305f2209c19882e89aff20ac6bf806d00ce00d41c383929aff01b4033851707312dee035806916f535f61988d7b01fa23f26bdc29904e535e611d86089ab314646ac4d77862609141744d758aca15026b9c1d90abd35be13a8271021235ba187c30f062201026b8c247099e09d413884ef09e204241e08d6f83fe01026b6c649087e11d420e49b5840626d217ec65d0cc215ec17e86d69ad7106c3b187d69ad30f0c08680409acf35942348b6d13a60c543374d658ce219b418b89d29ac723fc19286709ac3066c2804d5f8d4235762ed8d5b867e1a4a6acc51f0b61355e1f686c109911e2e28e86ec8b0700bc3c5858291df11fc4774c0b80f2302a6aac81b000e00143d44a618c3e0a0c6a88286812f) (ReplayFast.packedGroup 6 0x4041dd846e921b0f1c1d883f29097292421c843102020efc2374847869a175c34948438062001c00287de907f158c2ac8c028383007c0e0483b84420136018804c804b09540124047834e011a00dc679003500b612a802c823715bc08d4837806203f402043d7920e0f5a012c1a70049011e33c80469067192c652401b84aa006a016c679005919de12086768e67092c399462d852218b2415c0611745209e311867c813f189c04f44558c96115240fc64b19e9033632b80cc90370f4461147f18c962a323bdc62717d11dce3138d4e8e3f189420045fb89a630a22bfc4d51ae512b615087f0882f086466642e382aa32f213dc4d1082d06ee3e387871295057e4db87c4817b01dc2bf408380620014003880c80db00c44ef404d800e32fa025cb8311cd01260c384f2806b0aac38f4031806a210c152803080670c343384031954200d44218031106e20ac568881f009a012c02480331a3214b408e8977166620fc359884b008e1c7c42388271676092c4de883b0ef62812034c44f131500d601a8aa1103d00d601a884700d21ebc4c38aa280d30134025804900663464033c291137500d65aa8067107e00d4034882680d71ebc4eb890c80d3013402580490066346414881a700ce20fc034806b150220ec28886330f5e1894026804b009200cc68c82410caa1d7a035cb2312e501a601986290106212c31185fa80cf01b40358a8b0d6e184201aca731096188c0418833061a0134025804900663464148851117f61ebc3d6898712fe2dbc01888371276317a019c031106e00d40be8b55006500d63b9815f108609ec0dd881f052a206c146806900ce028c171403384f6090c1468031106e02f4019803504e213bc18e8a8b150216b20ddc27b051a20ac018883700d6019c0c185310381057e0188837105602f40af852d12ca211c5298aa30ac61d24277873d02fa12b40188837105609ec146852d010620cc31d896515a21a9c0dd88470802212c606844f013a2bac4cec68112630ca44cf427b806220dc4158083106602f413d89650a5a0ac44238aa30e9225fc27f863b0b661a9c498462f85320cf4141427b908600c441b80830c4a26744258d7f174e103c13d8773055e18bc0be8a15157126764218b231586211c5518a1513392e9e4218625010620cc03480671afe18bc20787ad055e023c39e8d4b017d2d560188b55106d2dbe5ea883a96c300240be8ae6969309443104b3b8ace294a596c6b30cd92c8e21d86c894cb26d45324a6d82a6140a256c0831066012c024804d08e211cc63884ad14d92a0601888370ac6163c5404acf84960d1c1414a8b806220dc2b185991503294c4234a738d420c345404a53810620cc227804b009201345918a8b159e20fc52987c50cba2e743328b3f0c9631c4179883b104e2cb419b82e914e623f2567c08310662a2c2278b3b10961aac56788270c96295a59dc08310662ce62278a550e992bde57587548bcb1f142f287c8933b01ac034862f0c66188c425829916920cf44ce883e95172bdc026804b009234640418833089e29540418833089e2cbc332882705e62a2a57bcaf710862a8c33487c5010620cc2278b33165b1d344254af7809a012c0248d19010620cc2278b2d15ee209a596c0831066113c5968a8395061972596c08310662c8c227804b0092013430986450c8e1924317884b107631c43d789ab0cca0bcc19b82eb14e60ba2591cb231672209a591c04d009601241218d19010620cc2278af78c9629545464ae38c960be46884aa3810634244194a8d85f2197a52ec2ad04e128be0f381e5035926660c8899880632b8c01846f38a4618ea132c1550311017618986748063017442580310d42099459d884684cb20fc13288468ccf07642ad4265951a09921c9c47116590996421862516c2210c1328ba68063210c02e884b0062142428586f3145d00c61c9881b00ba212c03580690cce00c41578a5c80630174425839310360a8c0358069006600c46c2837e8ccf210c026804b00922dbc68c8b23103e2a8c41f84d70cce19b42b18af696470e4c40d82a7164532ae0ca828298a706741434b2380ba2c8c4254b6f80ba212c26b866715852c663158ae5059d2bde02e884b163205ac55881e2954701744258a8d154528be517883e959f0c1c5404a2f80ba212c26b806d00d6183c2df8a2e95871a844fc4393815620ac5718ac3010601b4033840f07252b0e26b8035070d2a1e4ea84da88f30cf451f405d950e11e4421804d0096012402e8d190c462a8440f8abf82d62e62550c06b00ce2a845234a8788f20996421806b00ce14242878a8680bb2afc423864508f2210c31180831066113c578883f00ba1f4c3e889d1135618ac3a6850916c1017623c8843010620cc3118abf108e113c035806900ba0c1c122826506ea0a3431787af13561d743e6883b05d223f406580831066012c024804d1ada29cc6384265810620cc3228be283770a640dd405d81062afc4238833089e209c02e85b30ea9017623c8843010620cc311864500ba09943d787b713561dc422a84771701099623c88430c4609943154abf80d20c740358b43158611e4421831d09ae199c3118af70ac627e4210835d107e2b3c55f4af7863a135c3338674959f142c0b28af695870c7426b866708f2210c0358069055e0dfc35b883f0a16)) (q (ReplayFast.packedGroup 6 0x38f260fcc1f113a195446c4dfd9bfa238a729c3f700a10d6e1ad84c89c9b234446c8a9911bd3926601865e9c7f0e341dc83889c5b0d0c0034e2b98063934468421f9c5638fc72484cf09d2087c00380e3026a10d45fa83a11c59087e128821f1ca3074c0b14e4f86920d2c0034e4d91b2159446f42db8c3619d416d84369c8b38547224e3f9c5638fc28b8e489c97088c10d855a9c9338ac5248e41000e391e11185fa9c8b388c4734e438d82183271fc3850706133c274803d076638fc720c135025a10d271fc009000e01b4073821b086e187c0b1462d805a227443388950c5a225a71ec0fd01cd38ee4438e3194ea2172715ce2b066238c271cc08b111d38de4ca86749c6b3694719c29904e1077e12681de9c63093427484cf00b22f6c28b81df83460e0c0b1803f03bd38be073803d1c5b145c1c14e2b8662015c5248009070e00f40738435086e0f4430d8afc9c5319d41ab866c9c4f123c21a4e2582d621c2711c6450c9a2362316c56b0c59388647288e70c4a18ac4a08c149c3f14741c24abf8c4a2afa70ec6250c59120615a84809c370ad41384e1991ce11dc4634e1791c211dc46149f793ee2b7270ac6450c8e236a709c4cf15f937f66fe88dc9c2334244644dfd91ae37f44624e0f88ee231250cca190d0138360d181629c17065c2834e09861a19d2703c4bf06c61302702c477117d380e22788be856709c413b82b301292d262698b489c03113c5348a5911ad37fe29083849bfb113c52c438b87160ee41c14dfb80820e846124df9826204ac17844c78d82131a690c183055a09e23fbc6b91a421fda6e6c0071b9937de1198df586720df25e1c323178534ce1228d329b4f01046d28da695a305d45684a1f87da287a6f9c01f080a03226f8c61d04e937be0bf82789bdb132c28c85009bd729241ca4de9899617826f3c86d0a22230a6f2c24d009d25ce4b98671064220ba6f1c43d14fd378617c8bb49bbf0a9c6ed4ad789162b5a6eec5d90a09376e1a78dd9814a0a226e7cdc91b9d375e41d85029523132c5484dd58542314a6e9c33105d537462b289829b9f04d41e882231b9b00143de4dcb89a6068c1218afb0a0e0f446e48b750266059c3848c2b02fa14ea6e4c3d1026a088c0034dc7867601b412182990672059c1434dc58ba617440b347098b8e17240b346db8e121b6a6e1c5c50d561a5a6e0c24305362dda6dfc2430536314a5e0c1a5009a17645e04dbd821602526ddcae7012a00ec0c44db983ea08f26dbc1a5069a0a0a6dac5d90bb6059a063cc05018d36ce0c28d6f09e5308e2448c229b63092412387bc9b5f0f0c3598daf06f60ddc08382bd008207cc17682e91716048c129845f01d136be1e181f9008204046a382eb0422094411e858903b936b615d837706f208dc08380409b5716e43714da9854626f26d3c09304e5369618d83190081368e219843101ba0e840204bc7862a2f1a6d0c6550ca622426cfca61032a00626cec19d067a366e47d8a3e97d30d345f446238a221d9a240c17504e11126338866d0b3e1ffa164c7d30fa21e0c37482c90a850b5631187af0f5a26ac4bf8ad508920cb440f865705aa1b8c17e44498f5a25fc56a87af1356207c32b868109021b8c47c844905f936660ea80069b2f05640ef8c2b0a0d3656177812d01d1364e185830900810c5e18b83150081359e35a8d669b23186c2ec85069b1b0cc4141478f8f1e25326c4c1cd05d1361e1728cbc9ad323442878876806300c46b44d6f806235ba6b3c0311acd35960188d649ae300c46b842f780620bda000c03100011ffe01887fe905f00c4417495b8062256a658c031196102ee01880ba8e3700c438d47cb80621f2a511c0311445179e01885e6984f00c46134c37806230da612c0311849001e0188006800b00c400245a9806216a25b6c03116d92df60188b7c979300c45e44a39806228e24e9c03113a5289e0188a268fef00c43fb499580622652514c03114512476018891c92b300c44ac402180620082011c031004501060188040923300c448c48ff806223fa490c031124107ae0f5830295a70bbc174812d15a5361628e85c70a09360e02685049b0300c43ff866f1aff07f413b4cfb806233ea535c031091e12445354d738062060c39c84f1078235ba6b6cbdd0ef50c3e018830e980f024c1578c069ac7113c53447cd889e1f322fac0310a420e541c88409004108162fa82049a0300c46804b998c4a2e626a7cd1107ee1f7c32287bc9a2333f44738649117933f6322864f117533d646f864511c1076e2af8559043a076a66fcb4f182133360188007000a1e8a65fc559197e1572491c4d1124532fe26a8cbd8436076a652c8990cae22da614c0311ac619b23f5c0310d661faa611c0310742010423080d708652fa62ed869893bf04ac4ef4bd5984221f25d3c4450e992e8e3df897f0ef5131e0a784c696df14dc3084a1584720dfa318ca150c612d5601886090c0e08e41f58b6d132a19ca59dcb75009d2cce0cc8a3e964f2e842514ad1832e06f255cc75f0fa21a1a551c647164e1f320ddc44f03761f32550c0310a660fb42018d1d057a0aec0108398951b0ed41d34a8b99fa1972540c89502d6219a539c439086204040734a53807611ba502c8990aea22524efc07701cd059e018800502cd26de22784451161259648684390862) (q (ReplayFast.packedGroup 6 0x15642af8ebb03b5286e26e8a350cda1ae426e8811146a0fdc1c3803d070a0e3c33686751c3e1424757831d06ce0db450d809917a6367a757c4dd1022292451a83f7070e00f407384350cda186c74ec48f0d1238de04185fb1019204626e8a351022015c0768bf5074238da60bc07b1d59204660b88109d2f01bc00b4811946a01ec74b8811090a2fd421b8e9d070d204640884dd146a387c28483851cc7149450dce570cea286c18e8e629023137451a8e97091e2fd421b8d5f10212cee53a885a89bb387c03d8b3b1d5e186c1fb8a35070e0e1471f8a49007a00fc1c785590abe076c0ac8ebb09ba3aae2448eaa9d7b0ab413a44dd8c3e14242e7852509ba302c75284349d77039c6cc83d108693ae62ac821d0abd3ade4458a7510c13ad644c8b2f110d3ace070804e9bcb093c6f24eb18aea1fc2757cc1716753ab668184d117b61f9c24886890fca156c10c808289bb39ec72b808b1cf222544338e6510f6226450284dd052225044034c1789a22f6c51a8387149200fc2af80ed1b32076a59dce1f00f6305c51a8387070a292401e803f0a4a2cea755c4350982048c073421f9c56087a59dc3f70c3e186c2848b3b1d56121c24484851d02394c2fd81a11856302c0c74eab9c563aaa59dc43513be2cec0734eab9bfa39a4755898c9d3b00f474e421f9bfa087c755c62b0f5e275472684d91c05305e03d8c169d530f3c5fa4e9d93be3a72650c6251941398e0458e62982f28d41c38a49007a10c421b80ed182e01dc74ecb591d393a9e26a8d990ab5073e26a81cf0abd3a8e06b80e11d460102752c12b01c20a2c0ac804e9d4733240274c0b8c3e0a2c141829d18153a861428283002e067c0b34e9f825e38f274ec62109f20a2a74dc5c9046a390a74cc1a505150e361c7838d097d3a5e52484309d2b30744554e9382d6222a748c2350c193a3e1588272953312141e9498d931a0b6c5348a989d1b07442af4e8b8c8a2bc22aec2450ab93a2671a8a34982318846088249009d289e3598a269d0f022c44f4e8588c2010265fc051197d39ae5978887167e221272fce57115e223c00d887c9cbb042c086827697db2cfc44b407b97da01ec71ac517146d381e1218e349b9f0a7413846318c620fea5f5c1cf000e13545f54d639cca2e62533c2431cb90e262908388843f358c5338e2b043d358e46788e315be23725f6ca3500f51a3e3598b1486b708e472f42db94d2233a10fc9d513561974726407b85b6145c347813506b601ec16d84e31c9639ac10f87b28d1f01ec16d835b17da145c73f455d861e09da16dc35b00f6087c1948a491c82362c5f680510aba1a3c6e78d6305b6157c16c86749ac711c4284838500a61f7c322852119f61894742455d8ab2157430d82e5086d2fb621884350c360b942af481b800a1eca1adc07b06b6138c725821f0a122fb409a881b187a0e042968d631c6e210a6b1c135000a33ec3128ccd08e20ca43258e85197f001467d8625090e358a5f6c07b06b6138c725821f0a1230f41c7838d070214b46f08bed0f86189471b8cbe97db0fdc5f680049bc304b402783f7086532fe3ef80530f8629a42278e070df930f673f8c3d07050d6e03d821f149239041ad8de11c4210c41e88387007e32fa6f0ca49102210dc1c3861b187b00fc0ed435b844630f465f407b843e0d6c6f0807a9d0b1f0c50c87bc9d0724d473384309bc3145c6f04e6b800a0f346c54e299c22239a6f0ce7f0f66362e1fb8d8a80f738a403d47a9889e198203dc35b0a2a0ce419e8e6b06b613a427183290a1201ec3d48e831cae307c28485191cf23a04242808b0c56378444e4e818bba020a6f0c7af0f5a37844c3897f0b663a0424280829d07144c1ad47a99cae090c6e3829904e212141e883c915760d4c1ab80810c1a1e046fe407b867a39ac1ad84e9043e01ec30f83f71cfa395c3d187c30fbe006400b87ab05f20904143867b05461ea203dc35b09c6087c03d4e739ce62272679ccf311193a06708808b13ce224a73fc3b3070539f671a829907662aec71e84349cf7227447388e310ee222c31280469cf3226c472801b111137863d787ad135625fc33f889f11b623846f0888c9cef369413b4d639ac61bf273ac89d11ce39ce00d888a9ce3159c4534e6f912e159c44c4e6d91b6159c4704e6b80ae2fd47204e698c4a37f203dc621086610c403d8e6780a62fd2732ca8110f5398e44b88951136224c44c847718b1397614c880286b70cc41ad4e55800a002a596c24b0c4129ee143828d11dd1f36072805086b729247208e3f043e0ce43e68a7b06b62044710843108e20f4472a8b2d1cb60ca42848e571cb939861218a1c9cab1adc72f83530ce529ee5248e411cc2204472a84348f9b292472083290a12307c53d835b070a204471084310a421f321adce3f149210dc21a861f07ee0e1400b8c0f00320e3c1ad828694f72924730881114f5398624784311c430fdc0294a7b9c4e10d40028843090e1bf43dd87a7089e263453d4811800a20441c347cd88e2121472b8e210d021f4c3e889d1135618ac46788d711c61f344624e5f8d6e183272eca1b0d021f4c3bc89d10c56233c54cc8d71532237250dc8e51436396272dce5b0ca2193444b4e5b913e195446d4e5991a6236c4708aad11c9395e312862711c93956346866c86b70d741ad4e3d80e2) (ReplayFast.packedGroup 6 0xfc5294b8f84d60bbc10d81dc966b0ac44014b0f8f8a1de426c88a49533187c21387b08abb12f41bd409b8aba09140f7809a871314541c44a239b260bb24a3c6b3144525161298c0e80f73a2403d44e385563aa21d9c62701150dce1e885dc861f148460242e7889e230216fc2e904220dda10fc23506f5026e18782e880f70dcc04d82e700f6087c74189471289087e04d807b06e60b9c657843705be087c4a284e280f70b9c10f8373013601ec54c8e83076609446c44a99995e03b4271825102b60ba40e981610c56001a271ccaf1b162c3a173c09b043e0dcc2718a99086e13442af82e70c412a662908cdc94f709445c749e984a227a2524c5cd0d563a421d9c43108660ecc06e80409427005c00c8a12906f038c17847ab84a6188210fc373043e026c16dc4d11659087e1b9809b05b61424271821f0a3a147c66e8d8b16921eaa3e1c56b11491eae3e187ab0f4e2afc3d2462b87a2141a10fc4e306e6026c16d8509070e0e14524803f0a4a362c21b80ed0862063c238862b106e087c0cfc251033d087e2428e09043d067e269819e906f1f0c3d3800b0f7631643de462b8a12123c41b861d0c5520de41b84d31ca213ec71b48378f86006400b87a700161eec3128a7a901307340b144e381360dcc2718b2c8f03094464c462b8c420b7c12886750f010dce1c7837287a70fdc3d9438f8a2a37fa1c5ce9310ed0dce04d8e0907160e1c01f82db070a14940c7851d071e292471f83f7013601ec28483d31cae0dcc2bf87c30f561e9c3ef800b0f4a18ac2ba84e9996a1eba1b9c3f70c3e186c64c8b351d56142410f861f090a2a6426084bf09f60dcc14143d387160b6c1c3803f070a14940c7851d14920fdc04d807b0a123ab41e988370f9e1f7c0058e691c010e2e1fb8809071e0e2c3d943d3890e1ab434a438b8a32144c04d8809071e39fc2058e67070600fc208838b09d20fdc03d857f106e3abc02c8485047a0f4c69e4be791be16d44734b3b8d822f9a404c3f70a2e1ecc16d8e8b0a2e0e0c1dc8e7f0a2613a41fb861f013601ec284857f106e305c72b8e671d5e121426084bf07a6053c1b982e903862024722862b0f5e261c3c18eb71c762cec4424e3b9c763aec67985b514ea218a75dc5670a85305e72285091bfa39a431587af130e305c4578ebb0b6a38d45344ebb8c561eb44bf867d1c4f11dc45143d387a6187c30d84fb07a2058c1708434906f187c30d88371c4e056c6c88e509d17382404d4e278c3e186c71382f102c610b427d86989c5f073402049e983b20bc216dce891d760e1429082da906f038c2488e2e85b73aec1c2809b00f620dc6c5805d0a3a3afc16d89e90afe142410fce451cae087a59ac4d300ae015407185dd12120bc24f4c7c30f4e002c3ef87cf0f7a18942278e8a85b73aec1c2851d0136017475f8387007a01ec41b8d8b0a123ab46fe8e2b1cd218ac16d87af13d2275459a4ebf9d760e1c01f803d013601ec41b8d8b048a3afc18382e91d8201440ee4ec1848a0c1c1748d8b02aa27a275fc09b00f620dc7338d8b048a2f6c2bf80191d7d067e003819f1ca10b6e4688e0305b53afe750828b053a3aa2733c0e3091210d2713c2e103a638bc7138e669d7713a404d807b106e362c28b8383007a27a2757c4e909c63aaa728ce51000d3aae71b8cbf1d01399e248800693d30914183852713d120de12283b314920c3c27482e904d61574072883703a20734733415782ae37c274ec1a50505026e04d8e9d1bfd3aa607080a89d4b101c4ec4abb84860a7c55d862102af055c4014e9d8a2a026a71ac8df089e230a5acc27704e20adc04a44dd8c3e10dc0768b588137026c71a84dc9b9702940b3409b89ba144c04d4c1791b23424460481b800e206a5b1c04d02ce0a2208bc47116c5026e26e8519022e137403d84e90136305c6e54e7d9132006c4434e5f912e006c442407780ee005a6e5ce5f04860a644cf8e7d1576372c74b4e0f8116224a408c89d089e224a04dc81109ba01ec04d40e1826603820efce0f11c9038609584348137379402a84e909c6145c1c181df007a013c57083f701c2029c03f899f0135048e2448435024613126a2c3a31a89398e0e5822f040130f600b80190fd1204660b84dd09c601ec5ed8e7f187a20442af824d16ea3a9409984349b3f11dc4494d978346006266bc24314b9305e28b84dc8db70e8c2428430822f1374271807b0db619d408b8c171b2e335c07f8b590c41335e2198437091e2fd208bc4dd0db619b433a84e300f60fdc6cf811719ae3a74717c6991d5210d208bc4dd09c601ec08b85171021367e26e807b1b3d1b6e26e807b0db6367e2488d031b2f124402b84e909c62fd4218861f07ee1a64027851709f60e0c0b1803f1b2d1b9607f86e48db7137403d86db1d5a0fdc30f84e909c614246cf848f0f02001c70fcc2b0bf5367e1fb86991d5238bc21a4cbf8c3e30ac72946db8db6137250dc9071061204673f8c3d1d72001a3c0c48f197e1f7a36dc4e30a2e39fc1c18621086e00f45ac44dd89ba28d4408861b0c3e0fdc33686751492286c0278d9f0abe05645a6416f8db605ba07bc78101ee29a26cfc4dd146a20441fb8e3f14920e1c01e8385071e286c755804f1c3e367c2848e629b3f292403d8491086a04ac5ba4a1b90220e1c01f803d14920fdc30d8a351436)))) (q (q (ReplayFast.packedGroup 6 0x368e62c8da29ed700c417744f189e207f42764f6981c611bc4f4804e9ecf1ac422f80329d6b0cdc34a4817902e3ad27b2c08704cd3d8e01e803b0b613d8641c890e9ebf20d44874f5d878616b229ac2bb0d7a14d431d466b8d6619ac019421b84360bba7adc56b11093d663308bab1dea15ac70143f3810e02d21dcc399072e0ee41f94bcb88ca24744178bca831f07ec0c74ba983f62ea27abc01700320a1a7a3cf471d1936b66d6866a9eab191422784770d02247e48f83fc920316c478d89009ea7166c5bf4f51807a00ec2d64f4f807606144ac4f4d9b161ef27a5c52f056a35ca7a4c4f300f613ba7a3c42905d923b60268167049623b2346c5611c421a327a2c7b103b904f6228813d09450afe2048539057d3d0e5298f1a9acb1abc6b2846308ca0c5c4e9866e9e8319a47084f3f8c961944473401180221f4a589c98713561d7c5898cce9e7b093c0544f3b8d8208d42c385c30c113ce622f86b10b1e19b279bc2bb0a72190a1f7c60f07de182268ec2bd0812347279aca7f10c535f619e8b62980f0ef41f941c1846e06040e049e1880a0fb44f049f387d227ca36cc5b90db10b262b382c885fb207c17e478184a61e02318c6250c6119ae3358bf697030c6c60349a18c4a2682188c3111af928f635a8bc316da11223fbc6b90fee28f44ca4b0f920e2e02519ca33161d332e5ad8cca85931954164462d8c4a18b217ec64b05f9310e3128c428ecf18943b340258cf20092750c2991d4113de31284f68f0318743c042df86660b7a5c7c245171d36261288d889ba3189474340f78c4a03da311c6250c4536be2868dd08cd719ac6d74d81807e3602603c03b180d31363128c4c9067189441947c18c4a1f023a8c2450ea1011e12a8046959318945644f0589123c126f2c33b1bc939a60298e68813700fc04d4a698c4a29a26f0c1351bc139461288e509343193c4d04b558d822d52397c51d0e5d2b8e1208ae291df18944774af18c4a2bc2320c6250c8119ee312867a99d71894675496b8c4a25aa783c48d1e0d3b7611b8edc86b716841ad4481848e120257ec4d315f937de1508df69afb090c6be40d38c4a034a613c4d5184d05ee267817a997f186c65f4e618532398205dc6b9017500c60ff803099ff0904227864b19fd070615c81c099cb163c6724c178b0e305a748c4cd0b1e3a442774f338c36255a091c45f024619b2798c18319ad35c60be8d709e5f11dc5934db19b6235ca796c3bf09d93cae353863a9e532cbc793c9eb14fd1e7e38c879e9e4b05f44ab4f239d720b8c2af4c898d7e101c6444ae783f60102530c24307ee298478a8ae69e4301c407e8094857f0afc31f4ccf847e15441394af588c624743ff81fd0cdd048e57a845f199e26544a483bd02462c224fbc9f71a4d3c7e5c188c08cc71efc3314f1d9cfa238278dc3c30b61125e26784969cab001c72a4b61848e2d8278cce97100534060028d009e2f1a9c5104baf919a232c45f8e03175e2b72531c40714c53c560a980189d43090c6e38ea096bb27544d58b5c9e271f145d54f1180ae00f422e839d161110960fa81fb06f5073e48e84250b2e073a787c33f068233ea545c44f151505ee2d2817b09e53c361e783a69e1705fc66b4f098d5a2882783c6ad15493c164ad854908c2035c21a4cbb830232ea735c82506052fb67358bed1d693c0e1d187fc9e030cf434c480b8746202a525c005000e292c3d34eff855a05d413c4de5854237941414ef3867e3bca77ec23706e93bee01e83c316113be6323865c88df0fdc2374c17899a305a77bc3b508712a362198a8d08713bd617388d89de70d3c4214d87829a1312346c68d1b0e10e2778c0c10f793bbe43d829310a103060e880c0998b19446624eed91fe19d2775c1d902c53ba62bd84530e993b9e081810504e53b9635b867306fe052c4e941e783ce1164181480984a22022771c25105dd330609a8cc08437086c1754b0988622c2421a4ee19b260ccc1bd4edf8012025276ec2ad02fe06da76dc651111d3b6644982411101129e0328061094d32ae1268caa9daf092c1988ed59b260832769c58105f62eaa768c65d0fe22042767c4d5182e001c2e18ea69d9b0ae40a7837e9d970e842bf4c3789aa094461b4ec98afe29ec763c3a11b2511be129846e9d8b0d141a18cfa9a03001c3d34743800a340237fc6e3094a0f6e3a183da841b0bac17480dd1d89082e32886fe835b08345fc8203041606b21d7c3af09b13b160e880409d8711741e244138602104a760c3db022a1292132c1ef04c903d622c80f50cc13afe3608ebb829e287a757c30d0ce53ab60b58a8e976b02744cf42c98fa20b245da4eab8d820a641f5860507ca36946e383769d53371c1424e93852a216a6d9c03f1b653a467488185123a317a748c1fb0b1e13340be87ff0742076a745c7af0f0615044534e019c021f42744c45908ae1b5a742c0a3002d39a602780511ccf0a645b14e3f85220a544274e3b9b26374a716c30903e60ba2700c7830a81374e1258dd29bff113c4514da7868a38b2060c25301812836506867e88df039449a87b105d610e462c810d076a11ba5dac9ab17693626184815b1011351e1578da699f7001467d4cdd87ee013a66dc61f05e132d66a3846e995f170c66d4ba99c962ea262cc45d1d09305e1d185c10ab1087e199821e94a7) (ReplayFast.packedGroup 6 0x2084387881c9d03143c4394d7f806235fa729c24904e5393e71589ab0f06197465a4bef85722fba073c03d009e039a723c8df110e0be444c4e218a4a066a6ebc8870a16220a6ddc0210729368e26980509b1310c421983a101ae2f247514d83899a13c26b2c29d0509358660280be9a8320bc020867503f613ba691c8d11116387443b4bf589963e1c5fa84ed1ea23db266ec19d0a09336e46f850b11a11396269804e80f7139403d4cd591be23644c788d0996b237c46c8d7511a1326e7458e9499231aac6ae4c0f8bb6066a5d9c9ad18392cf646b88cf0ad6238a594c50f10d12a9646e88cd110e3874439419b83361412345c5c50d152a660298d8294fb13e41434a41817a0dba519c0bd0515281e3538491154927f62e98d6090171744405495792ae32440c3803f07050e261c4807a928b36ec401484b8ba6158200cc01900a23e0c28284d10bb91eae06087ab092229f23d5c0c10d4e0cdc53e8aef091e23b23c0c2b7100106862698251000e393c2ed81a08cd7146c31cc6bd12ed109e0d285048183030426884d30c3a0cc41528e9d1eae03941b7435990a6021c43e419f8a0a014410c89fc818303040cf851b06b2038c09a8b2d0c3e109c3de442d80aa013c129836e86b303040cf851b07ea1af41ac8498870b2904003435987ea0e140038358870b172411a8a31176612cc770419f81820e140718135033e27a466e80c1070a04d4071819f13d212244a2862087771914594867c833f0e141dd8057033d0e3e0f681dc870b03041c28b2d07ee0e3c6078a3509310e3e216861f090a18e41c785210f5518e62428f88870b0e14237c3310cd50e16060846f0a46145429083850c3e0fdc2168c99071e18ac24281591a460bba1c2cb4908de14542908523070a326407288af1c8a28cc6e9438581821214740833319320e144fe446f81823e241fac3d109fd0f2e2da895287770fd464c438987820e221c7c00703a6391c178438584320874283436f9e8a0bc21acc489000a3e0a1a8c21704261402100c219043a1402060c3bb1ece030430d84d309a2080428d86bb0c72100c1a8884b00a2013c40d435180a6171c7be846e84030eec06084d109a6186c100884b00a2013c2ee8d830a42206a100cf6700a60cc423740c187760304100851b0d76171c1f2836f0c1d08061dd80c10f023d9c59e8c9b040214541c785a706620d445038d9319690d4654c8c5884031afc12885030c7618e40a9815908063ccc1c285a707960d441ac820105de316406e8a0700810f2e28181531f0e362462c83ca940f0e745034cb584a20ba417581cd01ba10bc503804099372d2459ec0c11c420eec3c08f848f9f189c33f4781946a0e8c2e88f031c42316421840c18182146c57d80c100b6146c3de884b1f05067e128800900aa0cd42ee8f9081831f3c0608781033e01542ee8afc8f031f3c06082510012054c28387811a812a8e54788a68f9f03043e780c110963262536cc9b11510f4e66a88d281830eec0608f671b4e0f4a49aca6d09dd0f4e7b48f9681832a8c29083d301811eae729881a81832a8c29083bb1b461eac0608f931019030649a80c1000a00c40014aa39f121ef43d5c7ab009d212e072884b12690eee19883ba946b0e8c2e8895492cb0734177484b9dee2cf23e7c3f719311ef61fb8f828f03088c2ee43f587ee1eaa1ddc3bb1aca11bc28d878107ea171c27f478189a6132c13d87bd0f9e00643ef87a7089e11dc28286270b662a8a1fac51b07ea0944520800701c6109e17881590a050fd66b2846f0a363e0a1ddc66b08de212c1fa8965196a1e0466d82510776140c29185211a460bac2138620877728d4335815b032e364c1dd85f51a47391451988ae99b7212c64c4cb580b2294c28a850315ce3d7427784ed02a60efc0ee8cb495cf1744642484b8c36134c265884a92cb19ac23789651c8a375c57382510442148c29088af14663e44174821d0bb92b9e4b2866b08de32624b2cf950cd719ac271c6b313650fd649a8ae707ea25942718c98946722b471582f314663d621e5c50302b6364c1e283cb09fd32fe1e78afc95cf24d430d84d309a23a0c7c585231f190fd66918cbf19b6348c7b985a7126a0fd45734f739a46375e28a82209a47336c49a8dd699b71acc019478197b63d1c7a144e38f02068c57e8b7505060f3c2714965926a174461b805290973e2c4258965002a348a65fc5210443140c27f82210bb92b9e3c08c99070a18847c885dd19b63dcc65f80dd085e0ba41e28ae69f2b11bc6ebcf691f2a14846eb4f97986e174c0034dd79bae38da7cace371f27174c40d4e8389a2134c30d893508623a0c7c5890d0be9312e62588c8834314040d08159106e360a7c8c5071c6e056441b4d4183462bf45ba82830bba0aac6a04f8f8b6a22a27c6c93508623a0c00a890d07293d1e2318317123a119447f81d11e8d2e1e1548b869f17134c3d94f898a0620ec27f4f87879e13fa7c2c7810c413e0e00c85029f033c841774f7f84220ba24fec25313f93df61f284850c1e08e41af8c5909893dee5d685a886df1aec11c8c59098a0dbc31d4f7994162eaa7bbc28b017a0bc25e2c6451789336e7b98cdb08653dd62c384cd195d3dce49a81d300a108be1178ee09ee31224242881a9edf13340e8895b0abd3db627884ed076e0102506c6451419)) (q (ReplayFast.packedGroup 6 0x1dec1948c3c924324847c1401982ce01347cf80189917189c3b9847d19153a8624e84951e2e006640d8007000a3a8429080189f4319a46f14f9f854a0a2619e82889d431af44bb8533103532ce4dd87a5983a0a34003800502ce3a843d28cb318a53a8600280671d4234623fac007000a142c3fa8e5497cb1adc5f24ae595ca26ea7cec44f11cd3e6e1218d729f33090c15886d1133e068c4a24f97863a166479bc6b70cdd2fce1548bf29e271afc2018f369b4716fc69b4ca9905a020c4244a9999523c4a272c4d309ca368c54c4c2f985e239a7cac29f0a36090c6e0819d0e13314c09887090a092516401806f12893e4e6298433086e3e461e68e809f1b06446944c199832239a7c5c8b3117615ac45a435186a228c24b6c51b12d906660cc84789f0f10fc20c4f858c9a193c45a496584a225927c1c6710b2e2db27bec18500813dce6e888e49ecf05941344f33888a3cd2781c9b7117610f446343158cde19b418a8b6c9dfb134477cc52311e13a267c383a69d0304cc24a4e67837e06f411b818c96ff01044178b7e95a32b446df42b3811e0aca727ceff1c1709246094499811e304a159c2b31825125624a8083093137be1e1846a95cb2b9438f42b382ea091c18e82b29bdb3bf40204ad18a4a0ae400f8ad11d0936762928d9c9bd722dc16788c29b6f016402a8233037e01b41ba4d7d9b4a37bc0204d658106125434b4d298b661412684c4cb0a2e13b267cc4670ffd33361548d28996b3d043e24c9d8a720ad46d84c9b91221fc443f4c1f8c3a140a5f4c4cd12b613cc0c2817d03b60ed40204bbb977635d25acc3f5044127b62b289ed161927362c689cd0c112c160fc81ff06f52a560c284ee8baf059c02685d69517146439c4a738a1a159c26c4a078f2a17ca243c6251529020e04184871e111eee00280070f75202e11386e28bf715ec67c433f88ae0fea0f3c17d1e9105b62e68d5a8107079c2fd85cf190a079c3d5833f02da17ec5f4868b09a2340c041834f07462f6c77d880a91db148c58247bd8c362bec3de45fb83ce281c2fd468d9cba2d622fdc5fb03ce1eac19f816d13c6001c073881b0c3614847c445fb8d4e079a073c005151a29cc00280e7074d16762ce860a8ad3226444a889d10222bc20f3c1e70ad217ec1d185d509a23c0c2b084170a0d0bf640f8e8905f917ee0f3833f02da020e68185cf09a20d3c041456982da079c19f8d030b9e13441a5869101060e8c51a8f030d19079e5f4816d03ce32446fe43b9976619720f3cbe9067e05b464881e7067a288478085b30bb223b460f83b911862264545888705323704733856910e62174530897516a617ec3d74a8b8c4a0904675829115160f5e548887287732fa419f816d14423c042ec88ed183e079c64e844f07ae32d460f8c911e0217642d9833d0532090c6e085690506103c530802109f62d4c1dc8e2b0656326a65ac44f192218945f687c513a230742888cb51522219c67f8864996b14246ce832a993b0cfc0b68a2111da0cf446086fd193a0a644cf8569025629842198b5308762bc445f4c9d8ace224c76c8881162e20cc45f8291181f2a4443648ed981e23b2545ce2b1515079e0b68c9117d20cfc19e8a211e0217644218c0f183e22740f3888b0532090c6e085690506103c01084fb077222b20f3c241193a079c1488a9110ed303e19e824b01c6303c1b781a3169932763128cdb19392c5e3128b169923171435586908f9b1f347424c0f81c60d2c1754c0983de07725f4c16d168129ae16585468ad3090c2b44993833a37b22b4c0a51ac908a62b482290bd524362658005000e3e0c28b881a91e71ebc60e480d8a2221a23e6c4d311e51ece705880c8cab0cac46e8e8111990cae604832b10e912464548491115517ee3c18cb5089e393a248c50b1149123e4868dea867f2fa40b6c491091e05b419f82a51af9175e68c89930e850cfe0b6833e87af001400387bb0c8e013457887b312d2340219fc491091e0014003804d0fca1eec535816711da333432a8ea10fda34643a1829103cf090462641a1809a3a2c40d416d82da13442eb8912833f134429189fc8227113c3d787ad0f6e27444c3873d0ee203cc1fe871f0226128a0b6c16d0d4e3572082c37706fa364c6d281ff020a0c9a0b6cd5f192237f40b68c910342067c2ed8c9108e21ebc3d689ab0e7a1c7c04e8e21084e357c60f833f0a12145c71581e70cba38d477a8f671c05079e4cf8d228343357c6488d09033f303c60e416d9abe32446fe8491091e05b44dd8c1d051a14240d0805104a636da0b6cd5f0bb6324419f84710f6e1dc450d85fb1a12067c23887ad0e7a388438f87af130e1edc3b889ab13aa0b0428485171c561f345528d2303ce2214799844f119621c4661829102da25ac1eb41e79df2079a3e6c5fb0f9a23f20f3c8c3118e22fc4368b3f176e263c6938ac103cd34263d78987114634244564113822602b44154f5d93a230727abc5131ead3d160408ab49df3113c77c4c0f8922123c6078f45119a3d744544f458bb6143c7a288a8981f1424248848f0a22142c7b98f5d181e21a27b9c5db114a38844374f6788fe30727aec5171eaf132c7c44f459c4221ca799c7af13aa388477bc8c1117e2204693886c9dc3132c2834ea387c60e6274ac3e30c1537760ce8ddc9d17171428e85049d07) (q (ReplayFast.packedGroup 6 0x94c02745c380123c5427d84ee8b8317042e180049847308c0764a638d62298a745c8af0d6614b44bb4e87810e142c55a4e69848a0bba72ac98111d1394e3e289d111d1393e2ad83cf0abd38de2ad8561076e0e92716c2a11379377615e89909b5b10f445e4d95855214e46244d878d621f82656c8fb18a52e7e2688b9e925724ac6564d8196e619ba6bbc5230fb135ce2ec80049adf364c3598dac9aab0bac7168101008127ae5d389eb1a5d28ae2658a2b09de0f046b741519dce05426a8c1d91dc534863608d869827218c2da885a97df37142ac8003073e00120c4c1fd03112d4628c8bee92cf187c4b347e589a2173c34187e48e37304c459459589a2262a240c5951a02120438d8e0b0b2200fc01e848109a224a404a807516a11c6e680848105660ab470582710e3607f42d847b38cba239a2cac7b30b2a340629189a519af0d5c6e045958f660c1c1798ad1056616544ad856319ae22b42b18083181a197c3e289d1036a22aa66bc30705e62b4445581b50f5e26ac4568bff0cbd2b6646f88b7194a34bc2228ad89823124455a47b399ae023c2688c110ba21eca608ccd7011e13443d98cd70ba6152c002808f09a20144680861f18213406027819702c533ee2e9800499af0ab47298cfa99670cd40024595807a00ec18d80931a4216c2159c31d1966335c159859511fe165c0498e4f1a8d335e18e82ad04761adc4e9899b020e3b92159c2ad063a02dc35082b3171e09ca159ccb301260aca0dac491183902de1568cb31a020c740ce8dbf1cc2335c05b8503036a0dfa699c04108d6346611b8ecc80a3023c0284d018c3a134c24c8a1c99f73bfc0274cb39b7e3704730806f1aa13266686867c98e30fdc0274c3d988219f2609c50b116d2fbe2658d72971f1874123824919312b4e2918a4b8d6626924e0c5b511b926fe45988b5131e22da029cdc71b8101460ba804f809e014c02880049317152427f496f876215624a1c7af12431114496490d8b160fac30349039b260cd41bd481b829e10145f747f5833a3e0a3f7c44511711fb62e487cb8b8e00123ddc4c509860fb420847a78d7226541bc47a58ba237a2316c6250c5a3a1a3d1c8e3077623923c6c6a712ed1d0e45f850d10d91cfe459850d10d51cce3568d5c8dfb07b411e4399880a007c1cc468d8ef625bc3b94685869a0d3c6ee80048d07105c2b046358cfa083c340453785722702297c52f1e5511fe266858f0cda13b41fcc3bf0f950d8e1a7800486bb19c42348cb084f7157c2ad83cf07490176122831305de2e3c01d803f03e611ac02e409b862609141ae809b09962d4403a8e8e813709ec189836306ba00241228313137e01c404d892886c7091414f82730e66091414f82811b7e09c413982651f010d7623f86af04f60914189836300ba0fe414f8273012a3c845b982ef03b20d721fcc53706c601742d2858f062609143d5827b1e422e3c1fc89428a6f34cc0be835c86c711fc34d82450626030456983630d1911fe29b87ab08fd14de189866f0ce20f0c0d08245001214dc65880410ea201c46c045378076042c494447f862619bc33883c30342091456981f300821a340858155125109ee1228313056e09cc04782710f56024c13d836382aa0d760298051009e006213dc245062609ea191c6850c261a0a13dcd951aed068612283130cde19c44b8882f0b4a040472e817d171d059e2ba8b9c802b0c8c3374005800a24346804005800e001402680151b9a1f943dd816700161cfc00c8cfb0f4a11fc4744167802a06846e640e78a1e3ab205dc57305fe2eaa04cc457004b15c43a64015809a059c31a801919f6097c3a18625000e00143d18015065200947348d18802b0014003801919f600544218cb30f5a25fc32286250cfe1a042d9847108fa1e3471b80070c3613440734015800a001c6098d1904be1d0c00a87a702d6006467d850f1731005629b87bb000a09ec3f6825f0e86006467d80071826346433c8625002a059c05d86fd01161e8c1868be518be25c4005843b0a222d943c68f4708ca0d741b18099017e25ac6aa45378fda097c3a1801919f600140038c131a32019c3d6897f0c4a19345b5867d004a1e8c18687ef1a021fdc29b47ef84be1d0c00c8cfb000a001c6098d1900ce1ebc4ea8e1d1a4e158c79b8e548fdb01342d985050fde1eec2da87ec8fdf01344ae47ed9caa147440d4635866218d23d2c167009a0a34144438792420c5212fc01919f60e1c12f87a48a6f11dc37e4387803233ec4dd825f8f5a25fc1c386fd0a6e37340038005187a0cc4194825f0f451f7641584a28a6f0e1c02687dd0e7e14dc72a47df887a262a3eec01919f63074026808318e2006467d8625000e00143d787e50f76194c6098d190fde1d7a29bc23b1d161aac28f85c507dd0e661f6853707310e1e0b3804d070e1fb46e6473f803233ec02685090a162dc468043ab847614dc5c24387800e00141c387df05ee206c33c804d1e2e1494282878d145217721c3c81b0cf2127400c8cfb0c4a001c0028015009a191465987ad12fe2a4429285050b6619f424183ab0bba08ec36083ed0fba18441e083868757001c00287a7003233ec65987ad12fe1ed43cc86450c4a1cfc02687f51f06002c5258af10bd217ac1d583d9136a240a7c1c51f0c793c5e00c8cfb000e001465987ad12fe) (ReplayFast.packedGroup 6 0x1d7a4cec3290662279c328889893230a1419e88e11c2e26723e6c0931cc1097612488a911d6237460e89bb0a120a3412e8ad104860c744398be904e2143c46684cb030a2dfa12ec88711d62374033887313760a3460e85090f9a1424656424991d6237424e86250156237c12e8083116e092423987570f5e10044dd809d051a27bc4de8991110d097624e88a91c6a289c46f88eb11ba1894055883d11c2385c361811313760a345ab87490f7e1da41fe86610946020412e82f30272221c566827906f22b445acc2151b712d5e4bf873d0d0218d45c1811f0141044e31287ad022625fc31a499d937a226473e865113392b6e265851905661ce2516c11f0de9289e46f864919ea020c45b4991945a22624a8c2bd16ad251e3e886809253145464448eb9a2622a2272c0c11cf90b4619e869309f617646ed8b62856b0cdc1bc4249916e237c461843f1259063609a8f888183189c47040958a460252051c7ed0a0901be0378ef90c3a3f0c0518dd4812b0aa40ce82d1148a3b940fa818c80df31a406082bb012a0fdc004806f0a4602e40ce824f1baa06e405e818d14a63e4a060c2bb13660d8477c861d16ed02564a8804e80df148c0418f9500de3f0c5ac806f012a020c12484351b7a030204ac5230106139401e80950181092603780831e4203067ca8b8f11d501be124800901823404494806f1b7d048e4648adb11cd030615a803f02fe03041248da51c35030601d803f012a35f205cc0b90182118c22f891d128e1acc4ca81f9054a0dfc1bb8127172d02e60608463123a0aac4a386b3132226540f981fd03f20dfc05c8123144e1c14126804e944f18841fb8e0d009d048e30e8a7c8183048c1fb86af0106030451389470d662dcc3388995129210dc26e89df0c4229f61528a7d12ed048e357808301823c347e18a27128e1acc4d98b730ce227e426e818f009e3f1429088af0c4e38e40918e1f1ee13f163578fc31e1a020c06089470d6619c44ca822100ae0fd477d4fc389a6013a475c04f056a23aa786c9470d5e0edc27285150b5607fc359867089cb3c342728e889f832214326888c97ef2fdc04187ab1cb52fde7d68d6f17ee3efa7ddc34b000935be60d8fbb11b12fde34d803317ee0cdc1e18d6e9f7f3e1446d865311793ef630d8ef89f77194c45d4fb79f6e23027dcc8bf118215944614fb790b622d46f188849f6b090430c4fb388ce2652357c51b0d5e25da7d8c8670482219203fc07f009d3ebe34981350d21029e44f82411119005e05380169f5b368444b8657116935866b0840c87f30fe43364f538d4e2caa6aac14f0d820dfa509c5291ea505b60b68faa818f07e45b640b1816218940638a1310ce2e040454a2d88e6195c21f8a2d165e1f143df87590e820b3c378c6f10835284e198828d10ca0a4c509884c98db3a7414181a303b92f16305836b0c0d2e8e438856b10dd204e1e180311aa9031e058828d10ca0a4c426881301061894063808b10ce284e1258da90506028c0d18a129027189443280c71746093c1268812974721b443584730c4a21940638ba30eda2f1443b8f7f0116219c1868c6c9eff1a845a08ae11b2f3e043494c6d90d611cc2368139087a128a5e2c7c50eda10fc32484a30cc22cbc09c82f308da219a5d1c6250eb231b416740b18c4a2194146829301621b0435688790036219c063884d049636a4346c2830917028c6cb446d84960dd423681ed05d111b61258f7f047902c6426814f10ca189405880c706fa0de431280c703ee08f44d3846d0d2621e2236c625018e006c433824b1d39031e19e833110f2006c43340b1909a053c0588a1510ee10ec6fa8625091600141f280c7013a1a3401f803b047211b41bf837d01060bcc018832910f22f14044468d942a21dc62c886b0d1a0de4179810d1a620c9c3e287590ee61c7c43c84710b962492346c329067a1a3443c4a15942a2db2063c84d029e02c421d886510ee031c1bc837f06520cf4198823910f2219c62c8b2f174621aa063c877109a053c6fa848b000a0f94058843b0c4a0bcc01880c706520cf41a988791c862f162d98bc4818f0434426814f018e0df2245c84d0162053c19d80a51f5e0de41be810d018f07dc24540b1829e37d443280b11f5a001419d80a506f20df40fb80c7080a301405f8109091736a419340c7829e355c06340b1829e37d43128faf000a0f94262848509160f4443588790c9e02c41bc87a7061a167c4338b550482142469f40b188e20ca419886810162219a50ac31f14293ebe0a7833b0f4e119c2cf866c9beb08d46fa4fad87ca3e9c4344fab9dfe28827d4c33d16823c1c349848b042e00125c0c5c51a6d266e0a786b7055e0c744cd837f170208e44e98b6d1f493e9e0a784050991036606c804e9f4b0c74792c6b90ce537be3388def0cdd36061928d80858f0b1c23b8083111900460088adc899f133c7924497969e125a7d1cc6b115d3cde79b8473116d3cde0418e169c170ac46284a6f899629ba5f4c093053a09ca4b8c2471c15023e0478f36834306842c78c2912e200040868be89f3f02440274f838b4a2a524abc5030346255a77fc48b1dfd3e061e884949e8f1afc4d24f3782fa013a78bc37906fe085411e4f158a5a2dfa77fc48d00091c260ce851f0e122dda6ecc2a71bb13b9626985029dc734d41e7855a84a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30725c9c2430d1a0a12421ce2b051a0b4c6398b3d1ad237cc60c8e1f1c46027405288431bea053c5c94e3986720cec0024e2384863aa270fc8ad1c56387c02b87ec972738645c94e1f9c56158c6f54c739a3a22b2169c2d31c2e2e8c14a8b3d051a38ac35e8c729c373d6c44142d390ee218414a8b3d051e222c71586bd05a6269270bc85b0ad62162709c6c11b4a0de41bb814d1c1b08e402046979dfe1a5a6f9ce2b0b8a1aac3498e2b0d5617142b18ef3115a37ae28e83e30c0d379635585c516550c461888299066226f447e8a4980ee04ac0044141898e292477f4115822a05026decc1d135a104a29bc14f0d8214da6acc239160a184267ac7ed09fd1ef6447852119ea1e3444f8dbd113a1ef46278d590cd6281432e87c90ee21f144478d1310a2224c3138f2e9bbb1ac46354d599ab236f6359888f0a4225da6acc88f0a4235643c6889e9b17342c3b54d59989e2274447803510a21ef44128cf51126189c685847715d61d5c4f38635013e0cba6a1c2a50c85340614f824303460a0c4b180a9826202a2408c4d101be18823decd01093a10f44088891111e02e429087bd015f13440574a11880e2842680c89319eb32344474ca588e611142f2816698df10246ee4c6d829e0a8c1be4c69989e0bdc5b1cb631f59313e44e81d501062ffa611c3af14d1303e15c8df2810b02145644be988ae1b2209fc115027d2e5e23d8115094504ee23d813a972b021c5644b8f813a0b3a5b1c0831cb52d6619e8f7e96af3bfc34a4b1589a63a5a587c69b0d252bd63228b0e95c7388c7ac4ab581063d32516c0831de106d631481b48dff25c478c44818b9e1bfa216cf9509010826313820887ef013c2164247848e0fda4fec24317d11fae3138d42849f3ce405c41cf839e31c2074c7eb0171037e126824e809f037c027408d811a013a039c073009d01f603e804e80eb01d4027407180e2013a004c00901d102a600480a8908f021c55a47058d5a211c7d545d790fe006c44845d591d6217200cc6a7108e1a4434a85d506820062127c24f009d152e3538b1487ef05f40b1407980f2013a0cfc37f16b20de2003c007099a090c5a983f7009e05f40d181630a963b82091cf9d119102be3828c6f009d001e2c7800709ee175c057812311c6226c462888910be113c79441238106163c2c384f70246244c2b1858f010613dc00380af03aa067c408887b10a21a0e793865c833f158c04184f7000e02bc09183b3113e218c43c888d051e021c57141238b1e001c266859309ee14540918563015e1a0c0cf8ea1033a3792341c8931102231c42b808715c60a3c60740af8bae161c27b8a91015e050e68980831cae39e2057c5d711562a442c78587000e13dc2c9895b0ac6133428a80af1f12048e1d185d10d06140a057cc05010607540a1891313fa227c44682f905560294057812293fb189c71c491391ce189c73a47a593fa02422ebc0830b1e001c27b85930b221894489887b0116356443e81a7099a1e940ce89fd1bca175a489c0830b1e161c31484f712262a4473d49138106001c2c784f703aa158c76887c513a228b460e80670a12244c4334a2d8c4a020c003808b0b22164c2c78d5912271334478479398b2308a113cad5044e1e4a06dc0db009d212e6b88f9f04e5075679f8c0d1139001e00385491c26244a003c9130b2613dc26681d5000e158420b8ee0800f244c2e88f05000d07560ea884a943b28740034913809e164c62c83f70db6256c06d84330912001421b8549099a244a50ecd99109527e65c48878933b27a46e4895489ef256c2c880dd1c750ea66c5804e84bb0e8c6d340e581ca013a129c25104a503360a78405098102465ca8004801728b444380cd047e0c741388165143a237433a856301221c9c00588cc8123237400588cd0a1e0acc439400b82fa20bc048800a819b08fc516888711ba033450e80810d7213da066c23f145a221c50e810b0876020418e88dd11860ff45648749130e25fc3a0876b0f5e307406688e101061a84378846a819b28b4443823f143a0c7413889f91132042c46e86150c2e2ee44ce8af5030a060c48e804110e622dc1d4829508ea033431a825c95eb2374466850f16ee21ca4fcc08113f21ae435088c311c20cc421d823f0c2e331c47e81ef0196247445b8475189d28b646e8615047e185c41e824111320c3419887db198e032c54b86b90d42230c4708af508762d5c0f6837502722e2c0558e1709461db43b4875912fe100431a8a2d0d012d5e21d8617123a22dc23a841b0ec219a44e883fd04ae26ea57ac23f048222643ed8331198e0c3433a8af511fe29ec06c4af583e608fc6364a9786620c3401989910cdd13de18e827108762db40fa817f030a0dfc43988cd029e143c42e829509ed27e618e89f90cde042c57a882f03fa23fc1e18a3908d5084e14182131f5526461e1837906ee041c0fc80409057127479b47e58c4a143c54b46ff89a21ff43f246f195860f0c337425d907a20ac37f424991d62374312825d0f5a1cf45ab809d0f6e1dc44bf87af0eba09244c886f111c226743f4c19d0fd11bc6151809d0156020c5a088b7137a11c421e8899194a1bc42514991854623ac46e862504ba1eb439e8b57013a25fc4c887ae96af12745c18deb010623824c8c8dd093a18944de8991047e090c78e8083194a) (ReplayFast.packedGroup 6 0x1a429687810efa050c359847e828701a4457852d0f021df4266881509de0594276838115be21e4473812314a222343fd814310c60a3c00687bd0f5609ea0a1c77d0a5a13342768381028609ea5c7cc710c41294656f88af00d21e043be84cd0a5a2054276838109de0614020817d1f3e239c56c812307f619a43e28d370cc1205656f80690f021df446485630b1e001c4738d11196a2ada3c0c11d00d322bc43c88d30f0222340b58adf00d2347463788e111ce048c56c850d0aea2942034c87911a61e04446816b15be2324431828f102a1abc47380691a92185405387490f561cf445e82a5171e26f240ac863115e14844bc88e110f21e04446828f11a62b7c46488e7102a1ef42ba850d0f56260c65288bc8f0322bc3c0896d0efa01d626880749ab734c46ad8d2e9c372cbc4464075853e090c68080749c1705244814df39232354256ccad9181936b635f808a9b0f0ba41a1c34506860012668c05900aa126a56cc7ab1a21050e20486290f561e0466681428efb238446d8ad90f8a1de46a1888d19a202e44578d9510f2349c469852d1b0e1df26bac6bf136133466ba8d43111a2b643e2877911b623844578f130d7e21e46688d2711a535d64738cb515b1350e56c87c70f0e236c47088eb17ee350c6ba88d29a8722bc2968ad90f8a19a47058f471c51252e351894a95b3236c56f8df315b2350c3bec8e111b623246d6877d1d16234a3bec8af1b2a21e4525888d1a4e1df43678c6f1e69350e46488e11b1e239a56ccadf1192236c4708d8f15b12b7e35f8fa291d723ac1a785d515be0a9435f8643080622ba342c6850552037c5bb48eb8baa23ac5cd85b31a8633bc46d4d438cb216cc677812314b12e6e2d98cef1735321e3428dc09737175456f897911cd2b6604180b911cd2aee2b38b9a91d7175447085b319dd1fc61588f2a8bab2b7c3f880c112f2237a060c7f10baa19e44758cf3010e196406085b3157639f472389931c5601bc56c4abb854a1fc42ea867911d633cc04387ab137a385c04e8d2f0e921cf43b948eb990e2b7c4d2829f048619e43f880c111d616cc68084ff0a0a186c0ce8abb128a02044dc83291eaa1afc46147f195be350c31f82ab0fe1350e3f8840914d92e8635f89768fe316d43f888c115be1afc6a185b50fe223042018a6c8fe319e42da8e1b11b22e846798e1f0ed626ac71087f117561ef417982a51cb726f405e8dd29c4316d470d88d90b6632140964e1f8b6a386c46c86791826127477a85e2974319e460982b1093a16d470d88d917ee3bd431385e316261daa2f1c4770c4e1fe425185e317421f145bd4e1b95be25e270bc8b70b6a22d256fce1b0b6637cc56f833d161d2b7e56f8e171c37386c2908f8e9c3714844534adf8a42229c29088ad1c360d3c28a85210a122fdc45488a111462b7c4524e1b8a423e3c6f94cef867a33ba56fc43f15bd385e0418df38a4222ba6e3c51518fd356e0408d369a9b38e474e80049a6f0bcc2d14cfb8b7a156a67ac4d70fea30b249cc939043610cc21b83cd000924e6071893899bb19342da8d7498ef149452241f7867a0a8c0a78c6d06f207dc11e89a71ab530663568aee980725c41394bbd93d230dc51a80e319f52e8e07284368b47090c74745798af2242a024c03f0b460122346ceff0d192dbe45b85d51bc6221a1e5c8df079623621a4c6930d220d2477f4ad78d22356c77f46a595ae3ebc6ad800480eb188403a8802869f2dbc352834d069e3bfc4f18004972705241bc837d063208f25b7c6a515dd2d5e043885495df2bbc5ab4a8d8f7a19e43e1862701163454201887c8f87189c00d44e58cf21392346cfbb0d2918b624c80c59d0a03122fec65b07f515c6360823b07da2dba225c44b177912363548aa91dfe1a42213c1490d8217f41f5890287c712345c94371888a29a2169c329176a1dca13ec51f19b904b660185630f86147467a827d025a015c2e38deb18420f8c3058a8d0daa196459e82d318061a344dd87ad12fe0dc43558c1886e319144f3832906e231da140cbdd0ea904b660187c30a3a04b43f68427000904b667a82811c2e19641698ba3025a386c3168a8d167a021c1ff89870f5e23a4287857111292a363358c028c5b300c28e8afb068a0fda096c2990cb2300c4b68b3d0a3a2bec06f827d19ea0b4c1428329026a0d3c0968c191ada3e2c6388a8c850309f406f8e3905460a1213ecc030a3a2bec00b8c030a3a2bec67a85630cb21fb461085050c3a2c540d2827d050201dc0ab800506de386c6f586c10c7234dc3168b3c99eb300c1508131833a361406f8b7718a604c400287ed1c41319e2d98c8a9087020c4b687ab00de022c3de46d58d821fb46a688428ae32e8c32c82d3119615c42b988350cee0be41208f8b14b63364041872908b2306463386c519e21b525c9c3411b85210e3f68005046a1822346ccf5117d15ae2b9856b1ebd0b4e14682d31726090c421868d133d210e71582d310862e4c1218ae10fda158c6e38df31bd61f0a6f9c8431726371c71582d304862b843f6856306c21f0c28e8e9499eb15ac4604c75880a355a411c483104531ce5708cf49727210c1698e2b1746386c1488b3d1a3a1f0e3e188a690870b4c71588771086222c1488c731679210e169828d1c5631cc59e8d6910861aac3608e451832231c5c9832918ea)) (q (ReplayFast.packedGroup 6 0x344470a8007181a26c43eb8bc91a9e07cc18480e5120107ce32c8d4f1a2238540038c0d13621f5c5e481f295cf001c48081d105dd07ce12980e505de07cc48047d79a22118406e830b1aa2353c3eb4a2d861228b252bc489066a3da24d8c6591a223854606806911ca27b40918a57156a26c256fc3a10aae364c0208a5312222fac5164ab580f6305c7ba81b91b9a094c1d083351da9295e03488e5000e26c64698cf514d1155e26a80e50c3a155c1d08d9305dd26a611b804080d32b7c03449a78d6218ea0dcc57f156901a60348ccd115e06e44698baf00d23654091848f11ce24a6470857514ad06e603488af1b2a239c0dc888d12da350c2668c9c8faf094c49c41b9915e19642048ad90246218c7948f35113e1d2433487ab0e821f1445e8c3f08361f5c06582f31ba5030e15081b8817f02fc06184051809192e0a78d5507ca2f7c3078be1006208121a2c017000907be32583451cae07ba1a2c64b068a1e0448ec6ad18322b5c2ec8f0e900b17143548ad687c70f8c36a478181062012325c64b096e26ac17c87811a6222f23c0c91d0c97192c25b89ab010624a43c088d29253020c034806f0a461bb23c0ceb111c1192e3258083096e1e0432c80691aea048a3bec3f50319192e17c84b70c961df448ec34f100b1964781878193562cba3bec9ab130e196445e87d7080e3cca325c9ab0c960be425b8bf300d219841a7865901063c0a11ec37b047a269c02c80551ac91ce62688cfa896f090432586270ebd0c3e2ba897c84c726ac1318b2e84cf3474414426393ae113c2228831105a0d1442082630102021c40c8267125220d2133c40713ae099c40e8805051a325c18789a884cf148c6444263808a010c015802700520be4120826304ce0a3425b8819080e345c7af816b085a207225bc28f103a35d4216cefd00dd0d1631281ef8c96311a0bdce530cb901ee21d808300f6239c0bd81ef00d226c45f984b7023a1df426680070e722c6a0f7c083164505ee041807b11ce10b421d85150a26146447288e113da21e44038c5908c22f2c3d789ab167e2dbc3c088db04963dbc0e88bdb000610a4002834505e101ee041845f123a119403d882f02f631c40f784cb16a6371c28c8b2d1ee507be03d891d02f6119422f8083166a2b9c6c18185030207bc0fd861d017223946e880e505dd2c8e472842d16452dbe0418b6e9797132c216843b0106316422f8461030a239c7a48563000e16a4722877d150623925d7c53500d12de6001800496df158c0038e450cb910b62168083111a2a445834b3580f620bc27a4b1b81061eac65a8780960f01a443c829111c910b61468083085a2cd40c28183123a316403489ed0a262c1c58d8031077e31fa59acdf104f200c47a4442d81062cd4472806912da132c545842d0ef92cd60418b3502fa060c43c82950932218a59ac28d157a00c42658f4896373694583c28d180501ee265807b15cf2474041843b17963e0c0348879111a24bc472491181c62442497c92f00cd2b8e71c80df0fa92aae1218e3293db23844f68ae30f5e239c47089d515562392571c8e514a3142c60e49ed91a6239c4f68e6d099a2384472812314a21f145738ae30f5d2b9e60e89bb0a12144414688791b622e243c04a5193a22942571c9871c51294e1998eb907423b52505c987198527b646988e11192282c09188af11ce239452887af135627b2528cc1d0a222a4443c497d983a16b64be85f289e313b427885ac9417048c47388c91e821f145ce865d117a303470a88af07023b5a4f6cb9d0cba22f470a8517099a001c276491f98ae23220dcc19d03711f5e6888c2f0cc2239a3eace9d1b960a123c0ce1b113d1d0e2ba8b5e80eb32342908074828736046f740758286026c03a45f59c723e622eacf03123d01d6158863f081201d2247cd110f5607520a1c09b14960ac46898971134a00840a187ab0f7a17542388d011f32299c4a283571e42258c1388b1b091e294c21a45d580d238ac2ea85f50fa61f443ea87d70eb21e643b8874310ee234446f88d9118e2184286809f027a08a466547438f0626ac71585d517ee0ac45d78ae30cba0bcc77a8e351d1e2de45ae862701020b147aa87428beb01a419183291f31050e034809b1a2638ac61f8f0302861d343e2866907fa02046808b34828721dc46888df11b2143431389ec81371e0404d824f0a5a25c41588a2b030a050c68485f5077a16b23c0c0691416026c127803500d21e046468f030c4e17545fb8c3f0cfa1f4c3e8866913563edc59f8b6f1185093e24b8069049e282e3d587bd0c4e282a127c24f092f14b44b882b1145606147a381431a1217d45738c06828714b41588d71070236940a18040849f14b40348d1312ee0a9435f8497137a093c05e85911c75282e0458dad18d524f61048a0b174d1e0645d88df11b208243e986691d6d093e266824e83cf133400381e7171d0e6e1f3827b87020e6a127c4ef09da1fec1c0827a813701a4296809b049e29442ea8bf71bba00d43c08c6f116224f458387ea98df10f445b88b510fe2d5c5838adc94a31334672858f0ff613b440acee30abd1e0661f8627149d093e04d8069049e1eac24bc3b30f79026e296809b092e3a4405c4497899614b47c18f15064a1e044b88277092e3e7a3c0c52d1f0605f478a832502873e7c2d14069915e) (q (ReplayFast.packedGroup 6 0x20f44248511038e20841488bfb039725ec0d941c7863a245c62f41b181f606c44bc88408363071c41e850d09ae069c03180650362072c47487b50f321c542f98e830ac6257a0e5c2950522206441087cd063a32c20d8c4d709a2069c35c81b1051a0a54148881910421f34121831d11fe3bb43108271039e099423583b50abd06c63508849038e20f428680fb00c6017c5fd87b50f321c545ad8f8d0361071e07d86b702ff13442de85890ab2181c1d8899517c903ee0fd81c702fe0a3414a829110322084730824315c203ec09141c7838e07ec42288310a1230743db8771089e129a0e3c84502fe0a34014802b0086011401381771ebe069c0dc8841052a0a4440c8821038e101441441c784862b840a784d1039615d441e851d0d823aac6fa8c05098e00140e380fb0c55072e38288490c8a1424031806504561f1c3cc85f3107a14740e58c0501f6071a115c2430a12018c032865f0cba0bcc1388445105a249c638897d02a6072c41e417f82fe07ee42081b98a4220a20bfc1b90f6a1c540bf41b9805200ac0218045004e05dc0698f5e82ff00a40158043008a009c0bb8f5f0a12069c031805f1d0606c40d9819102ca05fc0e5883d12e206e413b41cb89a216f428341b980c6019418e830f108905fe040850914e223a20bbc5171051048e26885071b8a0a1a07dc1a3093103b64da822a81af134406b80ed0372227c03488e5024622340f787af01f605fc0bb8f4881f703ec0dc889f024622340f787af01da01a44728f4902ff234c60e814599ea142c47040fb81f603b46388d450372227c091888d03de1ebc17c80a701ae196403488e51e460e8412388e113da072c6e68e4b046607ec02080db028a05fc2198a8910c60ae41be84b117a622ba0fdc88d00d223940c081fb11a6078c1498d3d10c505fe03488e5011a19ec431414580d223940a58a8910c5048e06b80ed01f606e403488e50cb2051463882e5030605fc79188d3074236940208f9f01b610cc08784710272053446489ed0246128c67a83099eba1db2172c0fb01da05146388d4501ae0ab432c8069048e27b40e58dcd1d720e846d282791cc63e7c02042478fea035a0a2c0d701da03ec0dc86590fea05d44b8806913da0b940a2824685cb05d44b882ad00d2239417283190f26259c7a48ebd15a2020460842e582ea2972123cea7185637320a2c97107461b6c24284350c363c4471e8f231ced035e076806911ca06e444f887901ae238428881f3111a25c42688bdb028a174c002811105ca18842d9806911ca14440f9888d109231c460e87af0f6a26ac3cc82fd061215d446985c3048d0c2640585ea85cb01a406b80ed17b605142e9800511ca06e444f887911c214440f9888d01f6155472080e1133d0516076806911ca06e444f887901ae238428881f3028a22320e5ceb3091210ca0a2c4d10ab625c4310890918e1035e43c80ed0372227c03488e509a216f42ad80d7111a1fec0f9850909de30b206bc4d101da16f42ac83a10ab62f6c07d8da501ae08e466481cb18e200146f08d8902522d0a06bc4d101da16f42ad80fb00d223946fd80d705ca3e7c2848c2d02aa13ba06bc5bd09a237ec2ac83a11b4a25c45ed80d71d9e31c406d810f086601fc0a68e8081af01046d280d7028a043a172c0691e8a239216cc4cd152907ce0f782910f5e23a20b1c2431af503ee03d88d300d223940b180fb19ea10ec0348a6911c904161578d5481f701ec469843b125103b60b1806911ca158c00388d301da10ec32e87c513a203ec52888e081f7001c469806911ca33d460e40ed800e234c0dc889f00d2239408280ed111a0be432087f510f103b600388d300d223940828cf50b1a162c5e4856302c61964076861f1a8e03ec60e87af1356197409186c1029a1eec2448485000903b60828bc9000e234c03488e519ea16342b181630cb203b41d180fb1b9a1e4c09183b881f701a44728c1d046a0c6c0b186590f5e26ac32e81230d82053456640ed820a2f2418d800711a601a44728cf50ac6058c32c843701da03ec60e87af1356197409186c10db6001411a8acc820b07cc034865913da06e4121829905b21b6c08282e503fa0c6413842e58532090c00385b10f2600f45268e3d000a277c256880285b30a64121806911ca001c46988e10a16158c0dc81630cb2186c6388a6115c230743d789ab0cbe0bcc13881fd02a616c414183a11df618ac71c41058532001c36d84370866240471c83a1063207e425a810483e701a4472800711a6238428581b9113e22340f788f28373094c0dc81f30c3613542a6854f01ca3dac21b41f383e6075c19985d316f907ce0dc81f318e20b644098ed507422e8a16cc1f318e206e400388d30ac6058c32c806911ca0cd46e683a30ba2158416c82e512722b9c21d8cf517661eca0f9c1d906120cd441b41b98372094426a8ec90afe294c19a83a31b9906e612986590372048c03488e502c627b455a88d319ea30743d789ab0cc20bcc48885c1122a0e8c2ab8caf000906e65168c7118b2094c07281b91d8e24e20b1c659181a385468889b10fae058c1298adf0afe06e45168c5882c719646068e1513621f5c6888a5700d223942b180071792234c470850b03e6094426a81d90e4e05940b18b1b1232174441d4b1b94f601b651a806c861328d46e641f38cb2) (ReplayFast.packedGroup 6 0xac0218045004e02d47af80b91082143c059816500be208414881c70e1d017e02f8845016a02e442080b302ca00a40158043008a009c7af850f03960a5440c8e611452266c040882d1062039e60e843d14bd017e014802b0086011401380b51ebe02e4420850f0c4a02cc0b280071ec2018c02f8a8f0eea1dfc4bf8719036606bc14681910506039c194833d109234ac41e8d85105102e60038bf7005200ac0218045004e02d47af80b302ca3d8405c80fb0a1a20f44148aa10d5e20c4422856b039d03ee014802b008a009c0218f6100c601940d987110e2627543cb8a8f108a1abc41e88eb0aca17b205cc1b9051a00a40158043008a009c05a8f5f016605940038f610c761afc41880fb0e221c5c4ea8771143605dc547884501721a6c4168475109105de28686bd107903ee014802b0086011401380b51ebe03ec28681a9107a08ac4b6882081f70a3405a80b302ca069c031805f035e064428184d303161bfc4b140b59052001c05980fb016a132c28b8503184216cc0a985c5109200a40158045004e010c7b0864d0322171c0bb8840831b10940c3417782ca05dc23e8b8f105905de312806300be19f43e987130eb227440d5871f00ce0a3404e8e23104102d655086af190a20c405a884481f7145c0b281a701f621043c6809a81f720f428b84cb0a22018c02f850309fe06442d981af0f3e2d6a073c06300be06cc0d7828d032238e414140b5889e16cc2e28af7109102ce014802b008a009c02180071ec202cc41080b5108203ec42280e702ee20d2073c29102d6143c07389e5036505de014802b008a009c02180071ec202d442080b310420a4407d884502ee20f432384cb0a26256465c8563105226ec3d789ab04c6209432f865d05e610ec222844f105a20c406e83ed1a420bac242818c82ef018c03285110ace093a07dc0b3104202d44208291005200ac02280270086001c7b080fb0a1207c441e8177036103ee07d883d03e30a44014802b008a009c02184411ebe05ac28781b3038f1ddc38840fb852200a40158045004e010c0038f610a2203ec0d8c045008600ac01380291ebe1c3c4f28d2681f7132c0e340b581f6211405a88310d6231ac41440b581f62114357883d000e02e441680b50f3a1dc4239890681f702cc0038bf7104200a40158045004e010c7b080fb0362073c41841b1805200ac02280270086001c7b080fb00c601940d8883d11d617bc3cb87790cd2349c41a8515191229d440c41cf889e2c9425341b1954220a207dc045008600ac01385630ad6132c2c240b381f6210405982b104e902ce07d8841000e02cc05a896d107902d6014802b008a009c0218f610bbe23ac0e740b38362206404080fb108200a40158045004e010c0038f6100be01843cb87950dee26ac05a80b3051a0274138899f05e60c741ab884519c62acc7af41cf80c601942f78b5b0ac615942848b47106906c607d8841056e200441440fb805200ac0218045004e07c47af850f000e073c42280fb1ec234ec0d887b705e61be4138808100be018414680b5053a20620f8c1cf108a03ec0408029005601140138043000e3d8402f8061099607c4515828d1376071c3db883d0df2256405a8093103107c603180650a12144c41e856712f9073e0f880fb010200a40158045004e010c02f8061039e3d7c69d87b70df202d440c831d1b9d07c6146831d04e1073e265808100be01844dd87b70df202d440c8093105e05dc27740fb81f62cc442240fb839e206414a800713761ebc4d580290056011401380431ec2191c13b82f30f822edc2b180fb0259073e1578274836330c460e40fb997220f2003c1b1108a069c07d800703e20ae44208c1d0f6a1e6426886ed09fe073c41e42b980c601943f8896d1e8e20f4133876f0f3217cc2ba8835092e20a2133c831109211dc50d41f1800e03ec13388411e8e07c2133c0fb000e1344288850f107a20d4414858712e2284c65c82d91b4a01040be8f9f1af5072e0e588e8838f018c0328511038e201c0b287b509de1e644fd41f183622114418844f1b16129a003c1b1108a018c02280430056009c032802903e220f40038f5f0aea14342f9882103e220f4014802b0086011401380071ebe05ac28680fb09a2018c02f87970e262f440d7424f8b5a201a003c24f000d073e2d98b5a800f07c441e81cf0362211407d84d100c6019413384ef0b66173c2b18007109220b42f7879513562e9a133c1cf01f6134427785950ac1093e07d8a0f039e03ec2688bce83e3073c0f88cb7106907c60f888210362211407d863d032208ac3888263104a1c543da83311ba6091c42087ab054a1af44de82338dca29220f8c233039e208402280430056009c0148cb71ebe07c407d863d082e03ec0d8884505e618f40c8822b0e2a1ed438889ab048e21043d58d311059091e14880d2846703ec2de84d1129e16542ad422b82d6018c02f81ab05220a3c42082671031073e41080fb034e0114021802b004e00a40e78f5f0316054c115863d107908ae0d8884501f6134403180650aea143428085b30bda329c3cb41fb8b0e1ce20e7c821034e1fec0e780fb09a2320428141cf82ca13ac39c883d039e210426881a703f6020c2af824f1cfd07ee2688814839f0a440e3c5110396201a0d8c0fb036220d4672847f02ca1acc35b86a11082)))) (q (q (ReplayFast.packedGroup 6 0x21ac15dcd270eea1a8c66e41078d5e1acc158831d002a30a40838dee855318a431741b980ea2282022c8a1054a344c290863b008a0274008818380d21af44de813d80ea2a32022c85500d2189c24e8c3f17061d5c3ac898713561db43e98c5d027a25e445d8f0315b22dec6a48af503d61982008c6290306011415d88b1037201a415480df1dfa314c45a809d0021060e0c18f0305773c4c45041838306215415f88a08307060c43f82bb15a622ea15dc2bb006a35dc5fb8a5505710aee0c1887f1142273c20188b1006a22cc0348c3f0c4e3e5445b85750bca1d320c1c8a10a72060c45d82bb1891060e29c8a7f0cd21f1429a8035116622dc2ba874d0d0a01a201ac6370d4e1acc35e86bf00d2344445d88b711623c0c0c184b7171a21fc450803510aa30fc53f862715d619f4346c9870ed6178a25bc6370d7a1a9c3464183896e18dc35986bf1e0622ec35380690d7a30fc31388a100ea14b4798818305e636941dd8bf111d512de3de86370d661afc78188b111761a9c688806910fe2cbc25b87c50eae1f443348c3f0c4e29fc5c186c78c6a208c2a646c5899623c2346c09b11411906458863d9542228231bc629192622e2317c46f117117fe12285fe8b4b016402a849489031a843378671123a120441785a5047b041c19e8991054208f2240c6a10c5e1204338866f078616ac0fc8cc10d4224743178f8113b918be4f18f0f0d29120635086370fce0cdc78783cd09010c96085832504e517b66148cf91961176e2ed8ee08ba7132c49a45cb932a3c92297c2bb0a5d170e42a847310ad09362388435187d02a612680a88b63158c2c28e2a8b5b13442e885608b3b0c746734595807616740fa89588b1b3df470343638b8a31f21a6c34d06c5161626a855e89d70f042758e068ad723ac2b545838b66264a2b5c9c111ad077e46281df08e6020c45c452782fa149a15bc76d056d155e1588f13002601d22a7cd9306ed001e0038582865f001c19740a1800e02820b7c00702dd0bf600382fc8a9b001c37a4303800e0c0a286c0070f1d141e0038daa85ab001c16a41eb800e07aa280c0071401131e0038cf0896b001c63c44b1800e23e2253c0070dc5126e00386c6892f001c375448d800e1b7223fc0070dbd00be003802e8883001c3624425800e1b5a1dcc0070db10e6e1e8849a86ff04b40bd832b96522292187c4051b7502a614380a905050c2618987b91bdd050e041831d0d42050a172c52509a21e920e3c1c7189d098e4b8824e802b0c7478b826300290ad63558083055e0c1c12289a3066e0ad437281470012093a108c2110df90b665ff8660856b0c1c15a42c78c5223a4195887301a6233215cc12d0cb90ade31a80f30fb909de22286c884eb10f456441138c8a044a133c4450c8a1d0a131c37f03f23c5a127c49904e5023e138808f04e508ae0a78c74840b25c442541f7899625c45098f4f1a8d07c6356816d03ed073e28e8a31042a26ba06dcc7101b601fa0e5c243033a0a6c6df8503162a09ca0e3cbff0cae22ea0e0c2c7110106ce0ec804e82ff015c6c3406180c21abc45540658f4227d2030c6b70a3a05fa022c8b70d5e22e200ec0070f120072014c90f000f06cc33c8007103a00a4420852303822114322862700c220847ca883d00ca20c413380450ed225fc586867d173e20e2032c0291082001c40e80611042148c4c2840310510186003881d0052210415486f30d7e00a44208007103a06cc0e088450c8a19e4418826700c21dac19484b7170e2092030c06100ca01143cd89e68383001c40e80291082070429189a7106206cc0308065008a12943b687591706027465641c1800e207401482a9108106e62918684836700a44208007103a148c342884883630c345f241af8c4a16cc102847103572f7433e41a98c36140a0c8c69f07f2342205cc50b0aca1d9a05ac6a9091a2aa42e5868c8167060c55e406381b2010202fc14f05421014298881b003e2f4c0e080a507360104084810b1b6e00141f08c39019900a606f8007103a0a845bb833d10920ca40148625000e20740ce8063107a017c5fd87b50f5a1e644bf8b5b1a5616cc5ec883880c70a84384404588e611dc6544029805202d4422402980c620f4022883100be00a460e8ca901661ed205ac0451062018c41e80b500be01840328309094902ce3cc80b316b5018e031882105262064003881d04760a34414801f18ed02d62388b4108ee2122014c43f00523072031c007103a08ec1468063033a014c28f8a451b0a008a031c007103a2b44414404580c6019402288190526208405a80b9107a017c2f88f5d0f2d02e6003881d0172062e2e3805282ef1914360823b0f5e1eb44d5897f0cfe0ca45018e1306ee052417985c1175604b407dc52b13e102e600380b9103902d6003881d0b6602d441e80b9875620a205ac007103a090c2d980b50166212205ac6ad067a066434b4045800e20740a78045107a017c60e87b50f322d6c2d980b310921ab419e8df70d2d02ce2d98007103a16d441c84d1101d017e003881d0a162a4441a4045851a001c40e823b0d8214dc71c851f0c95010e1258d8c8057090c18e8e3280531edc3b884a6804f090c317400781be00a40158045004e010c0038f6100c601940598165016a3d7c05c88410a1e017c41e856512162754503405f8052) (ReplayFast.packedGroup 6 0x16c057844f00d2006403a82a906622a3202dc05b015e113c034801900ea0aa454682a5008613e40d189bd00f22cb202dc0af089e01a400c80750552026c30d84d100b62a3204dc659015e01a403a844f00320aa41528977091e089c04d80ef0306004404e8c6709fd089e0578075089e006415482a50646068c31f840d044e022c3de8e851b510c8e60f8282855301a40ce85231b362e243de8523033a0ca45488503102e13443df88eb12fe0c8a03ac07511da37042918357039501d60578659091e113c03a87d30fa219a44d5866105e615442d140758cb201d400c80af00d2123c15482270d020ca44dc848b0da10aa614f82431a02103468b894517c626e2134c97f0e82341a059c0b313120e046d240af8552228c13480af11460aa429687d9118209a44618567010600444db870d00322d7a154c8a30a4209a446188bf0aea228c38682a9136e0db4204885707b61a0c44043db84d2230c45f8575055226dc451836d08121c3412189a5053e340432e87c50cd20ff404085a319ae200a1b6c2a9002209a446188bf00320db4133806886db0a943538642855309a4041806901de228a134c8a30a6618e20dccc7109a21214244842b143904f623e8ab8802b004c35880150f560c340dc4015802604f400a87f7114900561348f4713b20ac426b8a630d621abc0158523002a340425c81891f4909a63de8a6310a60d3c35782f700d2194435888a910fa229c12089b310d236bc39a41e78ca2150209ecddd0025047631a88230141004e0f3801312da222c456848f023a23444738d1d0d7a218404386271542231c134887707160a3c1528cd3048222743d589bd027a02743ab804a84d314d4009413d83ce239c4eb8c3504d2227417981b88027004c0f388e7115a0474077c7ab085a04f2009c1e711ce189c456848f01de004c29c8f131e060db45274013915a079c03a888b00262184043852106da079c47380ef0c4e22b4247867d05521752009c8ad03ce239c009852119123c0c575836d0fd50f6602782ea86db16cc5078b9a858718d425842bd894e0f6a159c3d9005e1d1a08ec8ad03ce047405742a98d7e1f820f3cce90f19064e1a38c3682a7064c1bc40e18b363cb200cc65908e200640f3815301c230fc3d5851509962fd415481c1056226946b8863f0566026c20682c31b8e13c47a883c3057a10d2161c515056228dc6b88c7108610af64ef807104c60db46b042b3899625c47a542a982a62a440708069187e1eac3de81e70f8503860a981e706920064159847101061a9c75a852f136e1ef41548b3f0f8a1ca416181c105f2090452d80e1057a170a161c6a702a60ac4671415380320acc0f383490ace23ac5fb815300d2020c4db8937167d079e00c81e70cf230fc08e86271085079e238868b00d1054e00c82c281c31a9c671405b96920a9419889bd04963a747428a408033016c00c40af9522026a00cc471003201a461f87ab01c22a347de80ae81c311c400c8c3f0f560ac44b881e702a60c6c6d283a10aae2c2402b80e11c45155e2388019187e19644b881e702a636941d084d1171e188415887ab1e862f6c791855f12ce2b846cc42c38cf230fc1618627069219e461f806f056623ac04582c9056234ac19486d1137206a60d186fe82a7020c03481a902a6148471341a9810601a403780751c4d054e15884d112e209c43108b8f02a606a225bc71d09610d2641588c285a303fc524402d8c4e00b2161c7ab0f790afe2d98c7c85530aa443642b391820aa623b847300d2020c00842a78526214a136cc631882227a130c31d056619d211ec8d311b623bc47040658a1e05ac03241f581be1c220dfc2a71d0a0a1a0dec1bd03ea06fa119c6c107da3e9c55088b9046622cc11e886b0a5210ec364829103ee21fa11ec52913c108ce119839910d508ce04e8aa11172189469d87ad0e7a10042388ebe837722ec43580111172143c45e8d11008a1ebc3d688a10e7a25fc4d580111172053c3128a1f080a355c238843b10461d7c34086350cc20b0c19740458022307445c403586923442008c013037622ec34d80110bce00d401889951292248a01ac013002206ec45d869b0bce01141a7866f1bde165c11e4011802606ec45d869b008a0d3c01a801105e6050e3378b731bdd004601a88b3008a22dc0088013037622ec0a1887f10d622d4693877f132e0aa43de824102d61a6c1308f65051a21546248d5d05a1050e1a78107028506ee00981bb10fe1fc429088a08377004c1a786591e0606ec3de8f2910aa22842048950837706ec00985cf1ea506ee02288eb116a00d44598013069e06ec4584045802617146774013802622dc02286408027004c113c62700d1004e2ef801300d200442eb88a10bbe004403a40fd8b6e089a009c23305e600444358035116603f443f816b055222ec0348013116e1cfc2ba8a98802708cc6c9804511620afc136836500262282136c58b0d7e09b2201ce4307ca0fac705800484db146c2de86088467011445886bf03730a944de83310466374a07ec29f006a004415f824501fa337c40140fd806a004415f80fd04da06e44b382da83730114458801114221aec0dc40fd848a09cc13882651cd205fc79080fd0012126215fc04511620afc43f855711410afe45a804511620afc31e88b6857f00d445980690022)) (q (ReplayFast.packedGroup 6 0x22e4312818303162fec04f823b02ee147c307409f869a08cc42a886b002222e402f818b17f61eb439e897f0f6a1c543d789ab130e275410988b7006a09541b688b3013e03d45f48173035a2a3c014850d1da60cba0b9c05f02e617f426c436d869a004445c805f03162fec3d6897f042622dc01a86251142132c14c836d1426384a0c5c213116e0a6400888b9031621ac28788a111660e262658a1307120cec709418b842622dc11d818b097105de15681768973142410988b7170a2282109c21306222242109c01111720d3410988bd00be10245fd87ad12fe1964688862509721a042418213117a0d3400888b900be10245fd87ad12fe18943d789ab037510262ef80111172102438d44b9802222e402f862506520cb46e0886b100e1ebc3d689ab12fe06ea22cc6ad15ae1ccc7838d7284271ab41218299067a009c109837d02922f02204c0111172144443588a101670ab4059434d917600ac45d87f705fb1ae417b895f0b3a07f451c42d9802222e402f89bb13a2196431288b11e0603ca119c8a1002222e402f89bb0f5e26ac11982fd05e60c1c16c42fd802222e402f89bb0f5e261c11983fd0102058a119c0111172017c4dd87ad0e7a25fc3d789ab0cb2189421d8f03081207c418c822b117a13e4448416f834602a2092c299048638e41ba8151024a388a0b6c3e71f4d017e00888b902da22cc02f82950699017e42a88a1085604c40b688b30cb213740e38891051a004445c862500be07c425c8045117a1ebc3d68987135625fc39e882302de22dc0ddcad5094e0bf20b7c14f045608cc21d8551017d05b632c84dd038e2244098842b002222e40dd829510d605bc45b86c10476060c0b688bd08b214240c5860e88b321ac098842b051a004445c8625183a05dc172c3ab114105de2d9817682df21ac26b8255002222e42ef850b15e2307422b84590f5e26ac40f8dc102de0cec4df82e5114106ee32c84dd038e224409880111172189442a84f110d607c469d88bd0f5e1eb44d5897f0e7a06ec27cc8b715aa0bf441184a683771b040dd44f190aa13c421544dd885604c45c484dc89e32b4445044dd802222e4435829506322152098c4dd116604c400888b910d61964781850f14d1137600888b9026221ac14a8855116210ac27882f3060e12e422784dc897321ac00884b9117113c62158011117204c44358243052a2154146808e89bb2ecc16c413182622a444594131851a004445c84d709ba1c6c09888a089bb004445c8c1d0f5e1964781892c885721fc00888b9052221ac312842b11622e2467f88908857004445c829310aa0a44435828d09ba13c43d7842b183913c6146801111720a4443581ef0fe6224226ec011117214dc11d86c1066238e4448864b03de142447942578c4a19a4374825707f9132600888b910d625d442a83bb052221fc60e84b98a12144445b81f711410eee00889bb1171085e24786070b8a004445c848f0c22181c10b83d1000a04a409a84710b66189445e83bb05e6004445c8acb06f1123e29488a088ff0b44174442d87da2282215ca910e35108e1a6871a82e7004445c88b7006a1f042b1865902e6135c7c585bd03d3228428e83ed0d82181a0b9c1e908fe1c2c0b94035806a2ffa204c65918361c1468844079166020c469402997d200a21edc2511dd50eb62e78de887131fb46f4436d865219fc2d98de886b70ab47cd43598c5202dc32a41eb833e0cba079c6450eda1f143e980f3094219743308af5075a07aa1abcd97144102262d48088861305f4131405d862609146f783091cba04040aa805c869f115c220434d952221aa01ac6591a22306c35485bf00690c8e2be8a2f0cbd0c660a7829d060e0cc41bc86c108d90ac63d781ef05aa21fa155c43b15910aa635482350bf21a5a14fc5710a6e1042133c239120506e624b8722833f1edc3b887ad12fe2e5a0c1c29907d60f9471c8e1282af0d6c5b640ef86ea18041bc40c18d8214ac11d8f7b1af100962298024815f189c5534095910a021c42d406f89a612640ab40198032025475280af0c3a025400c80c109a2134c133801100de0ac435f894514f9030626580af812a006415886bf19c6060c00c80af01de0d3c03480c10022111452a8ba70aea22a2060c0ef012a00641a78069033e030414f419f8d7e26cc3d58ea5056206e455e819f029a25c42118e8e83730c646d2831b18b20e8426e862103722c2402a8e4117250a7e04a80190d7e26cc7a383890a123a9415880ef015e19642d3829f0ef22a8c0b28abd1b4a17d41ce83df1d850a7e04a80190d7e26cc7528659069e123c03487d31f320ca43e7426780320d3c0348627012a0a7c121865900320d3c2478069088a099c23e8aeb0eae1a04504877284cf02544c389ab1ab5089e08584c8830702bc4524095812a03be00c851b1741025600c834f00d2025407787ab151903be07780af030600641a78069002222a41ac88a50aea27aa04ac0af0306008c0778094830700642038d1481df02bc28a84cb1522255a057cc8d003101d623e826680b71d0420d401980b60cf402d86a700b601d400c869301370aac3448f8118c213ec6ed401980ea0064155805b0106004432480af089e026c2e285cf0bb20d343ea824304962bb45f6409b80b60cf434c805a80eb016c152854b081a1484795405b8cd6) (q (ReplayFast.packedGroup 6 0x1b042d9862508e219f44c0821681d7031c21d809f10fe03ac06088bb006a004445c809f10fe22842b8886b05220fb403585b31d7e10140a08471194222f2075c011117225ac42a40c791420fb43608fa710aa030445d803500d616cc04f887f002222e431285c50fda22f40a484c5022e2a22060c0111172027c43f88a10ae221ac14883ed0d8203043398fa705e60c3442a88910482296c4eb87af01a60852060c8a107da1b045b682390a3a184205cc23b01f501ae06388b7036601ac45a8587017101ae03580b9818e07a445b406b8172031c45b81770366030403588bb006a017c36080111172027c43f86250ac616a4075814d06f60aa445e84c917d21f043d787ad05fe080e3c1897f0e7a109422088230a0e12c44a682070a8506ce45988a10366031c45b86c1013e21fc1f683ab10d605ac10187af0aee084e2b18a868407027c43f8011048e22e20d9c0c7116e004445c850f040505de06388b7085a01ac45d805f018e22dc00888b9013e21fc0d9856302ee22cc2d4830b106622420bbc0c7116e05dc101c2e510d505de03588bb00be004445c809f02ee21fa0d9c0c7116e1b0400888b9013e21fc303860d0a1208ec435848f01ab2afc459406b818e22dc03588b30b32123c5aa406b8172031c45b80ed0d8201ac0d980d50966180c1bd41b380d6031c45b86c10172004445c809f10fe055c339856313a605341bc837b051a08ec435817781a6143c274406b818e22dc36080111172027c43f82f3061a265444883eb0b3e2f143068509047621ac148816b00d623a2076c6c101da265423383eb0b3e13141b4860c81db1b0406680d513a6180c5d640d587d61b045aa85cb0c0a1572066c6c102ae19cc69089d2818f004445c80cd117603b445a87f7116623bc06688bb0d72035404f887f002222e4148829310d621540c580c682231fdc38d40ed819a0bdc45d40cd813e21fc32c80ed117a344410187af1356104c65180cc81db1c140bb40cd82ee004445c865901aa02e404f8cfd04061ebc3d682b1135625fc4488c3701da158c2ba88b3099a15642ad8111019a19841798b1d00c7075c0e881b3000a0e7c03140cd8af6110432c8cfd002222e404f887f0c4a10ec258863508e229dc42a80cd114104460eb81d1022200141cf80631c7503b64d5865919fa197c17985df013e21fc1258b8905d2084469e80ec83db196467e8011117218944138bf908ae11042808745136a347a0bbc011117219642ef809f10fe189445a8d6f0ace05dc1018e170f5e1eb44d5878312fe328c5db8b3f1a562c341808543040e115c2804177817207b445e40ed94ee215206ac5df002222e404f887f0c4a0f540bb88bb00be089445e8d1104061ebc3da87ad13561e644bf8ca301aa22d470b8567176e2cfc2f78623060203b41a7872081ab0354268835f077a25ba06ac0111172027c0bb88bb044a22f410182b111220d7468887af1356197c179821309a2035400281d71c6d035606a8dd28407017c1dd41b98242080c0dc80ec86bf01043fe83c707490d7626885df0ac615d42ac88b3078e0ec469a8d0907e1089605c81ed8d5a1a4a0bbc6b907aa177c05c80111172027c43f8625044a2154149835d10d6144435288bd17f6175c3d7830d049627543fb81ed116605dc693837b116a05345e3804086bb02e4150823306831ae44ca87a706ee05344d4422581720a8c0a782330f4d02e600888b9013e21fc05c842b05220a4c45d886b10aa1ae471c818b0426031a0c5c6b908d22db4233831f1a65031e7d388a08173031c11280c7002222e422c88bd017222ec04f83bb056222441098342818f062c22c80b9117a031c45b83410775062e00888b908b222f405c88bb013e1b0445b818b07750d0600888b91176027c0c5c2b106622242063c0111172116445e80b91176031c04f8e430c1e158c284836d17f502e622c88bd018e0ca435c80b9068222dc721860f02ae16642cf89d31166265469084710316147c43543418172116445e8329002222e41a0801111722a6c00888b90d7218941af43418d720ca4312830d132a0d541368467098a11c44e340b988b222f405c899504670f9c45040b98172089621688b683db119c1de86728173004445c83d503da16d405c82158fee22ca0f6c6b906b9031e10a80c703da0d04002821387c222820f6c8bd03da1fdc45e80c7085a07b410a8329042622ea0f6c0c707aa0d4c10a8361002222e404f887f02ee08ec1f283ed0c0a180c435800506562d5419a88bb03e622420bbc8b3044a004445c88b70e362fec3da87990be617c42b185751c2e22ec33984d10ab607b45b640c786a60d8400888b9013e05dc45b82331166031c45d857503c60db63d789ab0662326a063c671018e19ba1afc97f1a560d761ae88b4846708cc3fb88ba8467027c43f8011117208cc19b8891069b07bc542423382ee085419488bd0427132c4c98011117222dc43588070f5a25fc5fc8a3b1c2d05de1a9821506c20ca404f887f002222e4312823b10d605dc2388eff117a0cc4448826d031622cc10988bb03de251a109c1570b3219ca0c5c0111172027c43f816b0a1e062c45d81570ce6158c55880d28317189401a89c5048d05de11d886b06be0d8400888b9013e21fc262843b125d027e04f817388b222f204fc213116e1b041a6805f0022) (ReplayFast.packedGroup 6 0x4a022caeb0fd500d63de889a805f01a4472402589aa199a008c0351162004445c80d51176017c0d089bb0f5e26ac0d988b51836009445e8c91116e159c55b402581aa22ec0d98c1b002200d445c805f13761eb44bf86250cf206e401a88b10022035445d88b900be26ec3d789ab008a21fc0d98c1b177e22d401280bb005e1d1c33c81ab08821edc3b887ad12fe1894258847b1d8106ce01a80d51e0606ca0dccc3f0c6906ce0d0804510fe035445d80111172017c4dd87af03de22443a581ab116e16f44d58d1109a21974330856305e615642ad81d900c6374a0d5c035187e035445d8011006a22e402f89bb1a2222c445e862503563c0c0cf41ab802200d406a88bb11721894688805f13761eb44bf88bd0c6a011443f87af1356328c4588bbf0f6e1dc40d58c330882114c25041ab81aa22ec00888b900be26ec3d6897f0c4a22f468882c281ab03540d0c03501d6124a06ac0111172011443f8b41117a0354148886b033a06843e989d1183a14240d58a911c721c6c6c288a0835723ec5b441a19712310401a88b10273279c19480df16d103565a088bd0272004445c804510fe00d4458862513761eb44bf873d01aa185c12089e70c6a208c19740d5802222e4022887f13761eb44bf8b41117a04e431281a1116e2c3445a84d103560c34198824b17121f6c1748a7b178e21ac0c380630a2206cc2ac8aff013a0a2c27d8ce501a906ce00888b9034222dc09c8b41117a011443f89bb0f5a06ac5c4886b12fe189458688b50ac6163c70e88b2835725fc00888b90c4a22dc58688b5008a175c61e819d12b9068600888b9168206847df8c4c83432d0400888b9008a00d431284d10fea16f42c48c0101162bf42ad889100c61f6a0bbc37906ea1adc1084139806a11c45a08c3e80bb0c3435083371d6a1a4c4958f80808b04e40d5829900ba22f401a88b1002222e43128c3f008a1eb44bf873d080202744de899f04da2f8a02ec05d116a05dc00888b915861a8421d81a106b229a202ec05d027206ae20488b7063a142400888b9039621ac2878f97116504e601a8255117603ac45e8c3f05b1017600888b9035622cc60e87af13aa26ac02e88bb15662a3c17981651555017600888b9035622cc01a8c1d0f6e1dc43d6897f0a7a22c418e802b02ca26fc39386b700ba158c5b18aaf0ce622f461f843b13ce128c1948139138506ae0d580eb117906ae3268035116211dc00888b90c4a01143d6897f15ba19f415f88b6831715cc17d87c080bb1adc02e803282ef0c745f241318532090c14140ff8d4225ca07dc0ff001103ae01a80fb1e06004445c817711220d1c6f288b7026221fc01a80eb01f622ec02f89bb0f6e1dc43d789ab130e11c445884a3167e04e445a88a109a2173c0c58a7f10a9062e1258b69054611b40d78de905e60f3441f866482ef004445c803501f622ec02f89bb0f5e1e04098887e82e718ac7404131802203ec45d805f01d611c445c833d022e267a07dc0eb01f60cf435087e7116a004445c80350d420cf41ab8129138621fc4dd812f0fb622441208da1090d045e04e8ae481f703ac01a828d01f621ac088c19d067a1a84144813306ad03ee01a801111720a4414a887f10aa0cf4350835704862b82075c03501d604c45a088ba81d72d0400888b9150a00d445d88b113560cf46818dc3116a363c45b40c184b6137a04fc24b1b0e01ae16882f0806b004445c862500d616cc060847108b222f40bb80350d7222ec67e805f035500d601a80111172116445e806b01820f4423885b3013e21fc3128cd107361774075867d0fa627444dd801111720a44149886b02222152075c26d070e3442060c17301d622ec060818b013e01ac01a88b70ace22d42ba88b3099a03ec08b85d1035f0a8c12587d48317004445c809f10fe215453c8a88822f17441a140fb80be22dc00888b90c4a22442eb82b1166e2fea075c0fb0d7219b400888b9013e21fc08b814f10aa0a4c21d80ea822f1ae407d8035002222e404f8625022e0c542eb4117822e004445c809f10fe06bc21d818b01d506be35c80fb0b9608cc26241178d7203ec04f887f002222e4148829310d621546fb818b0b9613141ef825f1c7204460ce8dd881f7004445c809f10fe158c06088bb0d7203ec1dd8291052621ac42a814f0316130c20288a081f7158c06088bb006a22dc00888b900d616cc04f887f0c4a1ebc3da87ad01f627543cc897f029a23fc41788b51f0a22cc38d8d27161a34ac08d81b90bd503ee2b180c111761ae401a88b7002222e403585b30f6a1eb43cc897f01f613141ea81110bd103ee35c8035116e004445c862508d22db447f8b05116a0ca469540c1806a22dc00888b900d616cc04f887f093a030428884228183191402f8011117205ec47487af0f6a1eb44d5879912fe328c32f830103d900d603586c1018217dc0d988bb022e10ec01a80c7098900d60358035117a173477f403580d603040d988bb022e10ec01a805f002222e407d81ae836717dc2fc86c10b3e274c4ca8469029a0dec26281778446050609a83d10009045e01a805f0182158c0088a83117103ee03580c782921fb2060c6c1013e21fc00888b9114215c44358291018e10ec0608ebb01d72d5c56440c1802222e406088bb00d622842b8886b01d6171445e850f1166031c21d803507da))))) (q (q (q (ReplayFast.packedGroup 6 0x6418a42ad8d420ab21e6c03b1edd0f2e20a846a8013105400443c7882a2d3a1d2c4150749004621b8010877b10c400843bb88660042072c0e500210ece2328010876310a400840dd81ba0042071c0e300210eae23180108753122400843a3890a00421d0c46100210e7e22f8010873b1174008439b874600421cac39d00210e461d08010870f31c4008436d8cb200645df43678cb200643304361937a374c1b383370fb61f9c026435f8ca6150202ac05517250d76313882286b30a8c236418b8c8e062a1abc33d06ad0d3e160881686971474639434780320f2a19cc4d117dd0c562b480348623335407441bf81be06fa187c30f07210246268809085e31ae450a42e5983a03a2170c339166506be71c81ae85bb147475142d98a4a321a168c52511e10b0e14c8e228563171c6f542ad863a1bc2018c03113210aa634f8fa8854b171c610429f855a35f2117c03f045d0a262658a8a84fb375c06b426d99b603a212fceef006909766f3811684a335a40744247985a00ba058c0b1025508ce3f6827c844b10d400842238872004210cc6510d01083614182990542022a009c013053d07fe009865483bf004c0ef41fd802612020f4c01313d9002e009800a83ab004c3dd41d380261e8a0e3c013092106ce0098f728343004c59e419380263b120b0c01316750576009898c82ab004c6fe41538026395a0a2c0131cb1050e0098e788283004c205412b802621d208bc01311890436009840e820f004c46b40fb80262372075c0130d8503a600988e281b7004c20840d980262ff206bc013111102d6009885e813f004c467409b802614ea041c4010c6a153203fc88b087e220203dc7bf0e8201aa038c013115501ae009808301d6077c00c88e318761062026c3470496013474c8013009a020c02c8347013e087449285a5016a01c4471808300d501c6026808300b20d1c04f821d124a11c410c8acf051a045a026c071009a2cac75a81331dfe3e02026c24b01060d1c038807b03d22b3c4e4824b01060d1c038807b03d201340b0862102aa04ac6c88e5080f70dbc03d847e80e30d1c125828b033a004c1258347050a0a34145804f010603ac00c807f0c4205741b784fd00e224942388eff1bca38ac32a8a67154a026c1638d230f5e27540d98ef68137004c00c88e311ae233c43a88c511122aec47a8eac80ff092c1a38b7500fa0dba034c3e70729013e1a3824b00d20a2c027815b1266132c03e8620809f092c1a380690516013c0ac821905c20dba027c069009e092c1a38285051613ec1b38b2a80d7004c46b88dd0fde2962027c24b068e01a4145806b05e22dd40d2804f000901ae2ec84cb07ea2492034c3470496020c034806b05d101a61258083068e01a403d82190bb501ee1b781dd00762922034c3470496020c02681d300d101366fc804c80d301a4036ceff1e1101a61258347010607a45678069124a3ad46da812b139101a60998f8115f9013617480fb05e1006600c8d6f0106391200cc0191a22173c026406384a60f62026c01900d2344449180191a22071c036804d04a634b477f83cd092a3a041a589cb0d263442026c01900d201340e384d10ab6018c2ac406d8032071c4928d1080d3013400c81c700d2256c2c880d91c7501a600985630032004432488e300d2336c00980191a22071c008864911c6184c382831105ba348c716809d163101a600c81c71bca344202fc49b0f21013600c81c70326344200cc08303aa006412980e503b21354026856104ba2df2026c01901060754072825301c60374036804d09ee15fc217805e809b0064036808303aa038c072825301ba013402f8549086237245de405f89aa3b2c6a28041000a2ea4615404d8106075400c80e30b82017c07281d9085e16c4026405f802600bc32288e2809b105402f808303aa006407185c1144e039426a82530a161c9c0b281b9185628d4026405f91a21914203401981060754129805f00323544638893900d2020c0ea825300323544638893908761914017807b11a6051453440198032191404180d68033017c04181d51b260e844aa801880bf020c0ea825300be0e8c2a985550a920bc47258cb280bf020c0ea805f087210d463881d90b0a00c46a8405f81060754129809b07a2267463883a908763164740807f00be191406b409b83a21ec4177822303fe157c30d8141087101b604181d501ca10a404181d501c6037412881d909aa16141e18031008208340fe806d101101a604181d500d20394214895480d3020c0ea8253013604340858d5100d2036a04dc08303aa00640ec84d51be5006600c806981060754198801301060754129861711c623f4175888b05e619ec742886080330064638808303aa094c03f843b0106017e00988e301020ff44c387af03aa2b2402f833111f9017e00981d511c6222c0338b8901610066638808303aa10dc1d082531b2624e200ac15306f9004e02f87bd01d2006400a8013013601a427183b281d3006400980e90d5e00543598a4b063a145429181070285026e00c8013002a0cf45a08b0f0136068400c80130d1e005420641a1854a31440d0421783de1f443aa4215810603aa037c61d00dd07b60aa8c08838b12dc0e241e982b201ac0ad41b989aa0f6a0d9c75d1f0d06ae3278c8a8343006400940d580f20a1a02fc01908de) (ReplayFast.packedGroup 6 0x13140b08369169502e61df8a6e8027054c179802d0ac6004c01a8d93061a068405c812b035e02d409a8087051e10ec1df8a7f0ea6144c4cb8f6709e9004e12a8e39031a00b436081070ac60b041208c650e921c940098a75016a053c1518c6d1bea08e40028327014a1b9409b401385e61b044ca83eb08ce131425f814f002602d452d812a831b00b43608563031a06840e4899508ce19b20e4c6c10ce62db425784ab02ae08e41e88e3906f50636289802d0ac61b0426586d50efa0524099899f16ea1fa40c684ee82b70fb40384135805a1b042b1824b066204d40d082ed06ca0ee46e982e901ba056c0208239039207342018005070e0f441e783bc82b70cc4125836505d2374c360803f07d608740ad40b98d8202e2176c563026a068401682ed06cb364c1f58e9b1b260fac3608365098a05241b4842e86cb364c360843106ca26f4099842c8863144c4f8421d846a087430642ed805a158c09a81a10662092c6e982e905da08e411a815b83ba056c51942ed86621b041bd814d0292002419886c106f6052421782ed0a261822176c059049620ec10e828b00ee0bb2217c6c10f96100a216c5130da9105636083a9081b05240ea43e387ca0e8c26243b981c60ea4175861f0775061e05a822b00e1046610f8004815f1164017404d8a260f8a016c119013e00b40178363009a046404f802d005e158c20580e9081a2a4426584ef0996085457d8187007e00ec1e58d40809b00b40178255000100b60268107005a035c1dc864d015d0ee608b85630876113c074831d0ce9016e0be823e805b041c33c8563005a00d41dc840b01f603a40a9805a881b145c03843b9805a00d4083804d07710fa611183bb076a3a221dcc679022e054c1c7874907f6158c21d844f026a03a21c7c64d0f4100b61c7802c87670e1c1de438f82322a4404f419b8a3217240cd4309870208166d282050b19081e3f68c7c838b081c0e2423f870e2d4a041c3b30829016e0ef802f1c122c3421d8aea809b185430b8119013e045c083805b0156013401a824101ae08fc074844f0106077c20687570fa20b3c04e89ef0d8e00ba041c0e9042a00bc08b844f0482035c15180ab0c2a185c589838f0eae2ee430a861703be020a11fc0350482035c08ec2a3063a0c24015404d80b6046404f81070ac6077c026811d01d2102c19882a3047e144c14285d31d090e3e30a86170fa61f4433489ab16260ff469c825901ad047610a802f0c2a0c3433786750d6e10ec07d8aeb1619013602d823f022e158c21e804d061a1f6c3378b5901961adc017856b071d013602d81df0156185430b80e9009a00bc49087570fa204720bbc47501e5016e02d817701d20ee412a80e9016a185408b81df000200bc68580f30ed62c9a13dc3e904f50ee6227811682ef016c0748117089e016c06b8241006a013401780e9016a041c53f86150c2e045c3a489870cd225fc3b587c502760ee40ef867c80b7046404f856300b600d412080d712c200bc14c831d0c2a08fc30b8117083219d42b5843b064a163466783ab0e9211d45eb405b816a08fc08b830d06621f6c33a866f05d2032c0808b8b08761a8435b802f0ad60e3c02d83ab1bda05da02dc30d0cde1a8401786750fb60404065823f06620ba414c80d700b6108e0e680e4871f185430b84751ad619f202dc43b0c2e01041d58a7f08ea016c3a441198ac6135c0d0840f023200d435b8ba485bf0cc4174804305be0ddc0ad838e882b0eac02042d78012126209ac6b71d5d04660ef8563020e135c0d0840f026a108c08c80d7005e19340a986190eb6100404e89310c9a1ba43e98218823300bc326856f0ada045c20a842d0b72054c3748fb50e6e1b3c3ad8cc30802110425a84b102320b5a216c415005e19340a986e90f0a151a20ac02f0c9a15bc2b68117082a054c7da86cf198612d2215c66f0cda0eac4ca44158a7e10540174429851e02d2211c24101ae106635b895e882b054c3268ab888230ef474f8010826b135c0d0840f0ac61a745b38ac70b4a04d400282b100e110363298b44881339c445443c7901a22a2000c33d00010a0e6f4807080030a0c2048001158e10341e3840f820e03ec2b2809e881b1a7c57743c7800201741418409158e370410a83c7087a3ee21e3c1ff0c4a0572000c28300ba158c35084cb16a6000434a869309da13ec605428380ba0a0c19e8aef0d2a1a4c2ec8e8113dd0a0e19e828281ab02a406a429d89a6090c14e8e8518a601ba141c4090506132c3558e2a8507017420482830b8a13fc289851d025a22b2141c283034638ac5a9807913dd0a0e10a8283078e2be2141c24305060a2c04e828d081a03a457284710d32005c6da440d84860a2c096807916a5102e083856701f5102602e856308b2173c4918f011f2227ba0c8c517099606421f8c47107e10fd621e86c887e311145a2407f983a111447b405d88b201745c0888680bb08540e083f10f5e01743ae801900fe10621f8c0d70bbe0f6e60e85090a2209f4362886480bb1ebc4c3805d127603fa02ec3f507e221ec10a845907b6194c02e888487eb1a8419e83f50fce22121fac6a1067a1a4c2d986171776220a1f8c2150cae0f6e24380d684bf0954149825f03de2182037c4cb00dd0f663128a18822711dc089435986620d621eac26d1c9907de28b81f6862b)) (q (ReplayFast.packedGroup 6 0xbaa104c1e10a1630743d78b8916c60824285834188ba3072189c50b183a1ebc105825b11010786019850b183a1894189808b068207841cfc8511d0e21ea0f0c7ad0c4a0c343ed824b037a03740f0434190ae3a1c4404313806609a42858c1d0f5a25fc5c483b31db611dc268819d1a1a209a134c3b3114508b61628d2a844319347e08e2517310826116888483c323fc2688e09031a0eac0e88040823f047c13741c58c6606ae3d6897f035506f621e826883573814586416d9c7e02c205bc6b9016d05760438c65160500ce3fb815c80131ae4004803282bb0bf40ae82f711c2234c285888d0d72189446d856502da23a41468a97014e2d8c396416d8f5e1eb44ea8c651a4e27e444f415d85ee1ae40e2828d152e05b417e81bd0412057444183d305261fac0d588590fa602744e8881b0369057617e81c5037a1ae41468a9702da193c31282210a1605740f041bd8d72221c0de813505263ecc5b68d1910b9071617b81c48427193c23e835d0ef618d4194832f16d2006a107c3b31151017e23e817f1ada2b94107811f00bd07160b681c507a605fa0e2c2fd0c4a084c285815d0389084e44388d5042622a421d831300160a8c150885d03fe25aa0b6c2fd073e0edc14682f70862220c1a0813505261f4c0ce885913a205b40da44318d720edc1468a9706420e7c17e81bd044207862858c1d03c234fa110c50b183a1eb44bf87af0f0618944428cf3086221ea0dec28d110e04d4149819d10ba22a40b6c6b90a4a05b400f8221037a16aa1dbc2fd08c626ec3d6897f05ee0d064668883073e1ae431283d311962dac586832908e200cc23082a1068232ac33683b7018d118e17b846282470a840ce812281ef1d944dd87af13aa308c07b863088c70bf4231839f038b142c17e89bb0d7207140f08b170c9a0c845cc8b891c49078628586250482046c44b830d171219cc43885631c3907164dd87ad0e7a25fc3d787830c4a22146798fc1131e2c5c695895306ba0b2c0f081c488c70e7c443821305ee2352109c6b911520c4c0058241054222640ff82c710e60c343d7816b042619ca189c64d0fca21cc6218081010e21740a78c0e85fb0bf4015400988d20bdc35c8009062508260ff8461183a260410444618c4a006c72f88951502263a22fc1ff119a21cc26c894101a50eb61d6807088bb096c3d7429b84860a6c5a8445b8bda11a4614445788ea12a2228c5bd0763037c1d8444d8996144c1e28b2c84b7261c312825a88932afc43c425b8ebe0ffc12d8b9882d315bc0b444398652370221bc62512fe18d439e898706ba2e0c62e854d07fe0af405684a4886b11245e180828867163c2ad85590ff639fc676443192a62dac1658b1686270c4c337442f984201c220fc9d5130e1d7c54f84e0883723a431887af0876275c6928672881f193c3d787ad0f061d7c4bf8a6b0d0d0b3606987e50f5e0b3420f43a5874a157a1fcc51309960fe4537440381c60ea41dd42b393b60aca1f3c51701be249c1e2cafb070d0ece26882d08763249c1b2cafd070d04865b1888706ca226208dc64d0f5e1eb44ea878312fe046c0904369930e38c2004c313048a2db41cf8d7f001212641b4438d87520012190c65118d103de07b845a80bf017c2dd4085896a111c0424121961a34ac2da81210641057621d815c86d33b7c790875081730e1c05c4365848234fa1afc89918ca2352176c2ed01c61702104c88d110a08244434321838a254a0e6c1a30a123b920caccbf0b5905fe5ee87ea801307344b2817f001102a60ca80a8862f048436643058c9e11d4650415b8ca614f401686e10f0e0d7a026c04d02b62db42d086b519ed0bbe54881c6844f0e6c1de40db8082351c13980db044d09ae1c8855e80070c1c0c6800306860014071826a85db037461380e484431ae41108fb31f4e0f9c4ca41d183a23a341a183b114450bae228844d060a123439d42379d7215fc002838707520ef2031c39b079a15fc10e402580061344012855907360e441a180051b26018a0c6c4d10ba20632110c6b91d9a19cc11b8b6c811b03746a8808d021d066e0cd8004843b03b41c381ed87360e8c1de41c985e60dac365866083230c845bf418d87361562008c0dd0021055e31280a0826f19a462d413584aa0a4405840cd820e03ec07481df176101f61a182ea805b158c0168013081e102c074807d00e2132c0c88517044101f6009840f081603a4016856300b201c406684cb12d2145c6848a91034613bc1c081ed01be04d401a8b2d062e01f4177413582a60b042b181431f061ffc5b68674819b01c4009840f081603a401685630321031e1cf83b2817303941dd404d8a3a01c2009c18d005a1b04009804d017213141f28e3906f20a8c0ea40b98026158c01686c1009a19cc0d0814908590136009818d005a013405c84bd018e033205cc02d009a2db411c80130d820dec05c8e38809b10ec009802d0d82158c00c81a101d202e4289804d0daa38e4017814906f60de411c828d05460a6407680b501ae11f453f86770e9200d43a0824b1a0a106a076c39d07420102009c18d005a1b042b1801307ca04dc09a8161098a06841aa8369132a27cc076838d079e0f1209bc013017300b41f286c10ac6171c0ab86070a260682009c02d100a063401685630026035c18e81831b4a068405c81358d82) (q (ReplayFast.packedGroup 6 0x67401a83210482025429282d10766037c269856b147e0ca471c8505079e0f4409e80c682170c3416f40e782920cec1be40c9885616844e9808314490256005807080db10f464a400b80da002c3fb82fc801701b40058ac3055a08541e5810b1cc101b6005806d01fe10ec3fb805d0d4208546af8b41067a007c1ab8129002a0a8c04a813507e9025612e817480db002c5a086a1067a1a4c1e8805d00da04d431284591abe1f9c0028e81025e0b1c1b087ad06be002c02e806d026a116416387af130e2754350833d0fce085454e8ef680db002c019c6a1067a007c03682a91e0e06642568c6d1e79007e15081111681002e00588e1003e00cc43c8511183a1ebc4c38c451cc1011e157814b01260322019c03315b6007a019c01f063a00cc00588c911c2234c2858e61005602040b280e7131e236c02380858532090c0b88124808f0c74785808304c1007e0058033003e011c0d98181008e002c01988e110f2144448f40479522007e00588e111a6142c60e87af13aa051400588e111a6142c446844900160ecc457400b8016007c08e800b008e02145488136810b011c00580330c4a02143e989d1030204e4045887b00ce219a042c047003e002c0198625030204e40458d9f161a397c2c782a3031a2b8a023c033008e230c21e88870016115c03383d6808f007c00580330c4a04e40458095010a011c0bc84cb061a092c1ac811f02961fec4178e0909e60e041e54047878e011c5b2813519e5025609c800b032200cc312808b1102097404a889283230644266858f0a2e33846848ce50ba20e043fd83a4832313341e384330b662d92042cc4b110209743f581351ca9011e1e38a6d0609007e005801f005605f411f804710ba002c00f8adb10e60a547308081006609d4461401f808e002c042801f026f0604272401f808e0214019885d110e2a243d6897f0016189400f88d50b0619341a4867c810b00cc02388c310ba221c54487af130e378a023c00b008e00ac0be823f008e398479087db001600ac0c2817d01020a6456d8243006618943278051010a11d40c8867d026e1f4a0c8c5b510e2144407340858c4a230442b8c4b10da0974449829512ea2b243da87ad08861e644bf8229010a34aa028c31d0b1e133462f81db064a0ed41e540478066002c3128051027205b404589bb0f5a25fc02381811cbe367c58641818fb6092c08f80dd105e38242118082808f00cc09c86250116014402381798c4a397c4498c8310cd011e09c816d13761eb4312830d0496047c0e181bd006604e40b689bb0f5e1e0c312808b00a2230462580470ac61512028c03300161894028811b003e022c43d885110ce1444423401f8236133415081790a6233940c08083003d05e62c7842b099a008c0bc8c5f01060eac1c18cba82f3265418f836b04d60e4420b8f23036d014600584cd0b1e00cc312864f027205b404589bb008e1eb423a897f00a219f20bac85712d6220209cca910015048626681d107360f32028c5b319c210ca023c03310ae220444980870556382200fc19118bd002e00f80470546002c090805111aa19344548ad103fe34fa090c01f119a221c0bc801f006604e4461882b110e18945c4819d113204842848d291989011e00f88cd10ba05d4121802b0532002c023887304ca0a5408f88990ca21f92023c04702eb007c466888702ea05e60ff8abf10e505d600f885d110e2a243d686250542002c09c838f11a904e6107801f8066189400f8175027205e446581a903fe06ac60e41a995a2229209cc1750066189409c81ff02f22164465886f052a07120bcc033003e00ac0b28175048604e4132811f02f22d8c0ff82990c4a263c460847707b20ca410681a9050905e64c7889682eb007c015831d006605d4028c02b1cc2090c18e89fd11fe3bb40288265093205e42c283b51a8d05c60b881cd9c721f52028c02b00a239820bac139024b0a6412181711c72049474e8db882e313441328e4f032a062209cc047003d047e1988cc6808f00ac73081751d2e36fa00fc0330c4a011c08f817103c2232c134889501160a8c0ce81390a12071c00f81cd1ccd09a63128e05161a1f4c4e88b8903fe30720f0c1710066189428581e1011604e63288c1d0f5a25fc09c41e1823e011c0f082210c4a397c43d8e650aca04d457942218546082e6d4848b00850786285811f006618945c488971b3e2f320b8c11f006622fc7dc88811c3a21b45c48ed904162c5a08fc0330c4a05c408f889501160ecc452411f806605c445f811f171207fa0b8c04702e2078428580ab0c4a30743d6897f0e7a2b545dc847702ad08260ce8651193107862858171023e358c1d9888e823f0b0408d864f16ca11d460e85b707b21eb4197873d023d05c628580330c4a220404a889304d2022a04ac6250496046c60e87ad12fe1cf410940478066189404a88bf10b2220c544808705261ebc3da87ad04ea261c3cc897f008e225408d83d3119619345868d2b08f60cbc4da8b8903fe17c424f8a7e808f2a243d6897f0f5e275c1498625008e2b545dc8241096219ec585870705ea05c208dc30d06621f6c53d80e4812b00cc312850b183a1ebc3c181e1062608240458221073e0cc41258cc70386025467989531109025628587af13ae27540b689870c4a196408d809510e22c440b583fd0af2) (ReplayFast.packedGroup 6 0x2272018c061001226ec01882510a1e091c089886c806326ec3d786250061018644089bb0012222c02e8113111900c600589d5130e1d7c06083fe8057002c1a0400f801e00ac018806100e100c601580710f1600ac0a980d7001e00b408380710012002c074822b006210ec01a82f918ca198a018c6c104560a8c0d7833100620ac2015c45900550196005875e80c31aa42e28da30a3a10141f681cf0c1e181c77f81f9147212fa026c00b13761eb439e897f06ba00a2015c02b00c2019c032804d0fea0cac47487af0b7a24841d840658f160132030c04d00121e2c456402b8056013603080670016019409680610c4a013446588d317d226ec3e087af0f5a0bfc1808202809b0194026803300d304b41958904809b003c00589bb0f5e26ac02682b880cb0184007806500cf00cc09a4065801201941cc88ac80cb0024468825107161caa030c00f00c2220c69d8865002a21f2030c0090016222c3d789ab057221f4026c43b0455003e402800e80931b042de84d10a3a0fb45c2890d139a08d402080ed029a34841f1838c80730024456402b8b7a13445ea400f801e035c019802b006f13442de842e80671b0411d82a101ce08ca015c009020e02d404f80e90d820084038851d07da00ac3078607047216bc1e0806880571b042d987ed0676052401583a903aa3564076402b810e34bc4a587488033038c20a87b101d9003e00787f50f1622bc43e88a50012002c456832b1b7a05b460e87ad0e7a25fc3da87150f5e26ac4c388690dce0cfc0b5842506ba06b4253400f8032008c00f800f00160cac60e87af04b6229200fc23b0a3e291a00cc153002a003c00a816d002a006400f886f10b229e4033401f801626ec20f87ae8033002409688d104a200dc43b400f8012222c441812d001d005628e86c10476067415080e70145003e0b687e310c9002e00c80098012002c007809502a5003e0048153001e002c3fb8048801f0024312800f016a002c00f802b0d4211646af82a3067a0d5c0a380148057054c004400f8012189406b801f0256027c0b5800b03fe260c01682f70012189406b801f02560a3c30a81170fbe08540a9400b8012054c19e8ac6801300cc3fb8033001e002c01c8095001200d435c845b005e15ac00f81ff020e00b404f802b02ca136c3ba86a303cd00e60198a3d001d002e0078033147a002a007c03305ee003c005809f01ae00cc057800b01f6007c09582bb020d003e01982f7001e027c06b801f025600cc0268039051e061a01cc107003e04ac019804d0072359c01a403982d6090463287251616061a007c0c90066007c00780610072116443c4061801e00cc22c88d28073003c00f8039026a143c01b803980ba2232007c033003e003c0a7803905460bc41158868807300cc007814f00720a8c178822b114900e6019800f029e007c030828d026a00e2030c0330a1e034c3d789d5163e053c151803985e208ac43e400f8c9e00cc00f800f10ca21340438c431ace3ec2007c01f02da00cc6b3800f1196221444b885b0a1e05ac12088e9127e2c2a007c0331ace193c007884f10b221441208064801f00cc6b3800f1106057444a400f803e05b428780d30f5e27544c38169007221ec56083fb088e10943d6873d08fa003c283840e80b7193c23e82cd1ad9014623a864f0dde26ea019c03300a2090c14c86b7086a108420c832507860f2a028c03300a21adc2cc83f880a300cc35b806100a20c3419887db0496047c08582a3017a2e2c145821f06f6056411c81dc80a30144030805b00661adc13f801f01022d8c03688d3111a2c1c43c80a70fc902065b188bf10da220476c82910fc901b65b1801f08e6022c44a887b10ce225c09a80d30a1e05fc3d683d90b721cf418b832e80c3016c01986b71b46162402881b1003e01b4469888d160e21e41238061113d01b600f8e0f003e022c43d8135023901860b5841a80b700cc35b80d700b609fc017405b80a200cc03081070c9a045c35b805b006a1f6c12580cb021610f415189ff016a3e843b0405b80a2045c0198061020e19341208c351f6a1d5c3b1815b087a01b45c185b913fe033c2a64051819200ce0058117006602540178051020e03ec016805b08ea2c342b5864d1c01016e019808500b600aa028c00b006602540178085005606140be8e6101020a64121831d022e317c21d808300a206f43a483fc80670214019804981fe002c0fe8995077e2d04350833d0d260f4400f8e8109962dd40244033801600bc01981070c9a00b42b5811701f6380456e40858016007c09581ff013e02143508b41012a035c0b580b7005a041c26d8775067a1a4c1e883571d0231940978361006902de3508a92810b002c04f811701f600bc05b811b003e00ac18e80848237002c06b802f013e045c00f812b01f600cc4fb81068067002c00f8143023600bc32787db0196092c06b8117087a1b4c4ff875d0fa2084a00fc01f0066054a08ec47d0c9e10f44dd8d6d17ba18d40f5411188ee26ec64f87ac81931adc064401f803e031e15081f4803f2a4400f409580160c740fe401f8016027c07d8095022e007c01780c7016f02dc08340c7812a1344005801f005e2e2401a865103be031c4c383ff0102398462380d6818f1f4410440b795ba1f443c18cdc812b002c35c80b708b2035c01782a1152e)))) (q (q (ReplayFast.packedGroup 6 0x3b20c5c3a902c2109c27f40bb8d82144c3f680bb023316a4303860907d6383205dc6c107420c2c1f18118805300a4057888d069a227a014c00d017621ec0038193110a033c4dd818b17d21ebc3d68987135625fc39e80f5035a00a425a85b917f102ee05d800c819b07ac3d740bb800e02ec01c86c10a26132c1f682a506a200140a483a9098a0e8407685a919ed02261f686c11d7e08ac1d483a101da1fb404440bb950a001c0c98987135607bc0b58897017626ec02687ad0b7225fc5fc8115065211c40668a7510a1033601986c10a26053c1518c6d16e20de411c8c8f019a180c65c41eb83de223a0f3c0ed0449064e28981fb0b0e3cec1718cb88243092c266858705da018c6578193000a1ec44f480ed070e100a072c3811b2638ec0b380dd1c5e039206cc6c11d7e053c11583a3075203b4117800480270484076400d82a603640748117005e001c00681dd00262ce2006c0e9022e113c5c4823b01ae03a40038513006a00340b280c283c32a4400340d983c202dc0f3894301b1079e0f080b71102001c4dd87af03de113444940e381c60fa20f0c1e103ce001a0f4c1a1035a0cba0f3c0af0a26132c00541e193761ebc4d581e1033e2234564836704b201920f0c007057e0a020eec1fb0ff632da03ec2ed04460e6c129807c83b7044c03641c58f5a25fc23a843f134206840e241d981ca0dba0b3c331164101ae0b387bf0e8201aa0eac0e51ba50446063808a8017002c08841c9801610da066c00b0391002600480cc83a7002c4ff41d18016112a03fc00b00fd073e00583d880d7002403541c5801607aa0e1c00b064507060048f62837f002c15b41bd80160ae20bdc00b02f506e600481e881eb002c07a41b780160dfa0d9c00b1b7906c60048346835b002c1ae41ab80122f9a09fc00b027d06a600481d28343002c31a419f80123e720ccc00b0bf50656004831483230024188418f80122fd20c3c00904d9060600481a082ff00247a8417d80123c6a0bcc00b162505ae005841282d3002470c415f801238d20aec00905c90556004815482b70024715415980161ea20a5c00b194105160058e48827b002475b41398012244a09bc00904a1012e004804a825f002c57841298016328a092c00b0f81047e004891a823b002c3d0411b8016253208ac00b0cf9042e00488d881ff002c34040eb801203aa074c00901d1033e004888a8193002443040c18012237a05bc009118d02be00488e6814f002c20e40a380120c9a04ac00911a1021e00485a6810b002c32e40838016150a040c00b0cbd01ee004887680db002444e406780161604574865e8057002c37440258016299200fc0090bbe0f52007c18d16f1001e004800b003e009408b809f01d2001c07d8575089e197403d800e804b1164007c153000e007c00780d7013e03ec0ff81c7004a1efc5c48035076631940834025801203a47588b890069003e004801f013e03a400380fb0aea035c0af8009005e03a42ba8ba70012002c07485751d62197c01a82f30662092c012800f05d21dd408381c30d46343a012c00901d22e24007812b1d5a041a00fc0090016001c00f802511a2380c441802b026a2e2418a834f04ae1f12015c0090016234470188bf119a26ec67587af062a26ac5058ca30bf60ae401588d3080e0fc43a5402b8012002c46887af1356198417982b90f5a25fc312819f1ebe18d423a800e804b0024003801f00da00ac01281351712067418a81ef0f5e06d401880df08f100960158277004900ae004800b000e007c036862504da0b943d7802b026a311c033402b8012001c00f826d118e315c012c215000e007c0368025005501b6004800b11162204443844f15e100b61c38a7b03b206546d3401f88b200b400f88a480d3002c08a401f805a007c015c007038e00aa016c01f000e00c401688d30016002446688d1093a26ec3d789ab03de104c6518895171221bc0ff806193761ed43cc87af130e0acc63d804c8063002409a829317120b4406f819d0766134c5b481bf06522184431825f10ba304c3e88bf8805b007c012c00713761ebc4ea87ad004a00ac0f781ff0a162e2444c402580121cf44bf80070c4a237c4738aad11b213441688e7304960cc416d8213070e068c53d818f0371007e4468007110e09f444180090016222c2ba8af1183a11143d787ad13aa26ac5d582f30012002c39e897f11161894556888506ba06ec43d800f86620b6c53d8386800f001c0388007001e035c00f80c70255007e04f816b0012002c0748117089e027c3c5802d16020ae2003c025000e21f409a801f00460674119833b1bb1009600388a5001e001c0128da3007201a428f85c50d5608ec1f7860f07921a42012c00b001e001c4dd87af135621f401881ef1146113c457888f0572197422b8024806300244568007800e0a340188061110500c60078007051a00c4030c1f5026900c602e888d01be0024440888b089e18940e080f302261d6469d8b8310ca02746ea40078012002c00785df00c200c44688e03117e26ec3d789ab1416198415c865d05fe14f45f480068063003c0308625006208546d18de500da0194542406d8012002c1208ed9113a09d409682590f8100962b185bd004900c6018800b189900c6005800f13761ebc0308625048200c4033841f0f1604b2033c0091712) (ReplayFast.packedGroup 6 0xac2053c007112e219c44a850f16b9028e4dd89ad0031025e4dd87af135602345488024811b001c3c58073021a147457d81bd025a10ec00c8081070e0bcc044802105ba0b0c05e8e81077502260e58006802f005c1614073800e090c14e834a80d310ec0de406791d226b40a2406384de085202ec00d112a019c181404f80ae0e8c5268224809b001c01e803b029a0c6c06d4033800e1b0414c803d029a0e8470983e31c7100c600382991ae218b2012c529003a0434010827b000e14a414c8204803b07dc003401b800e0a64121803b06363b9c7988f16801f00340074013865238e407f8471044d003e21f8176801b095400340099182159c461400780121164003400b867a2da2003c009042a003400580fb01d2045c21f800714b2041a003c0090b9e001c265800b0bc201c2004c153000e0024019800b005e11f400d85b3050500260058071000e002400785170996092c1988221002606941008f7680270cc4125851715f60762007c00d001600c2004c007001200cc0128d93003a018c007834300260ee200ec0251b26164c4ad80ed029a0374087808d003900ce0058007001a00c65488142804b0e7426685910722018c11b401d9aa2025c039821b0171006e0748445005e04540d487d105e61d746e980cb014d00260a98007001a03ac0058117005e03a4227801b02860024012801d0ea9009662a80e8803b0cc4125800b01d2113c265800d01f6035c2d98b7d0422007405a868d14fd007612582a31b522b8405185910671006e0058117000e00bc06b80e91712264c01a85b3042d002e00d84590015006e006801b019e00740188038803b003400d80c103c201ec40387af130e04e4110813c8037003400d801d111a00c4457401d8036003400e888703c205b40588511183a1ebc3d689ab12fe033200ec01b03c204d200dc04f003622346a988628037078400384cb001a002c24e801b110e21944dd85110f5e1ed44c389ab0f321c5443e851701ea018468d89990385006e0f0800b093a006c00e89bb0f5a092c044401d801612740f0804f003600344dd87af1356017409487b70df21eb44bf87b50f32001c005849d003a0f1c0198868803b26ac09489870c4a145c072804d004a144442680bb17d21c0c00e806907e501364d583010e9e2e4404040258c4a06cc02682b30049017600689bb06d21eba027c1e1009e017444640cd801a221c312822110f6029604581ba80bb00344438865100e1ebc4d589870a22002c24e80f500c2207c110887a809f0784006804f11c221e428881f30442227a027c1e100161274110801b801a1394312801b10ce201c3d789ab02521444019c1b300c1004607a804c8017004401c8011019e003400580311b3a04d2005c011016e189400384cb0a2e26ec3d7800b130e02bc54e8214803311140424011809e00cc02e80a5054e085407380190022215a027c03300ba0cf40278135033a2da43f48ddf0c3a36d40b98f00809f00cc052805d001a189400389bb0f5e1eb40f7873d11520064449804f1b520e4c3a54019842a26ec3d789ab0f6e1dc43d6873d03de1d7400c40a58066017410a8d9d026a09da00cc1d1087e0062019c00d0066221c1ed80331102003408981b8806700cc09a800d006202941778c1c814b00cc09a8b89001a00c40664033801a06e44dd803302262202019c0e30066228a044c73d12fe18940068212806700340dc800713761ebc0f7810901c60974052802100660222071c0a5001a06e400389bb0f5e07bc08480210f6e1dc43d6897f135618940e280891152214c08880e31c4e0682088cdff0275022628b8089021a03941cb40a5801a06e400389bb014a1ebc0f78221111d02961518517011202944de41099712264c44985b30501039e00688a881c704a41b680d989623ba422040d18afa17ac0f28080817704a40cc816b088102e620181ed0009022e241832d043100660948019173900ce2228174803315ec21286fb0c4a074c16780d1142d0036045800d006602c400c8e3f0852035a00cc08b0032001a045cb810115029657d8e848117022c00680c70162035c14780b5051a054c088820b0069022e00680c7026a017400680c7026a05b4312828d0116082c43d40a38662153a044c7af03de00a60ed8892801b00341b18006801b054c0064011888a2e52006c007001a081c19d80330a2600440ee8afb07ed00460068007003200440448277005200d2044c0cf00da04f4120811d0e9100a606b86770169006601986c1029e0a8c1038057067602940738379017e08e408481af0145004600680070996144c00c802900220ea409080bb01c500a600c80d7000e0034014807101d200d417c8241017210ec66c8089016902e61d480890d821032014c207000d006600680290032001a008c5130fda004405d80b9074203b42d4818b03d6001205dc513078902e60088f570a260e8c06c40118fda144c26583ed0172046400840b9854a064a008c3ed0fda144c26580b9142607742ca804101ba004405d83ba8173066c6c283a3032e02e20f5c2310c1212ec3054193870a0e1a0c5c51309960f941d183c501b204662ca80ec81b3132c1dd83bd01ba39fc7b640bb87460e9a00cc0d901760cd4129801881771b0428987ed0176053408c40d98d82144c265814f01b202ec0c5839d04ce)) (q (ReplayFast.packedGroup 6 0xecc06b852502b60bcc1a98505018616cc0b2811b1ef20642007c00704860024146800f0d82060c00884cb0a2602c405d804d008216a4070860702c2171c03387ec80230024146800f018e1894008816f00420144002832b183a1ebc3d68987135625fc1b880c701c600cc0344005800e1e2c0028057002d0046004828d001e031c039804906560dc401c400f8012031c007802700e622ba007c00700120a340078b5300220cec1034011800e144c6b88079133d003e063800900aa031c0048625003e00540868021008e0cac60e87af0f5a076c0078987135625fc0198010808f001c04682dd0f8a0b0c3ac8d4a803f001c063824300120a3403981cd0656171c60e87af1356248402d81cf06ca001c23880c700e630140a08047048607342e38ae1053a017465f8a4d049a007c034405d818a1264003405b800e0ca4098848b133d015602880730071014603d82950191012e74988708093001c0c186c1029e37d401f84c5073a03b46d28239020900fe1d1838c804f21e414a8862801f18944e8800e803f088c1de810118490056436829510ad00460968455037a02040cf82e708a60bec5dc80108013002401c80150012007c01f89bb0f5a1cf4013403f89961cba00fc009002a007c01c4027800e090c0058026803f001c04a82d900f6034c00f87ae804f001c10a89ef004e027413780b6803f003400389d505b204dc00084d9012900560048039000e012400f8009002a0304057829b00f6201c3d6873d007e001a024c007003e145c0048015018202bc312824305360f9c03d810b031e201c28881ab0f5a052c4bf84711a560ca40b4899f02620a640d18a2b030a01dc0f3401f803e002400a80c1012a02bc00381e30f5a1cf401fc2d31ad900963c180950182042c0d88d2b0596019200fc009002a01b400380c1012a078c3d78625015e1eb44bf89d5003e090c2688ad50e7a061c14c808b0962009404e8287133e0b0c0d183290ba20e6c07f87fd043a05a2012c04b01ed00560048015007100661948bb4802b005402e80bb00490056004803900120254057806d003200fc00a805b00f500fe02880b680330254057862500321274024810b13761eb44bf808b002a04dc07b84c7096216e408d401993761ebc3d687b70ee202dc2ef80af02d20722008c425096a141c5b540098012022400889bb0f5e26ac01f82150e0a102400c403f93761ebc4d5803f0ac60214222803f000e158c004808900aa132c008824305320a6c27583c71b6623a407687af135602041798163011e09c47908b6109ce0e1c408818f044a3a5c3be899e807f001c008808900aa0a241e388e90f6a1e643d789ab0c4a250c065803f0102021407c8087114e22a445780998f5a25fc3d7878301b5023e00382990486023a043c00d113e226444b80990b6a0344735403f802202242044009801a021c00889bb0f5e26ac00485631bfe0212004c0070022022402a8289078e26ec06687ad12fe1ebc4d589d10c4a037400380eb0036163401f80cb0532090c14480a300122d840ac82f302c63c5c0a881271d2e267a051c0ab0372032c0048e6f02b22ee432d8477037d009e00386ad004d0186216814900c102264dd87af130e2b14008808900a90186003829900c20cec1bc4089800e144c267823e80cf04cc1614061800e144c2658da514862f142e380170fd900c602e8c050a260504018405d800e144c265835a80ab02f402e8215025a028a013c299067a009c02a8bc080bb189404480bd0022071c47487af13561eb44bf8783047a033c24e806713aa0174096817b01ca018422f40e5800e29b421c8bf8811302f40088089036e111400880bd011206dc21d8dff01c7001c1218299030605841d483a31a99022628f80bd025a0494179808881bb37fc0bd405d825a06f404080f9112a0ebc02e40bd84ee114400881c711d21ebc4d580cb0ac6020404282f3087602cc04d800709a20a6457d8387031209e44c584108167001c1218dc10676048a04bcf21053d00ce06580070b1636945e48563180a08541218299006605047088085008e10ec0b7838704e6004c08180ee8023004400680878002028c10a4011810e00442b180a2810f004404b80bd000e021c059851702fe158c14c84eb15f616344dd87af13560204179816304c63a5c01083dd058502f605e8517000e0f145a940bd800e025c00884d10ac60a6416881ff11d205ec3d7843b13560204179805f02de06241c3827908223a5c1cd82c280bf001c14c824302e209c2008c007053202f4003809700be26ec3d789ab0f5a25fc14c8243130e275409681bd028a0bcc06b81ff014e0bec008849d08be0184469887914e6236a030c2fb01f226ec3d6897f0f5e1e0c312806101b716d469582c501050186030887081af149404440cf837a05140ca8e0302be0b9c1168d0e819b274431281b9001e224c16a88c280bf001c268829905a2032c02f80bd8a2e0c24684405f812e26ec29e81ff017a017c47040cb800e0a64121818d1c720b0c0988e9d03460d12008c6250372057c56a8010817b02f4222817a817b28142ba82d511a502c600384cb1e9d001628e87ed0daa2e1408f82350472010400283c107b9025e04b80b10177001c14c838881631b0400a878b025a049417980070a3a090c14c8afb00e6251413882c30312) (q (ReplayFast.packedGroup 6 0x1c017800309a2145c1f3844509fe16cc022400380061c1400380090002000c10a809f00d6045a001c009000e0004001802f00ea027a001c0010012001c006802f013e15d40018117089e2dec3e287bf0f92054c0ef86690eb225fc3b881ad034204541fe84a3094e178c0788701027d00360008009000e00bc04f8075000200bc0a98007001200040028035016607fc04f8575025603f426880df001e00340118e39039a004c74e816f068900360048001000e027c2ba811703be113c5bd800d0f7e1f24334875912fe1dc41fe8b83035a128c05680a08013001400080fa800b002436080050a26037c05d800f002e004402685a900c1002600283630002001c08b844f0bbe00bc0a981df1a16003457587570ed619a40d081ad0ff2317415e400580120014003844514aa0212004c001006e0602002c001001e002402480c702de008400280708013000403880070002045c2278215011a01cc3e287c9016a1dc40ef8153164d001e00080e88007134400382530012000c05c881301da007c1a14009801600b2000c001001600240078e5a800f0ccc0eb80148007000c003400d801a03ca00bc183000d00562ff800680270b0c0034011899e001a007c299000d002e18380068013001c0008245060e0abc0048527049d0026003800100160c6400080090016003c00382af060e08544d183370bfe0994108827906ea024c0a382d6801f03ac00382af060e0cc41bb821102cd002600380010582189400582b5001202bc09b831902d205740e787ad12fe1cf40f44009800e000400582b500e60cac18c800880172e240004009983a1ebc4d5898700160dc4004400b9bfe06f2004c00700020c1c17688fd1aa238441948387039e11c403e4001801e11640038009051a003c0058001042a014400a843f0c4a00440bc87568023001c004800b0002005400789ef013a018a000c0070016003c10a8011000227bc0f8809d016e09bc3ad87b7007201ec00e80c10a220572000c00d0016003c10a8013002e0f1c0004017800e0044265800f04862b844f78db50bc1004e005800f03e2004400e80308023001c005800f042a00444f781f1013a02dc21e86d304dd0046006800f042a002c00881ff0003000403f40119702003a005c0070486002c007c007001e0024146801100260064013801716c2006c0128033183a00a41e3403380a2189416a83871022012c3d789ab0ace02645db4029800e090c28b8029008238e41618e9d068900a61028006804b0024428829510cd006e0038009001e004400c801700a20084013801301d6005400d858d021a009460e8509078e0e041cb40258c4a1ebc3d68029135625fc22a881f17722b5406c4019800e004c008800f00120a343128243004a00f4019806d015e01ec0608511039a2b84023814f0076057401f87ad08fa1cf40e780190801011e060807b0a2202bc055862502ba1eb40b4897f0e7a068404581568067001c0098025007a090c008800f00120a340e68ae10066053c01d803f00820f1c1b8404187be145c1c0830e807f0e741d18395044900ee71e89df017d00ce003824300120a340e6805915c200440078625037200cc01d850904ba1444048847710e2113c5d8403b801e06e43128c1d0f5e1eb401489ab12fe0292019c2491185009600382430b1a00ec6a340138022003c004828d03fe004c0138051183a1ebc1b8816f070e00cc00b81ff183a1ebc3d6897f13561894052401790ba0a544394013800e0024146801100de004c00781ff0486073400b80af11a623842ba8c1d00fe1ebc01189d51829005e0038009051a090c0e68013002201bc055800f03fe189400b806d018205743d787ad12fe1cf40128ad50116008c23e81568047032c1cd801f038205f4027821c802f003c00881ff06e2001c009800f002207fc60e87af0f5a25fc4d58009051a090c0e68625002e026c57d838700460294019c007048600241468811014d008e00788a8802f01640a7840507c2005a00fc5d107361ff200bc03f098210ec0de874d0ac6032a009c00f002207fc00486250372004c0288015183a1ebc3d680cd13561e0c4bf80cf0196158c5bd4013801e06540dc801103fe18940558c1d0f5a25fc39e8013016e03040b48bb915aa0282009c0070012003c00881ff183a090c14681cd00de1eb44bf87af0f0626ac0dc8625019a033c1cd85d1107e005c179805e8023004400780330072001c007829b003e004401981b50f5e261c4ea819d00463b740e380531b82002414680a9197a004c60a8ac5073616b2009c007003e0024146800f002200cc14d81c7036a1eb44bf8dc10486067406a888f0652014c0e7847111520b5400980e48067001c6e083290536090c1708053033a18941d980d70a4a0f840ad8b4d06a60d5428280c30b660dcc0b284c5032210ec50688d3025e238200fc0071b820ca40ce829b15a20a7400788af038e30743d6897f1a1a046a00bcc1d135a0202009c00703da0e6c1d0839d012e088a008c007001e06e4004828d0c4a090c14d8dc11baa0ca404e8011038e005c60e81cf0f5a25fc39e816f02d20d24702877b070e34ac0978f1f0876004a00bc007001a003c14d81b90022071c6e08329034e002431280ab052e1cc460e81cf0f5a367c1a4897f15aa022c24b4011800e3704194829b033a) (ReplayFast.packedGroup 2 0xc0028007000211640aa4007800e00340088009000200bc49e800f0026010c0d1800b03a9004e0008035000a000c0008009000e0044006802f0ad6054c164808b1a5606ec3e287c700561e1c16580828023000c0008106801b000c00380050002102a001c00100060eb400080710002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476516 : (runProg 6 (evenMask 217) (s2476516,get4 s2476516 0) p2476516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h33 h35 h42 h43 h44 h58 h64 h91 h96 h106 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476516 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1105,(R (R u43 (R Z2193 u41 41) 43) u44 44),Z2900⟩,⟨⟨Z421,Z4055,Z421,Z421⟩,(R u91 Z1365 91),Z2398,(R Z3234 u64 64)⟩,⟨(R u70 Z668 70),Z1500,(R (R u115 Z2642 115) u123 123),Z3469⟩,⟨Z884,Z1731,Z2771,Z3801⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,(R u71 Z1155 71),Z2303,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R Z4104 u36 36),(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2456 u44 44) u64 64),(R u96 Z3294 96)⟩,⟨(R u7 Z706 7),(R u96 Z1523 96),(R u115 Z2681 115),Z3546⟩,⟨(R u115 Z937 115),Z1886,Z2794,Z3833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4009,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),Z2333,(R Z3103 u123 123)⟩,⟨⟨Z575,Z4142,Z575,Z575⟩,Z1428,Z2483,(R u96 Z3310 96)⟩,⟨(R Z763 u32 32),(R u96 Z1570 96),(R (R Z2721 u37 37) u49 49),Z3620⟩,⟨Z1003,(R u70 Z1950 70),Z2835,Z3874⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4030,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1291 u58 58),Z2359,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1462,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3380⟩,⟨(R u65 Z837 65),(R u96 Z1622 96),(R Z2752 u125 125),Z3737⟩,⟨(R u6 Z1063 6),Z2042,Z2860,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1126 7),Z2269,Z2907⟩,⟨⟨(R u42 Z440 42),Z4060,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R u91 Z1373 91) u123 123),Z2412,Z3245⟩,⟨(R u70 Z676 70),(R u96 Z1509 96),Z2647,Z3491⟩,⟨Z894,(R Z1745 u106 106),Z2781,Z3816⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3991 u36 36),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1176,Z2311,Z3052⟩,⟨⟨(R Z522 u107 107),(R Z4109 u36 36),(R Z522 u107 107),(R Z522 u107 107)⟩,(R u91 Z1410 91),Z2462,Z3298⟩,⟨(R u71 Z721 71),Z1534,Z2685,Z3566⟩,⟨Z960,Z1905,Z2801,Z3840⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4013,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1252 121),Z2337,(R u57 Z3111 57)⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,Z1433,Z2487,Z3331⟩,⟨(R u96 Z775 96),Z1575,Z2729,Z3707⟩,⟨Z1032,(R u71 Z1993 71),(R u115 Z2839 115),Z3878⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4036 u36 36),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),Z2371,Z3200⟩,⟨(R Z628 u69 69),(R Z1476 u125 125),Z2583,Z3386⟩,⟨Z858,(R u96 Z1627 96),Z2757,Z3758⟩,⟨(R u6 Z1076 6),Z2049,(R Z2880 u64 64),(R Z3916 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3972,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),(R (R Z2273 u106 106) u107 107),Z2911⟩,⟨⟨Z453,Z4081,Z453,Z453⟩,Z1390,Z2424,(R (R Z3258 u123 123) u125 125)⟩,⟨Z686,Z1513,Z2665,Z3509⟩,⟨Z898,(R Z1846 u99 99),Z2785,Z3825⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3999,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1193,(R Z2323 u125 125),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,(R u96 Z1414 96),Z2467,Z3302⟩,⟨(R u71 Z729 71),(R u96 (R u91 Z1561 91) 96),Z2689,Z3586⟩,⟨Z976,(R u70 Z1935 70),Z2805,Z3860⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4018,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1260 121),(R u42 Z2342 42),(R u57 Z3118 57)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4151,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1450,(R u121 (R u115 Z2525 115) 121),Z3339⟩,⟨Z787,(R u96 Z1614 96),Z2736,Z3713⟩,⟨Z1039,(R u71 Z2004 71),(R u115 Z2844 115),Z3882⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1317 u122 122),Z2382,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u6 Z644 6),(R Z1480 u125 125),(R Z2591 u122 122),Z3422⟩,⟨(R (R Z868 u2 2) u17 17),(R u96 Z1631 96),Z2761,Z3762⟩,⟨(R u70 Z1091 70),Z2060,(R Z2884 u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R (R Z2297 u37 37) u41 41),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨(R Z472 u106 106),Z4086,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u96 (R u91 Z1402 91) 96),(R Z2433 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z697 7),(R u96 Z1518 96),(R u115 Z2677 115),Z3515⟩,⟨(R u91 Z929 91),(R Z1850 u99 99),Z2790,Z3829⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4005,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1204 96),(R Z2328 u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u96 Z1418 96),Z2474,(R u96 Z3306 96)⟩,⟨Z739,(R u96 (R u91 Z1565 91) 96),Z2693,Z3596⟩,⟨Z999,(R u70 Z1944 70),Z2821,Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4025,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1275,(R u42 Z2348 42),Z3158⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,Z1456,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3373⟩,⟨(R u65 Z830 65),(R u96 Z1618 96),(R Z2747 u125 125),Z3719⟩,⟨Z1048,(R (R Z2033 u36 36) u39 39),(R u115 Z2849 115),Z3886⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4047,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1321 u122 122),(R u43 Z2389 43),Z3211⟩,⟨(R u6 Z653 6),Z1488,(R u115 Z2624 115),Z3437⟩,⟨Z876,(R u96 Z1636 96),Z2766,Z3778⟩,⟨(R u70 Z1099 70),(R (R (R Z2112 u97 97) u106 106) u107 107),Z2889,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1118 7),Z2266,Z2901⟩,⟨⟨Z433,Z4056,Z433,Z433⟩,(R (R u91 Z1370 91) u123 123),(R u43 Z2401 43),(R Z3235 u64 64)⟩,⟨(R u70 Z670 70),(R Z1502 u32 32),(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3470⟩,⟨Z886,(R (R Z1741 u97 97) u106 106),Z2776,Z3803⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,(R u71 Z1156 71),Z2306,(R u57 Z3000 57)⟩,⟨⟨(R u91 Z503 91),(R Z4105 u36 36),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2458 u44 44) u64 64),Z3295⟩,⟨(R u71 Z714 71),Z1525,(R u115 Z2682 115),Z3550⟩,⟨(R u115 (R u91 Z939 91) 115),Z1892,Z2796,Z3835⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4010,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 (R u91 Z1246 91) 121),(R u42 Z2334 42),(R Z3104 u122 122)⟩,⟨⟨Z576,Z4143,Z576,Z576⟩,Z1429,Z2484,Z3311⟩,⟨Z766,(R u91 Z1571 91),(R Z2722 u49 49),Z3689⟩,⟨Z1004,(R u70 Z1951 70),Z2836,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4031,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1292 u58 58),Z2363,(R Z3183 u58 58)⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,Z1465,Z2570,Z3382⟩,⟨Z840,(R u96 Z1623 96),Z2753,Z3739⟩,⟨(R u6 Z1067 6),Z2043,Z2862,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3964,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u7 Z1127 7),(R (R Z2270 u106 106) u107 107),Z2908⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z4061,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R (R u91 Z1374 91) u123 123),Z2416,Z3246⟩,⟨(R u70 Z677 70),(R u96 Z1510 96),Z2658,Z3495⟩,⟨Z895,Z1836,Z2782,Z3817⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3992 u36 36),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1184 u32 32),Z2313,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z527,(R Z4110 u36 36),Z527,Z527⟩,(R u91 Z1411 91),Z2463,(R u96 Z3299 96)⟩,⟨(R u71 Z723 71),Z1549,Z2686,Z3568⟩,⟨Z972,(R u6 Z1920 6),Z2802,Z3854⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4014,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u91 Z1255 91) 121),Z2339,(R u57 Z3112 57)⟩,⟨⟨Z580,Z4148,Z580,Z580⟩,Z1439,(R u121 (R u115 Z2516 115) 121),Z3333⟩,⟨(R u96 Z777 96),Z1576,Z2730,Z3708⟩,⟨Z1034,(R u71 Z1994 71),Z2840,Z3879⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4039,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,(R Z2377 u106 106),Z3204⟩,⟨Z633,(R Z1477 u125 125),Z2586,Z3388⟩,⟨Z860,(R u96 Z1628 96),Z2758,Z3759⟩,⟨(R u6 Z1077 6),Z2051,(R Z2881 u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3974,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),(R Z2275 u106 106),(R u57 Z2919 57)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1391,(R Z2429 u107 107),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1514,(R u115 Z2674 115),Z3510⟩,⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R Z1847 u99 99),Z2786,Z3826⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4000,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1194 96),(R Z2325 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4133,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1415,Z2470,(R u96 Z3303 96)⟩,⟨(R u71 Z730 71),(R u96 Z1562 96),Z2690,Z3589⟩,⟨Z977,(R u70 Z1938 70),Z2806,Z3861⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4020 u36 36),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),Z2343,(R u57 Z3122 57)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4152,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1451,(R u121 (R u115 Z2529 115) 121),Z3341⟩,⟨(R u65 Z821 65),(R u96 Z1615 96),Z2738,Z3715⟩,⟨Z1041,(R Z2005 u99 99),(R u115 Z2845 115),Z3883⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4044,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1318 u122 122),(R u43 Z2383 43),(R Z3208 u125 125)⟩,⟨(R u6 Z647 6),Z1481,(R Z2592 u122 122),Z3425⟩,⟨(R (R Z870 u2 2) u17 17),(R u96 Z1632 96),Z2762,Z3763⟩,⟨(R u70 Z1093 70),Z2061,(R Z2885 u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3980,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R u71 Z1150 71),(R Z2299 u41 41),(R u121 Z2942 121)⟩,⟨⟨(R Z473 u106 106),Z4087,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u91 Z1403 91),(R Z2434 u107 107),Z3291⟩,⟨(R u7 Z700 7),(R u96 Z1519 96),(R u115 Z2678 115),Z3517⟩,⟨(R u115 Z931 115),Z1851,Z2791,Z3830⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4006,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1207 96),Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,(R u96 Z1419 96),Z2475,Z3307⟩,⟨Z746,(R u96 (R u91 Z1566 91) 96),Z2699,Z3602⟩,⟨Z1000,(R u70 Z1946 70),(R (R Z2829 u39 39) u51 51),Z3866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1277,Z2353,Z3178⟩,⟨⟨Z613,Z4161,Z613,Z613⟩,Z1457,(R (R Z2563 u49 49) u58 58),Z3375⟩,⟨(R u65 Z832 65),(R u96 Z1619 96),(R Z2748 u125 125),Z3722⟩,⟨(R Z1051 u69 69),(R (R Z2034 u36 36) u39 39),(R u115 Z2850 115),Z3898⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4049,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1353 91),Z2392,Z3231⟩,⟨(R u70 Z661 70),Z1490,(R u115 Z2627 115),Z3441⟩,⟨Z878,(R u96 Z1637 96),Z2767,Z3780⟩,⟨(R u70 Z1100 70),(R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58),Z2894,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1120 7),Z2267,Z2904⟩,⟨⟨(R u42 Z434 42),Z4058,(R u42 Z434 42),(R u42 Z434 42)⟩,(R (R u91 Z1371 91) u123 123),Z2410,(R Z3236 u64 64)⟩,⟨(R u70 Z673 70),(R Z1505 u32 32),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3472⟩,⟨Z889,(R (R Z1743 u97 97) u106 106),Z2778,Z3805⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,Z1163,Z2307,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u91 Z506 91),(R Z4106 u36 36),(R u91 Z506 91),(R u91 Z506 91)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2460 u44 44) u64 64),Z3296⟩,⟨(R u71 Z717 71),Z1526,(R u115 Z2683 115),Z3563⟩,⟨(R u115 (R u91 Z942 91) 115),(R (R Z1900 u69 69) u97 97),Z2797,Z3837⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4011,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1249 121),(R u42 Z2335 42),(R u57 Z3106 57)⟩,⟨⟨Z577,Z4144,Z577,Z577⟩,Z1430,Z2485,Z3320⟩,⟨(R u96 Z768 96),(R u91 Z1572 91),(R (R Z2723 u37 37) u49 49),Z3690⟩,⟨(R (R Z1025 u5 5) u17 17),Z1952,(R u115 Z2837 115),Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4032,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1293 u58 58),Z2365,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,Z1468,Z2579,Z3384⟩,⟨Z845,(R u96 Z1624 96),Z2754,Z3743⟩,⟨(R u6 Z1071 6),Z2045,Z2865,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3966,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R (R Z2271 u106 106) u107 107),Z2909⟩,⟨⟨Z448,Z4062,Z448,Z448⟩,Z1375,Z2418,Z3247⟩,⟨(R u70 Z679 70),(R u96 Z1511 96),Z2660,Z3500⟩,⟨Z896,Z1837,Z2783,Z3823⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3997,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1187 u32 32),Z2315,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z528,(R Z4111 u36 36),Z528,Z528⟩,(R u96 Z1412 96),Z2464,(R u96 Z3300 96)⟩,⟨(R u71 Z726 71),Z1550,Z2687,Z3569⟩,⟨Z973,(R u6 Z1921 6),Z2803,Z3858⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4015,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u42 Z2340 42),(R u57 Z3116 57)⟩,⟨⟨Z590,Z4149,Z590,Z590⟩,Z1440,(R u121 Z2519 121),Z3335⟩,⟨(R u96 Z781 96),(R u91 Z1578 91),Z2732,Z3710⟩,⟨Z1035,(R u71 Z1999 71),Z2841,Z3880⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4040,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,(R Z2380 u106 106),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R Z2588 u122 122),Z3390⟩,⟨Z863,(R u96 Z1629 96),Z2759,Z3760⟩,⟨(R u70 Z1086 70),Z2054,Z2882,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3976,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),Z2276,(R u57 Z2922 57)⟩,⟨⟨(R Z469 u106 106),Z4083,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1395,(R Z2430 u107 107),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1516,(R u115 Z2675 115),Z3512⟩,⟨(R u91 Z926 91),(R Z1848 u99 99),Z2787,Z3827⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4001,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1198 96),(R Z2326 u125 125),Z3095⟩,⟨⟨(R Z553 u44 44),Z4135,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1416,Z2471,Z3304⟩,⟨(R u71 Z732 71),(R u96 Z1563 96),Z2691,Z3591⟩,⟨Z990,(R u70 Z1940 70),Z2808,Z3862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,Z2345,(R u57 Z3123 57)⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,Z1453,(R u121 Z2532 121),Z3353⟩,⟨(R u65 Z824 65),(R u96 Z1616 96),Z2742,Z3716⟩,⟨Z1043,Z2011,Z2846,Z3884⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4045,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1319 u122 122),Z2385,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z650 6),Z1486,(R Z2593 u122 122),Z3427⟩,⟨Z873,(R u96 Z1634 96),Z2764,Z3775⟩,⟨(R u70 Z1095 70),Z2062,Z2887,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3981,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R u71 Z1152 71),(R Z2300 u37 37),(R u121 Z2943 121)⟩,⟨⟨Z474,Z4088,Z474,Z474⟩,(R u91 Z1404 91),Z2435,Z3292⟩,⟨(R u7 Z701 7),(R u96 Z1520 96),(R u115 Z2679 115),Z3519⟩,⟨(R u115 (R u91 Z933 91) 115),Z1880,Z2792,Z3831⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4007,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R u42 Z2330 42),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z569,Z4139,Z569,Z569⟩,(R u96 Z1420 96),Z2476,(R u96 Z3308 96)⟩,⟨Z752,(R u96 (R u91 Z1567 91) 96),Z2700,Z3610⟩,⟨Z1001,(R u70 Z1947 70),(R u115 Z2833 115),Z3868⟩⟩,⟨⟨⟨Z315,Z4028,Z315,Z315⟩,Z1281,Z2357,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,Z1459,(R (R Z2564 u34 34) u49 49),Z3376⟩,⟨(R u65 Z834 65),(R u96 Z1620 96),(R Z2750 u125 125),Z3733⟩,⟨(R Z1053 u69 69),Z2038,Z2856,Z3901⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4051 u36 36),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1356 91),(R u43 Z2394 43),(R Z3232 u64 64)⟩,⟨(R u70 Z664 70),Z1491,(R u115 Z2633 115),Z3443⟩,⟨Z880,(R u96 Z1638 96),Z2768,Z3782⟩,⟨(R u70 Z1102 70),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z2895,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3956 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1124 7),Z2268,Z2906⟩,⟨⟨(R u42 Z437 42),Z4059,(R u42 Z437 42),(R u42 Z437 42)⟩,(R (R u91 Z1372 91) u123 123),Z2411,Z3237⟩,⟨(R u70 Z674 70),(R u96 Z1508 96),(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3489⟩,⟨Z892,(R (R Z1744 u97 97) u106 106),Z2780,Z3806⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1170,Z2309,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u91 Z512 91),(R Z4108 u36 36),(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1409 91),(R (R Z2461 u44 44) u64 64),(R u96 Z3297 96)⟩,⟨(R u71 Z720 71),Z1532,Z2684,Z3564⟩,⟨Z951,(R (R Z1901 u69 69) u97 97),Z2800,Z3839⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z4012,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u121 Z1251 121),(R u42 Z2336 42),(R u57 Z3110 57)⟩,⟨⟨Z578,Z4145,Z578,Z578⟩,Z1431,Z2486,Z3328⟩,⟨(R u96 Z771 96),(R u91 Z1573 91),(R (R Z2726 u37 37) u49 49),Z3696⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z1988 71),(R u115 Z2838 115),Z3877⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4034,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1294 u58 58),Z2369,Z3198⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,Z2580,Z3385⟩,⟨Z856,(R u96 Z1626 96),Z2755,Z3756⟩,⟨(R u6 Z1074 6),Z2048,Z2869,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3970,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1130 7),(R (R Z2272 u106 106) u107 107),Z2910⟩,⟨⟨Z450,(R Z4078 u36 36),Z450,Z450⟩,Z1389,Z2422,Z3257⟩,⟨Z682,Z1512,Z2662,Z3501⟩,⟨Z897,Z1839,Z2784,Z3824⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3998,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u96 Z1191 96),Z2320,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z530,(R Z4112 u36 36),Z530,Z530⟩,(R u96 Z1413 96),Z2465,Z3301⟩,⟨(R u71 Z727 71),(R (R Z1555 u27 27) u32 32),Z2688,Z3570⟩,⟨Z974,(R u6 Z1925 6),Z2804,Z3859⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4016,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u42 Z2341 42),(R u57 Z3117 57)⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,Z1449,(R u121 Z2523 121),Z3337⟩,⟨(R u96 Z784 96),(R u91 Z1579 91),Z2733,Z3712⟩,⟨Z1037,(R u71 Z2000 71),(R u115 Z2843 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4041,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1316,(R Z2381 u106 106),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z642 6),(R Z1479 u125 125),(R Z2589 u122 122),Z3413⟩,⟨(R (R Z866 u2 2) u17 17),(R u96 Z1630 96),Z2760,Z3761⟩,⟨(R u70 Z1089 70),Z2059,(R Z2883 u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3978,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),Z2280,(R u57 Z2925 57)⟩,⟨⟨(R Z471 u106 106),Z4085,(R Z471 u106 106),(R Z471 u106 106)⟩,(R (R Z1396 u27 27) u32 32),(R Z2431 u107 107),(R Z3261 u125 125)⟩,⟨(R u7 Z695 7),Z1517,(R u115 Z2676 115),Z3514⟩,⟨(R u115 Z928 115),(R Z1849 u99 99),Z2788,Z3828⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4002,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 Z1200 96),(R Z2327 u125 125),Z3097⟩,⟨⟨Z554,Z4136,Z554,Z554⟩,Z1417,Z2473,(R u96 Z3305 96)⟩,⟨Z735,(R u96 Z1564 96),Z2692,Z3593⟩,⟨Z998,(R u70 Z1941 70),Z2815,Z3863⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4024,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1272,(R u42 Z2346 42),(R u57 Z3124 57)⟩,⟨⟨Z610,Z4159,Z610,Z610⟩,Z1454,Z2541,Z3372⟩,⟨(R u65 Z828 65),(R u96 Z1617 96),Z2745,Z3718⟩,⟨Z1045,Z2025,Z2847,Z3885⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1320 u122 122),(R u43 Z2388 43),(R Z3210 u122 122)⟩,⟨(R u6 Z651 6),Z1487,(R u115 Z2621 115),Z3434⟩,⟨Z875,(R u96 Z1635 96),Z2765,Z3776⟩,⟨(R u70 Z1097 70),(R u121 Z2109 121),Z2888,Z3936⟩⟩⟩,⟨⟨⟨⟨Z187,Z3982,Z187,Z187⟩,(R u71 Z1153 71),(R (R Z2302 u37 37) u41 41),(R u121 Z2944 121)⟩,⟨⟨(R u43 Z481 43),Z4089,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u91 Z1405 91),Z2437,Z3293⟩,⟨(R u7 Z703 7),(R u96 Z1522 96),(R u115 Z2680 115),Z3524⟩,⟨(R u91 Z935 91),Z1881,Z2793,Z3832⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4008,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,Z2332,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,Z1421,Z2482,(R u96 Z3309 96)⟩,⟨(R Z760 u32 32),(R u96 Z1569 96),Z2704,Z3613⟩,⟨Z1002,(R u70 Z1949 70),Z2834,Z3873⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4029,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1283,Z2358,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1460,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3378⟩,⟨(R u65 Z835 65),(R u96 Z1621 96),(R Z2751 u125 125),Z3735⟩,⟨(R Z1054 u69 69),Z2039,Z2859,Z3902⟩⟩,⟨⟨⟨Z417,Z4054,Z417,Z417⟩,(R u91 Z1360 91),(R u43 Z2395 43),(R Z3233 u64 64)⟩,⟨(R u70 Z667 70),Z1499,(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3446⟩,⟨Z882,(R u96 Z1639 96),Z2770,Z3783⟩,⟨(R u70 Z1103 70),(R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58),Z2898,Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476516 ok2476516)
