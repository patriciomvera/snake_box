import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114833137) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 16107217008) (lf 29140078338083) (lf 29140078338083)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 2064401) (lf 129204361715875) (lf 129204361715875)) (lf 58829040083011) (lf 107598678058756990325784612)) (node (node (lf 84023517546408279781031942) (lf 3424579) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 14564368537) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3326245) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 16912678936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 13208364209916567371846)) (node (node (lf 84626873552489231146975240) (lf 3293515) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101167217803412) (lf 139652607492186) (lf 101167217803412) (lf 101167217803412)) (lf 1794263) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 3408241) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 12765696389844702937114) (lf 13577312605488510992464))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 2031623) (lf 127005875364007) (lf 127005875364007)) (lf 12027736546106338197510) (lf 12986944728738600517712)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (lf 7315628109) (lf 197919610052708)) (node (node (lf 32437539397651) (lf 3408215) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465954168998) (lf 16644882534) (lf 104465954168998) (lf 104465954168998)) (lf 14564368533) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341871) (lf 53332555767837) (lf 1666398940121808946))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 14362001425) (lf 1400875) (lf 1400875)) (lf 15637995657) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3211577) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 1908965)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 1008894837687255184) (lf 12214255621) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1144019321196232862) (lf 9298167940976811344028) (lf 16980484285)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980582641) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 2064517) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 11880144576919061954627) (lf 105784551419033653416149022)) (node (node (lf 927837191354318982) (lf 3522845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 98966247473176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 118209782161559) (lf 3195205) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661834773) (lf 128657222615126) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192781) (lf 130857723322570)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (lf 103366643761306) (lf 136904298930329) (lf 9372026984762366017710))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 14362402902) (lf 56628540203047) (lf 56628540203047)) (lf 15369543875) (lf 9371954918371161129118)) (node (node (lf 3422773267) (lf 3260711) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (lf 1053962173263995074) (lf 131407277777095)) (node (node (lf 84628054252200188107210760) (lf 3178833) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (lf 1794195) (lf 132507057873101)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 139100905971869) (lf 121510733373595) (lf 13577312604388730732592))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 15637733541) (lf 17046683655) (lf 15637733541) (lf 15637733541)) (lf 15503843527) (lf 12986944727638820388896)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 125356540198966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738507) (lf 15638257893)) (node (node (lf 50031738740763) (lf 3539287) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 16644915306) (lf 104465886920854) (lf 104465886920854)) (lf 121510330671253) (lf 1957999)) (node (node (lf 6509830175) (lf 3473791) (lf 6509830175) (lf 6509830175)) (lf 69823216672799) (lf 139103322218715) (lf 16712016089))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 15033171985) (lf 58827831877675) (lf 58827831877675)) (lf 14564237449) (lf 7181459523)) (node (node (lf 17044108140563) (lf 3473723) (lf 17044108140563) (lf 17044108140563)) (node (lf 16174686383) (lf 16912957498) (lf 16174686383) (lf 16174686383)) (lf 7449731147) (lf 2040041)) (node (node (lf 981886983818403986) (lf 3539297) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622809) (lf 48934106603545) (lf 69826438291503)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 4228325409) (lf 53332690034775) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 139654890193120) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 1105937) (lf 15369281699) (lf 15369281699)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 12175328519692063703115) (lf 129757943210148)) (node (node (lf 6715326495144419672198) (lf 3162439) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101206735) (lf 1941613)) (node (node (lf 14832607389) (lf 3506539) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 51133398212635) (lf 1974385))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 15033491552) (lf 12282290339) (lf 12282290339)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 1220755) (lf 3244331) (lf 1220755) (lf 1220755)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947558) (lf 126459138850916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 51133264076821) (lf 130307900350637)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 999920078253801626) (lf 16175177961))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 12416491657) (lf 12080021521) (lf 12416491657) (lf 12416491657)) (lf 127008023109831) (lf 15101321377)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 16644489270) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 16712016103)) (node (node (lf 10404369013426501156891) (lf 3440987) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825655833) (lf 16913399920) (lf 3825655833) (lf 3825655833)) (lf 52232775720983) (lf 62129856929839)) (node (node (lf 6509830169) (lf 1089543) (lf 6509830169) (lf 6509830169)) (lf 140200551866551) (lf 139103053766813) (lf 8523833451))) (node (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 15435874321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044953874766020804) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 123159530176596) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 15101272279) (lf 132507192090831)) (node (node (lf 3422904355) (lf 14630821978) (lf 3422904355) (lf 3422904355)) (lf 1441185969646010416) (lf 53332690001999) (lf 1720444884831944766)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 12080021511) (lf 15369347237) (lf 15369347237)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 1892455)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 128657491050586) (lf 103916265447589) (lf 103916265447589)) (lf 1761493) (lf 59930565189709)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 12765570287955624935450) (lf 62129856716849))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 15436144742) (lf 15503646887) (lf 15503646887)) (lf 56630151012419) (lf 53332555800657)) (node (node (lf 1220629) (lf 3440941) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 16644472884) (lf 3288719403) (lf 3288719403)) (lf 6241787981) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 3473749) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579116744491030) (lf 16913301604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12544200349672429617172) (lf 132507057823949)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 53332555816989) (lf 958515))) (node (node (node (lf 1286289) (lf 3424531) (lf 1286289) (lf 1286289)) (node (lf 1044931881714614408) (lf 12482723857) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 15637995717) (lf 8302034753247350751392)) (node (node (lf 99516339658901) (lf 3424567) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 117660227125306) (lf 12819226791) (lf 12819226791)) (lf 8707854109071898132676) (lf 16175145189)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974297) (lf 17047715966) (lf 101717107974297) (lf 101717107974297)) (lf 1540279456911376406) (lf 69826572574799)) (node (node (lf 123705863938201) (lf 10200743941) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833759) (lf 139103053717709) (lf 8255266875))) (node (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 16107044881) (lf 102815948431523) (lf 102815948431523)) (lf 1044953874766020744) (lf 59930162274341)) (node (node (lf 47832446984211) (lf 3473729) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 131955623329876) (lf 3691405331) (lf 3691405331)) (lf 13893198023) (lf 109411845445267746617638954)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550600218) (lf 136903762043033) (lf 140203773485287)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 69825498701855) (lf 17114718399))))) (node (node (node (node (node (lf 286739) (lf 17114833121) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 2031621) (lf 55528357404707) (lf 55528357404707)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 1433759) (lf 3391773) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 2064529) (lf 129205167055019) (lf 129205167055019)) (lf 58829979623499) (lf 107598678076771388835266596)) (node (node (lf 100615582834835) (lf 3457347) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3211625) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 136903762026649) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 30239724199971) (lf 14227767303) (lf 30239724199971) (lf 30239724199971)) (lf 11953940561512599404548) (lf 9371954918371161194702)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 84628054144109948558278664) (lf 3342667) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103366241058964) (lf 125359358771296) (lf 103366241058964) (lf 103366241058964)) (lf 1761475) (lf 13429734148748914294828)) (node (node (lf 6375596059) (lf 3441009) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 122610379350219) (lf 13577312605488510992432))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 2031751) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893165251) (lf 12986944728738600517664)) (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (lf 100344827939109294114947140) (lf 132506789404901)) (node (node (lf 50029725442067) (lf 3424599) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465954168982) (lf 16913317990) (lf 104465954168982) (lf 104465954168982)) (lf 14832804037) (lf 8855504637150434525356)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 8523341855) (lf 12839366271999406604316) (lf 7852564565))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 32438747504683) (lf 14362484822) (lf 32438747504683) (lf 32438747504683)) (lf 15638077637) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 128655343566906) (lf 7583703087) (lf 7583703087)) (lf 7449747535) (lf 16712081641)) (node (node (lf 120409073868947) (lf 3473761) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 999917878962077846) (lf 69826438324303)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 1144019320927797406) (lf 9298154428528259072156) (lf 16980353213)))) (node (node (node (node (lf 1204357) (lf 16980582625) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 17046683653) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 1187857) (lf 3408159) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 100065759117336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (lf 12396644407632502292496) (lf 130857723322538)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (lf 104466155389082) (lf 16711884953) (lf 8855513644349823500462))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 10846928735012479320070) (lf 14630469639) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14295867589) (lf 9371954918370892693662)) (node (node (lf 10109040946669330530323) (lf 3309863) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11879686309) (lf 117659824472116) (lf 11879686309) (lf 11879686309)) (lf 1053962173398212802) (lf 131407277777063)) (node (node (lf 84628054252200188107194376) (lf 3211601) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772796951) (lf 16644833376) (lf 31339772796951) (lf 31339772796951)) (lf 981902380739608722) (lf 132507057873069)) (node (node (lf 86441664369572614550798358) (lf 3391859) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 851282596235411612) (lf 14967070923) (lf 16175194349))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 12416508041) (lf 17046757502) (lf 12416508041) (lf 12416508041)) (lf 15503909063) (lf 15101321437)) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3211609) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 16913350762) (lf 1515577) (lf 1515577)) (lf 990910679573102740) (lf 62129856929895)) (node (node (lf 2214830105) (lf 3506559) (lf 2214830105) (lf 2214830105)) (lf 96114251522628260181950494) (lf 123709890977949) (lf 16712016057))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 58827026554915) (lf 15033573472) (lf 58827026554915) (lf 58827026554915)) (lf 15637979273) (lf 7181459491)) (node (node (lf 30238247673875) (lf 3522875) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961229026328720) (lf 139650460008506) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989319) (lf 1925227)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (lf 1116994424628740248) (lf 53332287348761) (lf 110621361574202983892762670)) (node (node (lf 2886000675) (lf 14362001413) (lf 2886000675) (lf 2886000675)) (lf 4228259873) (lf 53332690034767) (lf 69827243532351)))) (node (node (node (node (lf 1335431) (lf 139654890127584) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 1187975) (lf 99517413499043) (lf 99517413499043)) (lf 1630403) (lf 123710025162959)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 7895918115861830975622) (lf 3211591) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 123159932829786) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 15101206733) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 3539307) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 52232909840411) (lf 62129856946257))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 15301640199) (lf 15503515811) (lf 15503515811)) (lf 8412670172895966150788) (lf 53332690018385)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 6241755211) (lf 127558852591782)) (node (node (lf 7969714099905612644488) (lf 3375445) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835947542) (lf 128658162139236) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 51132995510293) (lf 139104127639757)) (node (node (lf 14966595743) (lf 3539315) (lf 14966595743) (lf 14966595743)) (lf 4228341815) (lf 1810525) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 15637880997) (lf 12080783412) (lf 15637880997) (lf 15637880997)) (lf 8486466157489704943750) (lf 15101305049)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 16912924726) (lf 11745452199) (lf 11745452199)) (lf 14832738501) (lf 16712016103)) (node (node (lf 10404369013426501148690) (lf 3490139) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639449) (lf 139654083887216) (lf 3825639449) (lf 3825639449)) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 87046200935750735069642768) (lf 1187845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 139103322218709) (lf 8523833435))) (node (node (node (lf 647215) (lf 3424537) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 15436226662) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 972891882010476680) (lf 59930162520101)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 61030076801099)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (lf 94902964506261946789871642) (lf 136904298930391) (lf 132507192090799)) (node (node (lf 6644129827) (lf 15033171973) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 69825498701911) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 12080701492) (lf 15369412773) (lf 15369412773)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 1712273) (lf 3195173) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 57731273482311)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 131956025983066) (lf 103915996881045) (lf 103915996881045)) (lf 1794261) (lf 59930565189677)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 11658617006051033448476) (lf 12765696389844770185242) (lf 62129722695761))) (node (node (node (lf 1122439) (lf 3293449) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 15704342535) (lf 100617059360931) (lf 100617059360931)) (lf 56630687883331) (lf 53332555800609)) (node (node (lf 29138736029715) (lf 3522861) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 16912908340) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 7969822190145161560200) (lf 3490133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (lf 12544308438262711230484) (lf 139104396091597)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 4228309039) (lf 51133398294605) (lf 1007715))) (node (node (node (lf 1417361) (lf 3490067) (lf 1417361) (lf 1417361)) (node (lf 1044936279761125512) (lf 12483436602) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 13356277897) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3473719) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 16175145189)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 12617996333166656798742) (lf 69826572574767)) (node (node (lf 725166411895472272) (lf 10201636888) (lf 725166411895472272) (lf 725166411895472272)) (lf 860289795624386718) (lf 139103053717661) (lf 8255135803))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 16107315312) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766004360) (lf 107598678076773038304280644)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 16644735060) (lf 3959840803) (lf 3959840803)) (lf 16040714443) (lf 109412288176133265261412394)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 94905178124557991190806554) (lf 15101272277) (lf 131407411994831)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 52232909938767) (lf 17114587327))))) (node (node (node (node (node (lf 548883) (lf 17114800369) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 2031749) (lf 55528894275619) (lf 55528894275619)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 17046683665) (lf 129205167022243) (lf 129205167022243)) (lf 50033081278531) (lf 107598678076773038304034852)) (node (node (lf 100615985504407) (lf 3490115) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579221) (lf 125358687682646) (lf 31339638579221) (lf 31339638579221)) (lf 1712209) (lf 130307900137643)) (node (node (lf 14832345243) (lf 3309929) (lf 14832345243) (lf 14832345243)) (lf 104466222637226) (lf 16711950553) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (lf 13758931139) (lf 8265145767599913156766)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 84628054252200188107210772) (lf 3391821) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 1761427) (lf 132507057873125)) (node (node (lf 4228112407) (lf 3457393) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 14832853195) (lf 13577312605488510795824))) (node (node (node (lf 1188959098322862084) (lf 3260685) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 2064391) (lf 11879637157) (lf 11879637157)) (lf 15503777987) (lf 12986944728738600452128)) (node (node (lf 46731190542357) (lf 3227955) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 50031738724379) (lf 3473751) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 139653412798566) (lf 101167352037526) (lf 101167352037526)) (lf 14832803989) (lf 9298240007368015970476)) (node (node (lf 2214846489) (lf 3408255) (lf 2214846489) (lf 2214846489)) (lf 69823216705591) (lf 12839352759550854397980) (lf 7852564533))) (node (node (node (lf 1679517) (lf 3326229) (lf 1679517) (lf 1679517)) (node (lf 58827026571307) (lf 14630469649) (lf 58827026571307) (lf 58827026571307)) (lf 14027366537) (lf 6913024067)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703085) (lf 131953878499386) (lf 7583703085) (lf 7583703085)) (lf 5302214727) (lf 16712081641)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 1777753) (lf 69826438324271)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 9298167940976408625308) (lf 139104127525053)))) (node (node (node (node (lf 1335429) (lf 16980517089) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 17046741118) (lf 11611185315) (lf 11611185315)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 139273) (lf 3490079) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 3293509) (lf 118209782145171) (lf 118209782145171)) (node (lf 93089501971846011145191444) (lf 16644751446) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12396716465226540220432) (lf 129758144315562)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 9150593986187843240088) (lf 9372026984762365821102))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 14630838362) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15369609413) (lf 1843297)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 131407143297191)) (node (node (lf 84122774184073) (lf 3244369) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 16913268832) (lf 31339772698647) (lf 31339772698647)) (lf 1744981) (lf 139104127639781)) (node (node (lf 10805829787) (lf 3424627) (lf 10805829787) (lf 10805829787)) (lf 1135011022429847708) (lf 14967070875) (lf 16175194345))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 15637880999) (lf 10200743953) (lf 15637880999) (lf 15637880999)) (lf 127007486173379) (lf 15101321433)) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 16175145191)) (node (node (lf 10404224882845128286226) (lf 3359067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655861) (lf 139653681234026) (lf 3825655861) (lf 3825655861)) (lf 1761367) (lf 69826572574827)) (node (node (lf 53328528777241) (lf 3539327) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 139103053766869) (lf 16711884985))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 15301640209) (lf 58827831894059) (lf 58827831894059)) (lf 14564335753) (lf 1876069)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 53332287332377) (lf 132507192090855)) (node (node (lf 3422871587) (lf 14362386518) (lf 3422871587) (lf 3422871587)) (lf 4094107681) (lf 69825498701915) (lf 1720444884832075870)))) (node (node (node (node (lf 1597575) (lf 139654621692128) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 1663171) (lf 123710025162911)) (node (node (lf 1187977) (lf 3391779) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 129757741613220)) (node (node (lf 7896026202252887867526) (lf 3227975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025196665124454420) (lf 125358956118106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16174948557) (lf 62129722712141)) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 67626341195803) (lf 62129856946225))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 15301927012) (lf 12282355879) (lf 12282355879)) (lf 1630279) (lf 53332690018337)) (node (node (lf 1237139) (lf 3309867) (lf 1237139) (lf 1237139)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437233557518980268054) (lf 131956697071716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 64327672045589) (lf 139104127639725)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 53332555817045) (lf 1007733))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 828759099600830600) (lf 12214255633) (lf 828759099600830600) (lf 828759099600830600)) (lf 14027382981) (lf 15101304993)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 15906480325) (lf 1908967)) (node (node (lf 102815008792731) (lf 3539291) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405154423445291032) (lf 2064632) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1540282755513507910) (lf 62129856897103)) (node (node (lf 123705863954589) (lf 1089553) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 139103322218701) (lf 8523833403))) (node (node (node (lf 9961593105864873607174) (lf 3473689) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 15704342545) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1044949476048404616) (lf 55531981545509)) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (lf 14966989007) (lf 109412288176133265261609034)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 94905178124558541550665770) (lf 16711885015) (lf 132507192058063)) (node (node (lf 87650737709102135901454371) (lf 15033475168) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 53332690001951) (lf 14093884496544365527102)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 57731273252903)) (node (node (lf 31337759301653) (lf 3244363) (lf 31337759301653) (lf 31337759301653)) (node (lf 103366442524836) (lf 16644784218) (lf 103366442524836) (lf 103366442524836)) (lf 1745091) (lf 62129722662989)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 104576584825608357357895706) (lf 62129722499121))) (node (node (node (lf 1237127) (lf 3326217) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 46730922074131) (lf 3408175) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (lf 6241755205) (lf 197919140266084)) (node (node (lf 1269787) (lf 3539285) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 128658296356966) (lf 105015777091735) (lf 105015777091735)) (lf 12544308436063486509076) (lf 139104396091565)) (node (node (lf 14966579351) (lf 3277179) (lf 14966579351) (lf 14966579351)) (lf 4228309023) (lf 51133398294557) (lf 1007667))) (node (node (node (lf 1679505) (lf 3522835) (lf 1679505) (lf 1679505)) (node (lf 1044936280432230536) (lf 14227767313) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 14027382921) (lf 7181475939)) (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 12416639129) (lf 1540282755446259734) (lf 69826438324327)) (node (node (lf 1008894837821505680) (lf 12080021509) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1144019321196298414) (lf 9298167940976811344076) (lf 13946306040904549089338))) (node (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 2031633) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 107598678076773038304280612)) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 16913170516) (lf 3959840787) (lf 3959840787)) (lf 14966972615) (lf 109412288167125515646877738)) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 136904298930389) (lf 131407411994799)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 69825364451415) (lf 140203706269886))))) (node (node (node (node (node (lf 548899) (lf 17114800353) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 2064389) (lf 55528894341157) (lf 55528894341157)) (lf 6644392003) (lf 69825364418591)) (node (node (lf 1695919) (lf 3490077) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 17046839422) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829174300739) (lf 130307766132933)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 10805813397) (lf 3342697) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 15101272217) (lf 9372026984762366017742))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 14295802051) (lf 9371954918371161194654)) (node (node (lf 3422740499) (lf 3227943) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 84628054252196339615170568) (lf 3440973) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 128657893703776) (lf 1499191) (lf 1499191)) (lf 1794243) (lf 139104396091627)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 14832853147) (lf 13577312605488242360368))) (node (node (node (lf 1253513) (lf 3293453) (lf 1253513) (lf 1253513)) (node (lf 12416508069) (lf 2064519) (lf 12416508069) (lf 12416508069)) (lf 14430101703) (lf 12986944728738332016672)) (node (node (lf 46732801155093) (lf 3277107) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 15638257893)) (node (node (lf 50029859659795) (lf 3490135) (lf 50029859659795) (lf 50029859659795)) (node (lf 855785096552431766) (lf 131957099724906) (lf 855785096552431766) (lf 855785096552431766)) (lf 14295802005) (lf 9298240007367613317292)) (node (node (lf 53328528793625) (lf 3441023) (lf 53328528793625) (lf 53328528793625)) (lf 69823216672815) (lf 123709890977997) (lf 7852433461))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 14630920282) (lf 32438613270563) (lf 32438613270563)) (lf 15638143173) (lf 6913024035)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 16644522042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6375989323) (lf 1974505)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 53332287348821) (lf 69826438291535)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 1826911) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 16712081633) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 1187847) (lf 12148056227) (lf 12148056227)) (lf 1614019) (lf 140202833862875)) (node (node (lf 270353) (lf 3522847) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 116558433779736) (lf 3288703019) (lf 3288703019)) (lf 12175328513094859710530) (lf 129757943210180)) (node (node (lf 118209782210711) (lf 3342661) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337380) (lf 16913186902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14027448525) (lf 130857655943338)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 1794139) (lf 9372026984762097385646))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 15033171975) (lf 11745419427) (lf 11745419427)) (lf 15369674949) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 5436448843) (lf 130857454854342)) (node (node (lf 101715094462613) (lf 3293521) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (lf 51133264076869) (lf 130307900350669)) (node (node (lf 10805829783) (lf 3473779) (lf 10805829783) (lf 10805829783)) (lf 1135011022027194524) (lf 14698504347) (lf 16175194289))) (node (node (node (lf 368645) (lf 3244303) (lf 368645) (lf 368645)) (node (lf 15637815461) (lf 10201735192) (lf 15637815461) (lf 15637815461)) (lf 127008023044291) (lf 15101321425)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (lf 14832771277) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 3391835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813337) (lf 16644964464) (lf 31339772813337) (lf 31339772813337)) (lf 52232775721031) (lf 62129856929871)) (node (node (lf 6509830173) (lf 1105925) (lf 6509830173) (lf 6509830173)) (lf 105015911309471) (lf 139103053766861) (lf 136904768684216))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 15302008932) (lf 58827831861283) (lf 58827831861283)) (lf 15638077577) (lf 57731139264581)) (node (node (lf 30238650343447) (lf 3309887) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 67627280850987)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 1549291054346960920) (lf 140203907735787)) (node (node (lf 6644097059) (lf 14630469637) (lf 6644097059) (lf 6644097059)) (lf 4094042145) (lf 53332690034719) (lf 1720444884832075838)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 10201653272) (lf 12148121765) (lf 12148121765)) (lf 1613893) (lf 140202699612375)) (node (node (lf 1319057) (lf 3522851) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 7896026205551422750854) (lf 3342663) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025198314593222676) (lf 126458467762266) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8855446076609906966672) (lf 62129722712109)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 12765696389844770185290) (lf 62129856913457))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 15435874311) (lf 15503581351) (lf 15503581351)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 1269907) (lf 3391789) (lf 1269907) (lf 1269907)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 130857387475110)) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835849238) (lf 16644866148) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12544308438262711230532) (lf 139104396091621)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 53332555817037) (lf 958563))) (node (node (node (lf 9887797121271134814212) (lf 3391763) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432230564) (lf 12215001142) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14564253893) (lf 15101206689)) (node (node (lf 117110136283283) (lf 3408183) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 17047683198) (lf 12416639157) (lf 12416639157)) (lf 1540282755513507862) (lf 62129856897071)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 139103322218653) (lf 8255266907))) (node (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 15704662122) (lf 129204361732267) (lf 129204361732267)) (lf 1044953874094915720) (lf 57731139018789)) (node (node (lf 47830836371475) (lf 3440961) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691405347) (lf 128657088397396) (lf 3691405347) (lf 3691405347)) (lf 16040730831) (lf 109412288176133265261609002)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665754) (lf 14564384921) (lf 132507192058031)) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 69825498701903) (lf 17114718431)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 12214919222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3309861) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16644243480) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 61029808136231)) (node (node (lf 31338296188951) (lf 3260747) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442524820) (lf 16913219674) (lf 103366442524820) (lf 103366442524820)) (lf 1745043) (lf 62129722662957)) (node (node (lf 2080595991) (lf 3375473) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 12765696388745191309338) (lf 62129454063665))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 16107233392) (lf 127005875298467) (lf 127005875298467)) (lf 12027664488512300269574) (lf 53332287299617)) (node (node (lf 46731190509587) (lf 3457327) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 7315497029) (lf 197919610052710)) (node (node (lf 50029859676187) (lf 3359063) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (lf 12544308438262509764628) (lf 139104127590605)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 8523341879) (lf 53332555767885) (lf 811059))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 1044936280432214152) (lf 14228267092) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 14564253833) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 16712016101)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (lf 16711622839) (lf 14564384919) (lf 61030076833871)) (node (node (lf 1008894837821472912) (lf 12080685108) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019321196298398) (lf 8265136760400524181660) (lf 16980484317))) (node (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 2031761) (lf 102816082649251) (lf 102816082649251)) (lf 50032947060803) (lf 107598382910851810972958756)) (node (node (lf 84023517438318590189256710) (lf 3391811) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 92484965266054652776169490) (lf 139652204838996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040714439) (lf 109412288176132714901618730)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 16711885013) (lf 140203773485263)) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 52232909938719) (lf 17114833145))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197438c841f0cf5235646a89c310dd321e21a8474990b1f841c24c838396030c0924c818012229440dc9bb10352106420807498ff0a6c14a83f898fb03cc19a4c7b85da0cca63cc6ff0dee12d42464c7783920ef41fb4c7586ca097a639c0c70a7931c61c783f298df08843514c6d8daa1aba41fc83f00ad2f66063853a96f72f6433d481990322dea635c0c7062131a6134826f0b36165c0a2814b0916120c5bc491993722462633c40d098e10ca632c65b0cba2d043b68b4898c708e412e4c618eee08f43584c5f8f22112c5ae4c5d8aea16145814c5b89a610ca62ccb050d762c1a5bfc5d116fd315e22486ae98ab152423d4c538fa630c2628c2310689313e11086b6989b17a43214c4b886a1ada624c3c5182d311e1df87ee988b08841a24c438fc21a42620c58b0f9d30fe2bc87ce987b160c1b48c3898771c443d24c398dba1f3a61bca03023e27642c58c29023e0da44ec4c358be630c61df87f0978b2ee42aa4bbf936e250a5decb830aa92d9e4e1893e92b70d9c3e748cb92ee25aa453c5791851047e08f8a0290ab1b6c348483384361b6c392869089c71384271482992b6209e03a882710a9047e45380e716ce03cc4f0811f0f7a1ed40128023004220cc4ee83530626232c4148871177920ce4e7801f17660d6c50387ff14161f543e989e513de0e8418e882b83ee2e12342c7f307ee1e64323411f81ce2d9c07989e11862229c08f8c35186e2fc45d98221069608e44fd8bbf07621a143db8a0710121ffc4ff8a0b0ea617cc60b89c1138e20cc415857f11e625744bd89e70c8e1a8c3e1879f13ee0fd41c68bc48d0b0ec450387ff1416305c4e088330afe24cc3424c3797ba30d61a989dc9863229c0738b6701e630c2619c5e90b3530c65df81d10042008c095886f106627044f08a070ffe282c2f987f117830ec45f94b6793d6039c5b38bc09817302c29c4935926a26fc4af4b67939e007c1a8835313c22d9c4ee4c238ece1fb25e0c9eb114e2f044f38c23177d30be1ad87ce9847009c011802103a204ac4388829126a14e42da8c22978314644f54bbd978204aa453c8a7177930b65e3896a98570d7c614c6e90f9d309e2b28bdc984b17dc3f94c238a4227ba5e1c027004a2f0a610c42f0d1d1cf639d873c983f1d4c60ec65b0d411a165f389e68cff19fc3db8684983708e43584c1987a20e1a60bc5f30fe1229e2b588a6982b112c3574c138fda30465e3895c981f30144384c0d85b20222605c9370c9220ac4b04b8d971a2702604c4350d41301e60288f489c7138c3f64c05937e232a4b6c9bf12d91cf639e806890ef259c43b4c038eba1a9a600c8d517ff270c4794bbd977a27aa43dc9b910f52ef65018a07101627cc2b68bbc97fb06fc1f14bfb8fe213bc3f7487d937621f25fcc55509da1fb25fbc7590fd92fd61d0838697e70d7c1a148a793e6229c5014bf186b60d0a5f7c74100d12fb636286ae97d70d7c5f4c23906892f9e01380230a792d9e5d9823116cd2f96225856297c71b143e74be196ea23225efc6e9179d2f763748bcc91a720c44694bdb86ae0d12417c82f12752f6629e897192e2269c49c4bd786262f5649d8bd392ce23425e8c9bf12692f3e2ba87ce979b0d943e74bcb905a233a5e4c21b04ad2f1e4e189c0978b086c18e4bc38cb61a025e0c1d1177f27cc453c80b140d0c5e4da88a6861b0c343dc831691c720cc4714bbd8a32279a5ddc43d0aaa13bc3504bb9928626dc4e34bb788961aca48ac9b5122917ee2fd843d0aa92ed62d9859697670d6c1a24ba388962e8a459c881133622ca4bbc9c312ed2ec632d867c975f0bb44e089c7106620ac46488f311b20c441f9811b06652eb615c827097430ffc258848d084624644dc890689ff13fc5d04bab8f0a13fc0444ba9850a1c3a5d3c65d0e261bda5d2c23317471b4c3594989938626225d0c2dd01112e7e32e86fe973b132c1548068973708840fe4b9986920d041b08112972f03ec07c8b72972b236c4bec9a712f92dce113822916db2db4004484d909a2c9c59687d116e52e4e05c853a97230f5431087fc905b20b44b84b8f81e60cca5c1cb8d127d21364fa8a31109a0a145c28b82971b20cc4994b778012081c5bb4b858a52149c00e4b7f8b9e01a2426cb85071228c45358b7f165e2e3c426870b13ea2e325c7cb7f165e2e141ea838a971b2cb45c5c3a516e12dfe5c28a6b13ea2cb45c58389165a0e945bf4b8b8e1a2dc41d28388970b29ac51889f5170a060c5c18161170e21345978b7f165a2dc43864b878e161c3c15a84cb00d12e165c2816317052e1659589f5146229ac1c281b7170a1c2c38784cb170e00745c5815b094201a404482b305b207f25c5cb130fa62e2659787ff16592e1e5358a310946127c58980890fa60f4c5974b85836e29ac51889f505ba02243bf84fb165e1c343e98b2d1626056c5b84b8396262e0659687d316e72dcc5974b7f94d627d43e98b2d16260e8c24d8068909b1e043bf80889083213440ec057103a21025bec74b0d452dee40b800896f300245bbc057102e26e441f4b75938623525b9c7ff16552dc639a873300d12dbe1e287ee96db01d440d89bb10992dae426807496d30d7409c4b678a46149400e4b6584661aca5b1c2390d652d86107832096bf086c3494b5d966e2d0435d8b4e96b72bec58685671655) (ReplayFast.packedGroup 6 0x3482633c02f18cd36a610782170511205e32d86650cce00241058817137222626d3c7bf05ee082433e4da585460baa6d1c1d106a60fca2f2c1910bca368603383ae9b3f12843bd87089b3b12842814d9b9822191a4c7c9a7131d3666225857108e1365e023813a9b2b0c3c466c9b71199262e4df898a9b2710b434b4d9183720e1a6c7c7290e5601a26c6c27d0709212e42580749b170aa41444d89858e0b141984d878bf21fc2423c05712b2211a6c2c5fd0aa9360e170825e934b26944d389629b030bb4079834f066a33242ad4d7f8cb62bca40dc81b001124364ac890c921726d44854d7d857a0aec1984d7b85060e126bcc38d03fe0c3a6bbc92b121326ec4844d758e262bda6b9c1f9043d35c602381309adf07ec1c24d6d8e9210d43574d6b99e21e8a6b4c0470b1604e26b3c0f3151d359611082569ac72ee465c4d618e921ff26afc2270cce1a8a6aec75d0fd9356e14283849ab310a43474d578cfa1e8c35181ff05c2088412a4d55885a1a3a5c3c38b070a060c5c34911937224426a9c65b0ea61a8a6a8c2390681353e17a83c506ed353611f834897ff0194031874287bf112435943dd87be020c1ee493f86a2074465c83f317fe24fa6a5c6070fe132ee1c28389079e32ea6a4c3cf09fd351e2ed85d900d135162ea85d700d1350e129825108f535062f8864709be155269fc06500ce0eaa69ec1bf07c134ee2b385369a730c8418e818d01c534de17a8d3587660cc24d5c9ab0f8134ce1088690981b00fc6064d318dae1a5a697c2ef05da2afa696c7c70f8a2bca695ca43011134a62d88415094d348e32d865d1679212e4dc884a9a4310342534d198afe2c72672c6a1119619ea663c7c1198e1552671c07501fa21444cd886c99530bbc18749c18a6e25c4340493781ce1562415c3d106911f966548a7b0fca29cc41589371a42178c54185cd0b9229ac5378a5f138233163ff8a8693831aec32d8567013602542f987531a3a10d468c482b926e34843f2854d01360254509807b105524de54187ff126d250e38f867c926f16cc69087e51506178c2e48a6b0b9a297c6548cc50ace01e403d8a870f1e17cc3f187df0f92338c4e389c11a5226dc4e18417126e250c4ae85390b16155c321811b149d338e3f28a73195229ec3a985e3150617245358d210be6338c2d48708998b29ec2b38a7314ee1d2c3ff8a870fa217cc3f689c113862574321858b19c9330e1768b8e9733026c04a8cc2970b1aec33d482b8dba11ec23c842908a51f9654187ff1a46178c54189d714262e142d285a70fca296c41585cd00ba149c2198529198a29ac6908a5f0ace1b442a68077150e17cc3ea8d2918921fc452b83b1047e2e62694c09b012a271c4db8943190f321c2aa47e5850a1c343f28388905720ac66286d11a46178c02c89d7142601746868a5f0bca1f1c3968a530d2208545c2482b9a461b446628a6b0bc634844eb8a130b662a0c2e6872d14be1a3c3488567082e14dc49989c3127e34a43bc8a870be6155421a882b0d6534a641586b09a1b15fc6864cc5998a178a693c9b7126d348e3688d2314ee2a0c69085e3013602542e485cd14d6297c2b387ff10122a1c53d874d0fa217cc3f689c7136e250c692c555086a11e2691cd23150525be4db896e9a47202469085e30f921724535856514ee01e403d8a7b0ffe2a1c3c685f30e9a1f4435787ed086a2f12690ca630a42178a439c9b710e5237e47e88de9a3f1f443f74c558e921c2a2f1c05900ba31542ef8c9b0bc5315662a8a7e9a3b15543508d1b92fa2512670c09b012a284c03d847908f6109c22948f99a1e23e262acc55193b14645314c559506174c5358a670ffe2a1c2f687e3193a026c04b809519c2271c4db89431a3610d42ae855501ce15ac527813902661f2c62a4ce194ce1f4c60b8cbd19c1346e04d80951a331ba423c4d17999a1fb268ac6d10f9d344e11986b09a231b143584d0d8dba3432670c3b107723382687c9a713493436217809b012a11ea685c21b17a71b24349493b92762f4c1884cff87721fba64ecc9d19fd3426079835119720efc66483329a0f005c00d852a9a0b197433e4d0386662e5c198484f909e01d2680c6c30d1d33fe02c805d0bbe15fc53f4cfd9822190a4b2c96712c933ee0ff867c99f3074465c864319ef2d9c4ae4cf58ea61fb2679c7a119e327044e1899e99df025c04a810906c204e2676c74b0cc61a82675c2ef071e0c3a674c2ed061d339e09e859a99cb07445274ce38fda1fcc3ea83b119c30e1c52d4cb18fa232c266fc7110cf5337604d809519b7112c368857508f133662b68cd783a2190a66ac0c70625334e1df8c3119a30cc4667c9c711b326dc46c4ccd938e25ee4db897a9997272c41785369993251c4b388dc998f25044df89aa998b17245414bbd977a14ea661c43508e5330640185de997f1f1c5ec4cbd80ee016465dc0b702cd32e60798556996b32d41884cb7813202541af8c62996b2d9c4644cb38ffe2a0a658c74d0fd932be2948164995b30b433e4cab86be0d12654c8091505329e64c8a82994b0e343f34ca3838e191a650c23f0d6d327e11f86b2993b161453f4c9b901629fa64cc80914f523ee4e683f3106320c447d4c978eba1a8264ac2f50665324e04c809519230d7c12f4c8f8eba1a8a646c3b30665322e38887e69913)) (q (ReplayFast.packedGroup 6 0x1a5270ec4e30c8133be52b8a4f19de298a459c14f116609ca70dc6691179301e0638da3180e0c4270cc27b0e15385e1c78e1583920fca1cac2ef072a384e06483109c230054008803e9c1f1bdc25a86fe9c1b1c7428487a09c171db43574e0991d62732703c5c10b7e20725ebc0c717ae38162b68bd89c0729c451b88409c0319a44804dff82120d0a6fec911120d37ee01180250625374e2b389c71396349c5df8dd3117937e64b286409bef2d3c3a68b489beb239c4a88c6906e937ce410886c9be32ee43f64def982e368c6f6c83113992186430887e9bd70f141994de98cc61d746f3c9011bcb27143f64de399722b3a6f0c7171039377e066882110c5377607383429bb7052c5bc4dd9903621a407e4dd790c2210a6eac093011e191a533ca67002a004400989269ba725942aa8dc30c8137462118009121d370e20284df0a7614dc06084b71b85373e17789009b9b23f44c48c690ded372e2aa85571b8e067c480814d05e2372640f887e9b8f196c3308dba9b8b1f543ed8b209b87108c48389111032199c2204dc190d6213a6dfca131b7b24044e24dbb807213942208009122d36e62df841f0a6d36de55685e9155536d65788aef0bd22bb26d9cd2712a136c643e8b6a9b5f2dac481848e9b5b1f543e98ada9b4f1f5450d4d739ae6369458985fd160536962f685f3160135ce5978b110bd22c82647c2f5066113d627a84fd08f12e1e1428b86983f14242838840949703cc2ad4a4788621a52521c2d705b607f251fc23d0d6d28e61428d8f0e1528d636686ae946307443224a2d89fa114a514c663191d286e50d8a2587721fc250fc74b0de9286e6188abe942f197433d4a13878a1fc2508c5010f1e2826041862a8c4f00b401583208c47189c04286228f63020403e862a8f5b1eb43d8870893e306f408949d78f7a155c6648334939f10ac23949c3952603cc56249bf96562c342b58a9e937b01940b249bb808200fc35b49b98e1226c43a349b795a225640fd8340936b15fc68a49b38afe30e24d8c70905521c3a4d7c2ed1b4d26b635d8c1e803b280400e49ab93da26aa4d4c9e91351269e4f189a6933728244cd496793ea259a4acca0512b1254e5068952929f277c4a7494d93b625324a3c9fd128d24be4fc892e924f27c4493492593ae2492490c9d5124100ee014803a8063274401848f1803e23c2165c02d1ae502261658da4808b02340198044802b0054044401380260222008c0110111007651f801c935728a400e49a9944a00724d3ca1f0039266e523801c92cf28c400e4959948600724a9ca4b0039253e50d801c929b285c00e494794720072497ca350039249e516801c924b284c00e49219422007203fc07f003901f603e801c8083010400e403f807e007201dc03b003900c6018801c91e3273c00e40818102007201ec03d0039015e4788056801323c400448a191e2228241ec8f110792196478886480eb256403a482392b2208a48fc959125d246e4ac89209077256441d484593362112412c99b104920864cd8820920b266c48f48a9933622a2446c9b51119207e4da881e913b26d444e486b936a21aa430c9b510c120e64da8838920726ec48d48af937622ba44dc9bb113522b64dc88ac914726e445148679372219a45ec9b7117922564db889490a726dc4294901937e26aa261c9bf0985225e4df8896911326fc44441f5937e07d20bec9bf02f902ae4df80aa91ff26fc4a748e5937e239245dc9c3117523f64e1894c854323f4150488591fa22120d5c8fd0355216e47e885a90a323f442848eb91fa23aa43cc8fd10f1223e4b3888e9107259c441485992ce2162424c9671091231e4b38952918b259c4a34409934e1022164c9a705911f764de87dc8f8326cc3e048bf93621f0245ec9ad0f8122ee4d487c0917326bc3e044c3924a130a45bc927098510264818408912f23fc204489592021022447c90508110bfe46382fe911b231417f42c9917e0b22445c8bd05910a8645d82a0911322dc150488791720a820fac89503e9221644b81f48357223c0d54883911a06aa42ec88b035505f6441817c90b722240be4859910e05f242bc88502f902ae42b80aa90a72164055485190ba02aa424c85b015501d64298074908b214403a40579092015a421c84300ad2096422805680132094004482390460022410c8210011207e40f80089b4f1ee46d34c698fb231a25d7c34f175d27063e189c099cb196c6724b97806a2e5a5b9c03716e5205e012881699070d4c6414c498faa3122601c6631805354e35d8d529a9301046a44d6986d235a2644c7c319112eae0208baa81ff00d407f42e781220b9a0e9c08f03a5033601180cc96df1f545b74209804a0822105c0250415040601a810081fb00d407e422d806e08b2115c037045510fe01c843e888300e42204423804e108a5d0c0271741108601384208a17024c285450d81261432022c0210089032e01180ca9b571b745e74d73854a35ca6d2c0991b4933be2bc8cee996f1b4c65b4c5b805e316a229c04108a5145e04d851681c300ac07040e38056038a072c02b01c9076e04b81da83bf025c0ef41e1812e07825d6c28f175913fe02084fe822300f40884113807a044a08ac03d0229045e01e811685d7026417541dd812e0772121c03f048510ce0178432843f00b410f4d21898e) (q (ReplayFast.packedGroup 6 0x28324f1c1a913b63dac7ae81070a3227a44fa800b001e0034014802b0266148449385b503861f1c0ca89e305da0d344e8801f077e1f4c2f68c31138e27144e688cd11b222f447f88311c260ccc19881ef0b2e166c6388407014a37240a64f5d9ee22834007800d00163d943e98f5c9eef0e5c1884f6583523ddc005800d001e278c7b88a0d077e3dac4fa805f03ba06a44ed82ed069a00ac014813301ce0ccc46c89c71eca1fc27bbc9db001e00340058f729ee33dc47ad4f7589d61a827b9c57912b13dc63ff8a049edf0b741f14f6d85060f4c1c54f6b801e0034005899b10163da6007800d001625627b1c2ed069a0ef407d83329c271f1c1cc8e1298e30d341d98c709ec31d3468f4f25805600a40058137027606bc08b41a9801e003400581a912b12f6620e881e8353003c006800b1336278c1a68f5913ea002c007800d035226ac28c89e90f8e2f641768c0707320e5c3ff8a0d101200742b680c703a23c9407780eb1ec23d8c7b3c6431ecb17b47ae4f638f8e278c176834d13aa274400f896112ba25a469388cd11b22f1c4188313066212e41fb81e505c638f27b0c00f001a002c7afc5b51ebb14844934bd997b2278a792cf5913ea002c007800d035226ac28c89e90ada031c0e889e305da0d34092886f16ea0ccc5ecc3bf1e4906a67ac89f513c60bb4007800d001615ac0d489a90a36249c2f48d091e4906a64f180f30ad60744176834d13aa007c3e380c7024a21c44378bd1180a2dd45b38bd906220ccc77885570ab216fc2e0839703513d6e007800d0016266a49dc0c70ad224ec5ec4f59801600340078f3e9eaf1d8c4254f55814205321e4c3c901de0cca7a9c5ed0fa61fc42cd83b1027a0e1a476c82511d93d4632d8cc69da3003c006800b135215f47684f4f86662f865f083109e9b0ffc2464f4b922a11027a4c0fb0aad385e1d885e70ff930961db8e1689731d64612417b8eb218143f9417387ee05cc1f84175896e12e429b417182f60fcc0ba81710a7505ee0bd81770a753d1e1718d890f453d16141870a9e870efc1984cff8faa33fa7a0c22117453cfe405899a9e7b20244cd4f3b8cbe198440c406180c200a40168f3984b6097c16682ea9c9b00ac0148e4c996b1f1c2b480c7196a32e279bc5691a113cd63e98cd29e6704ec09b81af03b93cc639387089e5f159c0e88bd91e5b24d43214f2b801600340078f298ffe266a793c6d10d613c963ff8a0c9e472f5429b4f21883e10745bc4b838ace32e45c18e049e3f17cc6d34d05840e3412397c7310e5e01a278ec3671e37037418f4f198ab2346c3524f17887610f45b64f15874e0ea40344f1391be1f02788c56918e53c3e2b480c7127614f2786c40b08a53c2e1c382a707153c2615f81eb04e1362e1c3838905aa362a783c21b0d213c161998ef1077a212a781c7bf061d3c061ad8bb3068202b41e781129dff0f441c24efd8962108276bced70cf53bee4268adc92cf29ac009801112cd3be633082f111792dde1028b769def198417889009deb0d6c1a041a9807220740d44ef38c3e1e0c3fe41a989d606a45b54ef186660b0c19a4eef84720d7c12d4eed81760bcc1884eeb8dc23ba6023847696fb198c5be4ee78026005401e4ee58c02308a771c76d0d613b86015802f0a9509ce0f3829104e53b7e0f4820a9dbb21e44a44ebf818214c475f4edb905e22fa635c2e307e120a61a98c6a8c1320a43044ed9985a32c276bc82d11713b5604980910f4d3b4e3ad87ee97df1cfc5f74ed1805600bc4f485d30a953b3e01c80350ab13b3633189009d9716842cb814b028a16ec5bc4ec98cba3b1e389867a9d8b16ec29b4ec38d961f3a760cbbf1a4e155c08d853a9d7f03f42ab4ebd8b66329275dc2fd06ed3ae638f87a29cbf0ee472f4eb79072210a75ac83112d13ace28484bf0f413ac6334881e9d5f073c0bc86429d5b027c07f4eab919a0c42754c58b18713a9e36e86909d4b146428d8d729d471ae43e74ea1977e157274fc093183d38a61a98e289d3b04dc09c818703b93a6e07385569d331b4460a4e9786c23a4a74ac913087d3a4e2c58d149d23196c45e4e8f8e4a1a3a746c5c11d17032429d4e898a121902743c6c30e6e1a4273ec5b91cf93a165a4865d166d3a0e4e688311d030ee473fc38f1b4539f60a2859a9cf7166c25985a09cf323fc2d04e778c8e12e43214e7588fa1c22739c23b068139c63578b069cdf060405780e09cdb146c58e4e6b8d8e3052734c5b51639399e39687e69ccb381c5b54e638e5a1a52714c2ef1c5128963ea8a249cc314845864deb85ea37aa72fc1d107e539765298011002a004c4a74e5b885e1a4a72cc19f014a053a72bc1a90be22daa72ac01312b1375e6eb80cc9ca7027c2ab4e518eba2d02727c0230042047c0934e4d821204da725c0a50aad3926060853a9c8f25f445c4bf98c0a2fe2276c4ed0aa939163028bc5184538762fb8e1c9c7b212c71e8b6a9c87197455a4e41956e1d4c5594e3f956a1d3455b4e3d907e388440d4e3b92062daa71cc6610cbe206a71bc5f30aad38d6594874d164d38ce7038e049c63105c3494e2f90962dac427881f107e381c7104e2d83f60a1a715c81f033e21fc0a74e29871e301a713c3b315a9389649d853a9c47212c5b5883f1c0e107c29c4e21883214da6e0c3331b12370407f4e1f882e) (ReplayFast.packedGroup 6 0x3f763748575179a294a7e9c351193629ac0e8856d077e022c4e98fdd138e272c4e6896f11b225944188f670c8e0fcc1fb85090a0e0a5c3ce8fd30f3e210c1e4889d135d3f7603c807700f630c47edc7d30a42299a342c3bf12922efc4188961138e1a1264eca4b14be295c64d8a6b14c617cc2b38c9d149e3f666848cb90f7a3ed65df89c7186932761b4858b1f69292e52b83bf193629ac04d809500f201dc03d857f17ba1ba472e84790f9e0d34176843506d2293c64e85f30ad62e3c6648a4a9937326c54141a58fe206942ab413b9ee6210204bc097012a016409d8139015a03927ebc3610f9d3f561b38e929fa7283c04589d31e7f0b8c79f4fd187c607ec1c544ef81e2181c2ab44ed89de13b25fccb67178e2fe27e7c21506453f3629280e30645138627084ef0f413f2e1df8b8e96c71b245b14fc9864202b469c41c7838e190a7e3c79507e93f1614c83f09f870d2412683429f8324ac2864fbf871a0c327dec1d119f93eee12182589f73240446b8b8e9f6f36f47ad4fb5812e025403b8b9885ff208417f4b99827604e4056811680bb01742aa8b99081e10ca786c4791e1a11ea7d9c8ab04553ec61d083849f5f1c4c37a4fad8032038a7d5c2850e193ea618e8fa7873a0e7c0344fa586420c743488693031a135415a8068933b209c4ce4ed3857a3b4a7d1c6d3179932fe2b48cbe9f43166c7cfc8c713953e7626b819100d1068647f87c30fa6165c2cd87f109d20684050816d058e21144278b6b1102207c71c814d05f624027cdc7b70f6a1c5424186f49f3309b437f4f97846e1ac26e6c7d71b993e5652b8013002200544d34f9395d234d45694f91804e009433f4f8f8d621abc222823f00813e367be82f7103d3c0e3398f02989f0f145b783310e92313a7c5c5670f8e03247b38f89926a14ea482c48f120a22027c3c0b513e125365278013002a00444a64f5185da1f147a84f7185da0d341984f698a1216fc25c4f67839e17043214f5f86820d140dd81129e071edc7814f59864202c469c4f3f85ca2102799c3fd0aa93c561c683f88017002c78a4ee780163b9a5f7c00b17dd1cbe005872e9c23002c7084a39801628e25c3c00b170d01fe005807e8f63002c3d8407d801601f201ec00b007902060058080807f002c01f4041801601024ddc00b1375351e0058d469a8b002c6a24d8f8016363a69cc00b1a711cf6005873c96ff002c5bf4b9d80162e72034c00b00d12dc60058b709717002c5c54f2b8116274c719c0c703a227e40958e33106e0112770c7d31da317f43f64e4d8b0204ca622c4c709490ab615682ea96ef060c0b24a0d854a0a1a502c18502cd27b64f6895893eb0d9418f49ed801600fc393873500fe00ec17583650dd209724edc60707861fca25cc5f30c8106a620f841d16ed067628984d8805315642758556803f03c42ab819d0249003e10282f10625003607981248017003c006800b12b200a400f84b90352003c006800b0ada159c4ed89ab06c23932014c01f001e003400589a91336159477085d30a3227b45028565035227d42b589db06c200a2500c1b5022527f62fe8cb0803f3e2c00f49f9872e081c18649e98bd215524eacb6b0b7a20724a7c0f1129d27460a483b70355253e2ff85568c4f3e1c35144b99eb227d20d7c10f0691007e007800d0016007c4ac40618a0a11d202fc2e107e100be0738c44805b17f42ab402b83a2049200fc00f001a002c00f8f3f13e9007e00f8f2b1419007e316801f13b6162c014c05f005600a4799401f805a27b42f981af13d2003c006800b1336202400e8627129e28044fc87c300c2031c0e88f2f0b8212e4323801f024a3b7471b401f801e002c00685050be6189c4a781a900c228044fc802f0052039c0788343068a0ec4110801f11ee2efc4bd85551aa610d44fe86d108e9007e0e889d1003e368c1fb839705c63a7a25cc1af13d200b44f685f3001a002c0078627129e28044fc87c31e5e17040e880c71336202400e81a900c227544e8801f12c225744b48d2710e62f1c418812501ce03c41a183b11b460fdc25c839705c6388a016c00f001a002c4cd8809003a189c4a781a9035e27a40308a0113f239344a680c703a23b444b0887312f6049407383450442354c01689fc9da3003c005800d1c9a25340e88ed10016003400781af1ebe27a2768c00f001a002c7b341af9ed23b440d789f49da30034005800f0a5a3b444cd41af801e00340058f691ee228340d7894d0a3227b40e885f30a36249c7c486430b6615fc7704f89835225844ae8bbf178e155c7ad80e707620d0a7adc7d30bfa1fc2777c5e90aad06be02f802b0052160c09d81371dc206bc32a81dc9c9b06a42bc8e4c80c328141a586e900c2003c006800b1e7900b60d48029005a1b4c7774d31859e0baa500c02f005a28147ad8f8914021cdc6984f898f223e240308f8b940a0d7c0d44f898dba28127c3c22106913e163a587a29f030b0c7c04f8383da07941874f8185760fc27bfccc90ab13df617c89009ef71924270850c9ebb1924792c79d07f1278e1d0832293bf15a465c41a9801e003400589590352277c015802d06ca0c820d4cf5d0352276c4f18f2506d228127bcc3d307093dce1cb830f1ed70a541f84f65910a0e5c13a4f5d8352276c2c58a0493c706a44ed800f001a002c7b989e31ee2)))) (q (q (ReplayFast.packedGroup 6 0x37a421e843b11a625f44a083b307760ef42ab884f00ea03e45cb881f116a2494102874b1eca0c3a701ccb9154137a62b38cc70f8210f421d88df1a0537961a6856705da03cc06381d1171e23540924be197c22e3a6e5c05900260054008899a9b8f11dc23c84cd0865370e0dd84fe9b77011c12e4da785b601de02c80769a1b3b3c6864d4f8fb63b2a627c2f5189d349628c8fcc99870d447e54c9785da325a53dc34f19851e2638d8a7a8f0f01640c080688bc31e1c04387888bbb177403285e09a1b392c6e54d058f6e370a66ec7bf1f1933560638ebe927f15ac49f41a9804a06a2662c7c71e5d32ee01c8f16996b15a47604bd78f8e2f5a659c7d11bd124ee3e3893a99371f1c7874b838f8e2e0a64bc34f1969324e3e38e2898af27ec7014c1f86da369a606c65d1f5d2a1e3e38cd4950715a44a74a7f8f8a3be253dc7c51a0929de3e28ef694e71f1c7024a6f8fb639f2535c4031b75298e2038dc694bf1f5c7004a5b8cc6325a52bc75d1a3d003e3e2800e949f1f4c7724a138f8e39221cac7c70729283e3ea8a12941b1f546a74a018ef21ada3f2c3ff1df91f361698e2c8bc707e450644f388ee13cc23d409b80b2004c0088015128d026662b8094812f02cc500409580b2004400a8013137501ee11c8b4080f3016460640778026384202ecafd16b23274587405980ba29bc662807b00f201dc7f38e5d012e01641a98a7f1ffa293a02cc097150601ec03c80771fce397402e8a6f193629ac04d809514fe34347fe8a5f149e1f1c2b680c719662a1c02c8a630aea33742908fdb08f629cc5338417183e17b402dcff51bc901666598a8700ba29bc53f8d0d14be326c53580971ffa293c2b6809b012a01645b385f300b6349202cc05d14de29fc6868a5f0a9a01ec03c80771fce397404b8ffd149e031c64d8a6b0ada1f1c54188090fca026404d80951266232429e8cd5061a105c177838d00b21a4c23a8a5b1cce005c00d81f908a63bfc3c68f8e80b7326c535805d14de2a0c53f880914f601ec03c80771fce39746868a5f0f8e025c7fe8a4f178e2d9c3ff87cd150e17cc7f98c9d1e5e29dc07385b51fe2299c348834503ee283a02cc09700f601e403b8fe71cba0e3c52d8a83071a0174537805b00b2283c2f18cbb1cce0a2204cc09714fe07fc649409794fe3f9c02e8a6f1a1a026404b8a4e94970494342c8791279026602e8a6f14ae4004541880914f6343452f807b00f201dc7f38e5d069a326c53580990d0a298a04cc05d14de295c52581ff0d22326c5358a8300f601e403b8fe71cba343452f87c70132025466e8f2b0ffe1f8412c81fb150e0f8c1c283bf1c52296a525d001193629ac02e8a6f00f601e403b8fe71cba343452f87c705da0d3480285b514ce400c52780c703a233544688877024a03cc5255005993629ac02e8a6f00f601e403b8fe71cba343452f87c705da0d348018bd7149d400e7f3805d14de343404bc58b06d2025a800cc9b14d601745378d0d14be159c2b68a63149e3ffe1b48daa9ffb01745378ffb86c23aa27fcc7bb0fd93fde0ff84170d2d3fd65e8853c9fcf3f9c53f4cc58dba29fa342ccc501e607442f98685193933a600b82151a71256e1a68ce88af315e44ad4415882a12927f9c5f319613fc602e8a6f0e5a2a0a7f7c3d106813fb65dc8c169fd704241ac834481c3005c0704fe98aee11ea7f3c05d14de1b7c04c809518e93f9606e8363064131d610d8c749fc70efc7b8405d80ba2a1c659ccb314fd23b61d087e6873723b41cd4c09981211ca7f0c2850e153f7e06e83229fbb2f4429b4fd384620d027ddc01701c932561d98c94857b0fcc1fc82bd05cd3cae04c809500f21ba46498fba9c6f0bb419a4cef91fe165a4cec66103ca19f23b5c99d0ed53206640822a997b23241874cb7999a1fca045c7491d310176045805d14fe32dc5398c1f1505329e14c829f07f1294e26084bb0c91017653f808b196e017453986bb194d017602e8a7e924b196c351405d993629ac02e83b914b6022c1d88327124a297c52989c713962efc4b28cbd193a039c5f94a53993629ac03c807700f633bc5318fdb0a42294a677c7e9193629ac03c807700f617cc3f68a830fa61f445338a77141e0a141c585af0e1a2ea43938cb70f1d32f664d8a6b14c633bc0e88fdc924b14644924a5394ce17b43f64925811601dc28d851f0a3a32f4492838b03f60d041a483610225017664d8a6b1c6e29cc32d8a7f1fa6298c2f987f3138e349c43988cd177e25ec351822100ba1f0c3e28a5f14a633862bf8bdc80bb298c02e8a5f0afe1ba4670405d993629ac2f9808b0cda01e403b807b0a5a32742b380e700ba2ecc2c58e5d149e0d4c7954fd394fe022c1938c9b14d6153467781d11fa6272c4b28fdd993629ac03c807700f6148428c8a6714be17b42b685b50c853f6e03c807700f63f6a7e9c07900ee01ec7ed87ee9c6f022c65b8a7e993b159c71b4c998e3e20fa629c9c7177e155a60fc7531931292e2908a62941f14a4293892493a7097c12e81f7043d0a5e2f68c52811729fc6538a7f149632740458a4f06d215e45ee8096811732745258a5f14ae0efc64d8a6b141e022c4e9856d03a20d447e985f70bf23f7c47b896107e60fdc14b82e316d6381c3248c1f07323f727efca5706a223344398d27193629ac2b687c31e56) (q (ReplayFast.packedGroup 6 0x1ae4009816505ba16c438485e72166148451f862b2172202c85790b71a460ec45ac87f1138e25bc85a50b996aa1f9c1078d3ea16f425c5ac50b58d022ce2859c01702ca42c63fd85b0a15f2ce43e18afca15342a4856c1bf036e16c2854c01300f20b540fe509d87b20f5c009433b8a360cea84dc18102c941f65ac8b4b1a2e2d0a19dd07d010e021484d868b213a124c2508ea708ce11ac1f0833b067f200c5aa433b802e0ec45aa87e700160f6c15381fd067e0cec85590a915f542ae09b8139030e0392854cae716562a7c6498ab8a14f198c35150a5964a2b845598e7f1531428e5728ab71652324c54e50a195ee198c57a509f95f22adc6398a9ca13b41f4042808707c2426c345907d010a005c84c816503061f9c7538b54a13741f404380850036005c2198c6700ca05941f090998c3616c284bc7d1169539467288b48a0fb1b9c83e502f86ca40ba84ac3650639424e5ac8b0f0be62cb2844d0891609424659285f3160d423e5a98b0b0be62ca283ec6e920f942363e88d169a47348c59986631661422e5978aff0ace2c42840cb0d0be62caa616cc2d0cf541f683e90810c1a2052840d08116a942262f98b22a10f0c74191836301c542164768b54a0fb186c8408b550dba146c00d861b18ce1fe483e5083a1064214547856b15e142162b385691529420e5818aed0ada2a42840d07f0926408283fc5b106fe1f9a83ec51b0866133422c8502a0f70e94034507996e60cc272ac0111ca9363e38587291b1e3d467d38f50a0ef06ec0da838aa0eb0b641f15073836a02cc08b50718db230824a9c01312a5391e3318e4696f71f0c5bd4efd841e3bf2837c2fd117523be3bc87fc879723bc1e54ddb828a376a836c6210c3e01da2b0c0db0fc2064a086c241069204342b08a3e910f2334443506b8b6a29ca834c2350691419e1eb83d90029419611a8346a0870d7482150638daa406a830cc931531406e3c1901aa0870f640828346889f043c821410d835e0d240869043089e00f20d7c3d9035d113e22786b692a7004400a8952a0bf14040df82dd002541763be877b1d81416e44e8842a0b3043c1ec8d4d0a46149403e505789460a1a82acf0f0709414e1ab8d50a0a3005400880131355413e1ab8be8991716cc645504d9096412e41a8044a093097412d82ab05d5411e3bf87fca08b0d5c71450438f061e147605041888e158a81fc3d10ff93cb60f282bf05223cb2609cc130c893d5e3b28f569e5b08b4796820aa07b1c3c4d887cc928f149c29489469b1b0e8c6c6503b8dd215fc81cc35f0f9d40de5868a9f163a2b9c5688b2b076617a449f50358fb21f5c56d50339ebe08c401f503183fa0c74153c2a7051540ae10886929a2f1d7468b8a289e3b0ee428c8b0f0a322c342bf902b0a321fa428d8b010fb62c343e7880b1ae61fc44e389cd12de20c478e8aab05de1b7c3698b05160e1f147484f1d8a322c344048b0b0f9e1ae428f851d135640c45488f1d01ba002c3f187e10642152c0ff81f9042a105c2638b050e1a19fc3898b08a063202c581811920622b0c1188f5ea0630d4472f838d205f083c18e502b8a322c348158365155540b672f8ded052d40ae28c851b161a0e3c1a587e916021f6c4058b031ae61fc44e688311cbe0da454842818502004a814c8e706e9409e10983a70645291e81383a70752291a813c323204a15145f787e6a04b037c19150238d8e0262218c6950862150c810c7e7203f0e941d18068a03b120c4204a4780d22fbc5234fc58f061ff427e86b69ed70a7c7e2429b85363daa7cec16700d206dc1d18279070939a67348b2a80b301647ce4fa980b23ea27d2c0591f49002e02c800a9dcf01647734bef80b22fba397c0590e5d28e602c8a38970f01645c3401380b2004a008c0590021005602c80149a8f01646a34d4980b235226a2c0591a89363e02c8d8e8e7b016439e4b7f80b22dfa5d5c05917552e7602c8b9c89ff016427f406980b201a25b8c05916e12e2e02c8b8a940b0e241c281b71409406e22486b4a0332c7c7ad8b58a02f016403b8011002a004c02086b4a02b0b8c16087a4a027060c0b3501186ba37fa807c3531dd9403615983229cab016400a8e549a57016430d861d1a55402e02c821b1f4940261df8b52a00f0efc19941118a4a04427d3c0591f4d401602c8b710e15400e02c83a507460dfc0348b7f093616c2800c05900161cdc6aa4dc380b20d143598dc30d6136460df8d9099bb1ef466e4ffd8fe63fd66668924996f1d4c65b8d529fe30efc3f94fe79f5e3f6e2948fcd8a4e266a7e5c7bd0be634227d7cb590fa62c7a7c7c059002200544f642878e1a1c2416b82869f1b0b9475c449f8036127c1444851903a206c05f814110a12ede36a8bb6821b04341a44f658f0a1ff27aac6c70d613d460ad83889e5f011c5cc4d039776340a796c8a3113126be41f8843109622744d78f469e57167c2cb81a31ea90ce61e282f506713c5e054814c9e1f098437b4efd8466096a77cc2410d613bde48089c50fe93b9655382f515493b2e2b385e90c8132361a68c8c9d8301640088ee69d7f196c5c2445d88b6117426c4e7d89e2131428b4e49838635a2723ce4719d938b62b681d11e5a29ca714c235068100ae0638353005538460ee81df030e011c09b4e05869a0bb42b386bb0cb63d443e088b91202) (ReplayFast.packedGroup 6 0x92416f4467882e1a2c29491770a42057c5aa89590fce0e3428d843300ca03942338c670676200c84c913303ba45fc0fe82531fde326a8bfc24d0462326e6cb8ab921622bec5868a9f15a20bb464d517d80fe020403e90de9d633ac44275009a0122b3a8bdc3bf1595292e0798a4aa2f30e042d8517782be10b48108b54a2eb0a141c5468b8a361a2a842c20f18b708cc860468b82be0cec84284d318b63e9c36e838702c61a2a8b9c013045e4302842c6e9210944ce0b0861d226545c60b086110b6142661c0827f226642648b850c1a182004a8b8c61d002545be7d580810e1245143c75085a10a057a345c68b085a3e9c8758385070e44143c3516da2ae044a504c087141145ae03e8dcaa2d314a48b1516787662b2a0afc6e902bd27062b389c0a2cb1b740af516386460c741b380e2a2c31d4c67f515f820a3b028adc7f122b644528aec0771d820d1a8adc75d22b1453e294914e816702cc01e4e279c4e2baa8acc3b915c1455e0de81b50b61455667f8ae8a2a70d5c18e5151960e32e454c514f869201dc11d803ea2671ff489985b082bf1b840af51478f4e0a643d0511195e22abc6398a94a18f2c3457d8569153d1c1e383827b0b62055c034423b84760d224ddc2f5198d11ae52190be82cb3754534415f8dce2d54888851b0a5210cc2318c6700ca119c0b290c7102a05940418b550a36319c4dd870d0bc614a403e81fb04c24444219846b0fce0e3429086e7067618742d88d3f055a04f40af825506960d8c5738b0d153e2b4417a83b306e62e3c46c88e6a1db416c1044ec787662b024ddcb55222214a428d846318ce10cc032846702ca431c03e86e7102a020c0428c670676105c35c861d0b621ff40da878b1a9a2d3c5738b3716922bec56887d90cba1c4c86290ec82cb146c219806700ca319c2948b5522220594384870d228e0a1a0b2cb550a36319c8888529086601940b285b10bce11ac23384590fce1b9c19d84170d72453c30786510c1a2bec69f89bb1a463b1c1ab9120937714842f385290a3626ec86f8da7217e290c7c38319173245228a7c6e7102a2d5428d8c67222214a4219806502ca16c43f384590dce0cec20b86b90c361fdc69f89bb1a462b9c59b8b491a562bec5a787d90e2641148628ed7147f0bd456849bb812a28fc4dd514d8452452e07c8cbaa2932b9c5ab8b0d15f62b4454f82f51e6d02b6056803c9d8f430c5ab8ec715a20f1457350c78c22431a8a3c165050214042d851458e120b5c3865143a2861d4c5678a0f15c9450e5708a0f1595450657e8abb18e62a8289fc20d03f944f6041878ea2771e0413b870aa18f16c432c81ad02c93b9e773823506820d241ae90c6a27308dc35b5137842e0c7289ad0b1157144ce27d8d20a2632cdc3e28ab8a25f0efc55f512da1022d5a895ce0906e944a6140870aa24f09ec386415f836a057c1a481fb00f9449684d83229dcb34bc7724f8786920d041ac8f86a2472c245939115182d44861a18341007a08ec760511f999a1fd2773c0111dce01dc1a4511d96562a7c2b68afaa2372ba41e28ad2a2330ee456f511787722ba288ac3b915c5444e4008b54a223173462d433b8a4e0cea883d1070ea61d3459e5107967e1d745a34ea78c1a140a19dd10706761a2c753433b8676134c28d84329d932bec86290ef166e2d247648b4ea21f09f438651078a4e441a886cb0f15762b4c53d8aa0a20f0cec87991069b3b186c3bf8d9ca21742cc13e870b0e1a12843c7510983763b02883c33b0dc2316a882c27912b1440e85c8b58a2032cbc57f8abd1c5a2a8a87fc5cb00d143f6191831d06b2038a87dc18f03220c8a87cc357064143de1ac8320a1eb1b8c40950f38b9a2d52878c08707c143be4b9882f0a6e2bea876c2f51dad0df673383a3074a0df403484c70e1943ae7d38322a1d314a403e4eab9d56271a873c7e721cb0e8c1d2842d00d1438e6668a56a1c32bf43e38abaa1bf1e3404a50dd8a52256271fce3f1579436e570875315c943665738ab905de0dda86bcc931541435672789d8a1a70bbc1c78376a1a3021c1ed433b8dc20cea867c21721290cee28d833aa19b2ce43e28abaa18f02cc089507f96961d745a149bd86c60c7a19dc33b18ce26f4866907f0ff6431c40590cea18f26f463390cd218e434483f87fb215a20543068e54a1a326f463390cd20fe1fec19d880d219f149c29085290f61433619d8fdaa197004400e50b1869a2b424decc67215a0cec86383e118ce42b486489bd216143262938529010126f600a8011137a10ca863c33b217d3b1e8628b570fe2271c4b78b3716923b1c5a750c58f862cda861d0c30faa1f4457150c395d61f645a6509b815e426a85fc5270a5201fa85ed0bf16710eb60328067075942a63e286808c1742f459c433b8a360cec854860b0d1642ec861801302c206fc2d88d21050a1c2c36386d90f1d430e16c90c184fe07f285dc3d307aa004a305d0a90676006c2198c6700ca119c23590bb0dd2182a85fc67b217b2d2c3898b508c1706fc00983cd07a609fc03c85e7002e2d5447680e503fa094c373860b022e04dc57d8ab916ae2c345688a9f05da3cda305c60b102942ee83f86e916a942a637090a8a1731f5457450b58fe21fbc8478753212142ce16e82d50e1542a619d84590036105c2198c67215a019485481ff002e))) (q (ReplayFast.packedGroup 6 0x290450186b90b1e0d4c2908b0d218e46d41cc81cb1a2e0ec484c85270a5225647e18c9b173a45b268bc8fb14ad0cee35c86e716aa30245a7829b157242040af833b102932065e88a7286772a7c28d8afb018e2d043a9835306762b9c177838f1d5633fa19dc521153e146c57d80c70b9218b45a487130fa22d043a9865b14fa2904501858f161a431c8da8b7b0732107464087e7203e144c26c847d181a2634439897b1906154c19d4c818fa2345c22c8cb3192e0aec17882f31901473e32d8bb1035219ea840d1cf16821b9c5a7829b157230245aa90810a42146c5868b7102d61c443168a9f14fa290450186b90b1e2bec86391b5818e196c5bd841f0ea646d44a08979134213bc6a987a305760b9441f91b1109546d61a980c717a2301465f89f90b8542065aa85c916821b9c5a7829b02be475c3f3901f23bd20f641e890e9db309845cd4dcf85a607ec1214d578faa373a604c29b0dc21b9c35c8d57148229f45a08b4f15722d243e8871323c62cac60485650b0215dc57d90811db21a2c4e389cb196625bc4b282f317623d9c0d44c09a3c61b9c5a78d5716921c4c5a09107008e30248da8d5ca3c71b9c5a78d5716921c4c5a091070dc2011c14d8b550d7217242c38c0919fe295c57383b1213214841ae91e3070a407c28987e102be13648ee8472a3c71f44130808905962e9c12a898d044225ec5144c098d7230228f0c3c11d3d355e14d8b550dce2d045a78ab91aae478440a51df8ea6196c8ef8ab8a3c31f842e487530cb6057c8eb901f23bf2b9c8ecc7d523670bbc8a4cdbd19fd355e37388150dce2d3c5a08753008e2d5435c85c90b0e355c3888b7122922b9c67f8c09938e27244b7897b1a1e30228a4c15b230a18343088e5505060e226abcb550b921f9a66fc49b203d30263d085050d72196c3a98cdf181131563ea83b9071e0bbc62a42d58a4240ca14dc6e70b1e1ae41808b4f1aae2a7c16a829b06ae2d545a4871316821d4c32d914907422b9c67f89c712de19f428d81ff0a5234e28a4d0dd22a50a6e5a487130fa22d043a9865b15a242641a88a57138e27144e489cd12de25ec4c58d0f106219ec33e833b1abe1bd43d084b70536137c1048f4d1236227a86ec20f1f1f149c86e42d59aae2d043738b4f0ea6196c5aa86b9102a17248ec806505aa46ac28d8ae70e2233fc4e3896f0cfa14840ff8f8e9aaf1b84373804706c62d045a787530cb62d5435c914916921c4c8ef91b307422b9c67f89c7139225bc4bd8d0f1aad46ce5a78b490e26011c1b187e7102a2ffc2c3831d1682196c0ff82170cfa01a44b5851309aa25dc8d98472a3bf2d542e491cea29320548ed91d89f1f0ea48a991490bce27b6293806523560ea418e8323049a03540c089ed0b621c140fe42d58b9201948d583a900c6056c83d8f51230a0b54142860d0c223e3a8eec493092e114a8ecc5c916e2057c8ec87e6a3b7161c1b180d903b2365a8ecc5c900161f848ebc5132341474e8e987e6a3ab0e8447691d3937a03645b851d187623ec28e7c6e71029473644e82088b87015c4ab85c2a067149c2949032a3970a140fe516196a24584574506fa0de2062394c729236d472616a8386a38f0bbc45d51c588fa16c2787c9891e1d32be65785b092cf00544b351c3802e038a6aec7d11ab947060e880caa37f2b741778aaea37b289455351bb861614f282bc01b20ad46e63b98012a36f126c7d54f519ea201a28d7c92b235d46d6290912ca36710d419d4ca380ae20744988ca2a3631d9c21e86a099472dac2868ca2a35f2dac28681c90c8946b6047809107ed469e26f86a08a2b145426c507ba34e363483d51ab80161f9a8d4c9290a19469e1c3838502b6469277dc7d51df5469613e8068a34700e401b86a4a343126c26c4cdf8d72105c66f815e9c2b20741cd8e1516d5467e70381cf0c9146762738f4ca3370e641f941db835a05fc0ed519981ce0d128cbd197043a2dfc733519785621cb410a800b09360a1a8cac21d23272dfc3f3519199fe2a9a8c7c0850c2234a28c6c98f1391040e081803ca317036419251898cca1a82270c4e109d6268c4bd8a5a98ab239c4e383750fde098462a518790fa3962343c68702bd46162d88705071145ee3f887ed20121d4c8bd5099a1322d5a1cec0631e160e740b190fca21f0ac4885910f1ccd460e1e783cd002543fe476821d16fd3d163b98f449af742cc6bd45c78b8e43fa8b2c4a10ee21c2224ec49d002943ce1c3838905aa0a22219c2b1075d0cee5a08a5b1691057e0af84d321e60cec293843286770cec2149164a3030ee4713433b8dba0cec0af8b5522ff2dfc2d38f0aa2f301fc3c550f38dd243ca887d10f0b523c2a696cd2d15521f0c5585177a18a2bea879d0f302bf149c0af51738a021e32892caf916162b3c64b8a9c96ef2ddc8924c7d958231f4547515ba2b61fb276ccb49166e2d3c3898b49166e2d3c76c8a16a2671fc483e8cb1201142661df8ad0a0fb30c45664d6b844242dc83e438187021c3264dc2310682094c0fe468ba20e1fb2233c3bf1599118e0b0838a88b332c43a68d6a85bf13f428086b6849f09e40fe415f8dd21b9c0af8b550fce1b5428d917718ce14a412787090e1a45bc3fb9178849f1b548bb815f0a36116463384630a521a2c19d895908ce20542f091711d4e45cc00982cb049e) (q (ReplayFast.packedGroup 6 0x38941db83b5119223446028b6712ca23d46a083f916d60b947034db1829e0b8c6d852478b162a828a2d1450bc61c32922caf115da2bfc5548a8f0772490e7408ded182d49061b38ea8a47f0d6c7549228a47b3a7c3244e3183fe38c2868d0d10ff948ee4598a94a4730da4754522b96862ce432d8ae9245642bc1b9923916b2203c8b089c51aae16145e68abaa473201c91548b385ea0d444595237886a1414238522b95fa48ac9188365157548c65968ae924620da4550523199260ecc1af8ad2a4572ce457e8ae9215e0dcc3e785650b162a84918922b246a48a4569523586a20ecc17a8b2d03a22a045038b0f171e48ce07988d711ba23645e8887711ee36e409483f302e201141c88eb6a4632ba455d838f05de2cb457e90af1926031c1a983b107660c4456988d110ee3774015522f861614ea916c2f51202235c66151fd944a355c4e243ada44e0c7c19083ad23f948ae1b98bcea45314a42938f5f181234e2913c0af0302038a912c3690f9d2e4e5c9831ea44732ec2aa421f8036087a86bcb59222e435a910cb0f2126487e6628aa0a43b2a342f98cc4a4372a8417a8d08a4332b645768b0319262a4290bcab10e262ad2851d0a315f1485656f8ab116762bcc5918a970772324a909cedb0a6d484657b8b09193a2c9a907c9c712de2ec2906c80b1651065e10281969caf0ed472b520b85b2090a904cb510ea62d62900cb350ea62cea89ec085227947fe5748afd16b22cb45508abb23d3445c64951e5a3d22a8249dcaff162224ec55151d7a20e1d2c5a650cb8026432a8d0cbb317e208841d890e316f943be01e8bb29dcf3b045d943738dd20dca732c01123ad391e0ff80b90641326e46288be981307dc01f4b7796221d74584485195ee1d7457f446f95d20bd4569440985ea196c45c87c11dae25f420f841d0d421a8c6af843d04522e5c4288b6a86e71b8420491e5166e2b9c5a78b4114fa29045018c090d720dcc5a491f116aa200c595851b0a4214a48bc917715f62c345ad81e308de27b45bb8ab893db1c4c3ec865b05de3d1c8e38e47076a0edc4b58933087a32ec5b587890e0f381c509446f8a52146c7328ae686e7102459b91e515ce2d3c5a08c090efe1e045aa85270a361484294917715f62c344ac91c50e0e083c3fc89ed1dce2dc48438ad102be46ac1c682ad05ea0ecc24d91a10e1a16c4237826103f604f412a837306960d8c4738a9f11b22e3a383c95903c62c343c0877f1caa06543a4865b15ce29f45208a030d722ae4177838f19362b4485883b321de3d3c65d86a112f226044b68c0511be256c1ca8f7103fe473c110871103fa1f9c69f8706a38b2dfc2d28735224d43be171822907e224944bb88f2a0632f4465f4ed98766324a204cb3723ca2d3c2048b490e262d043a58ae70fb2196c60486b916aa200c68185270a361484294917716b625647328f47157240c41078ad105ea240445c8979131e1a8c76c8ba69e8f1f6417787c1117223ac4c790d3143e04f48e24e6595f645dc59b8b4f16921c4c32d8a7d148216cc5bf85d10fc63b2410690871572471c4b58933176214ec70cc0c91739340e1d887fc93831e8c4c4899e881347945a08c090d722d5428d85270a5226c44ac840923f2083c4f68b7088131ff41d885270a522564401852116b62c344d88afb22ee2cac59b865b15ce2d3c53e8a4114062ae4177838f19262a7c02390ef1a062b448588f4f081238645b8816b239e25ac4ba896d12ee2dd45b388bb11a620c44d08bbb1ec6270270cd1771e9e196c3f38e19225234fc034819502d6473c4b5897512da25dc5ba8b671176234c41889a1177627067a389c11ee63992204c1e30cb6163c388871f0e3a1f9c38587091c3244a469f826108fa01a40ca816b108620fc43d881f083a10227a7c0f901823d3a204c81f029e1022877c087094247bc86882eb0e1e40f41ae85e304a927068bb8e25018245dc71289c1019206a4474d0ef239d10261b9843b081223a2681d1ff240239524e0c7bd0cb6256c4e088cf119210744be8b7516ce340a903c4fb094d1a263f38bef0d1206041915205964e074454d5203843643e25bbc20f16ed45e62948527219245e2818d201206200f401f8bdaa0630d5c10782312061434604290d0a4030f5c3fe51ff87b21ff28fec2b1030601a28aec49b195d3b9e290835722ba40ca64dc77f19362dc438085b102ae1fe47734c9b8f021dfc3f387f91a7e3f0c760803d0e0e326a459c3b3171d065e1f883f30572065c45951fb958e2b045528a73151547e68d5849b0e1147de558865b156526c65bf85a5136147d65bf87e3042e454a8f9c35902252dde5bb846b0b6213ec3c551f1810a020c3c54e578cca199c40d8cbb1cae155250fc663143d47be25089b0937312844dc51ed88762e5a8aed15d020a3f0a8f5c1b1037604e28efd1df159d135e03284d7195d47a657e8b0f197e2aea8f3d0b30e16178c34a51e5a22630228f1c5f516e5471e3ec91c6a3bf0bd448051d78026005449751b58e9240fa8b6cb2d15a62c3c55081d1001942061e98b8700fd3aae5ba833698130a6c5ab42bb92fa343c3ab892505761e8a5cec0c103510cee0cc81d285370a6c370851b22ed0a6e3708b370dce205428d8c09153e0a6c55c8afb16aa172431686e70dc2420419d8bff169e2d243898b4114fa) (ReplayFast.packedGroup 6 0x2ca457289ff147a2cfc57c8b0b153a423c59a87d50cb6074451287c3138e272c6938bbf117a25946dc855505f60bf43238d410876206c7e04f5f9fae493c2c4893f24a60dcc8198db118e71cb4347869103fe105c9198c730faa3d7c9228e410ea60ee48308b2498e7420c56b8add15b22a3455385f3018e0d4c3e38c731c5a24f42d988d31f7e399a7afc72d0d1e1a440ff8429082e49942948c0906be3d7a932c7d5248a420c67f9181138e486469388cd177e499c3e38c7315160e3c4ad503386e636c46968fd7249e494c90a90331dca49443ea9181216a271c4e688bd1062196c8525233a1462b927ebc3730b1224fc7eb925d24c248ca92ec72d232e1a42919d24f15463f5c8458b2f15fe2c4459d925f23231f0c0e88a8514162bac7138ad511660d449194fd7a49e494c1b991911b630da4620493f8a4224fc1b991b31b6138261dc8cff1c12434a6d8c373127e49842c4880b24a6493c2c78ee51b62497456b8aa70f8e3f5a92ec589101624fc927858f24a636c491c925c9c9323647728aa91582323463880e71c9136c677290c316222bfc5a28aeb141629245428b4d165e422c5a98e2715aa2af4331834d0f8e0e3c6f491c70f8217c42fa893311e623ac0b88c7106ee18c46d8493f8a4240cc49f5149938a38163e38d56927f16244059253249e24fc9328aea927f493c49f85891016430c92991811c0a42d44e6883122924864938838d24e7086c84a5149a49e494c2c4880b127e0dcc8a4926f84360d94935c31d24d31f846c9800aa293430c8c08e05216a271c46c926d139a20c45df91071dca429493387c7229238ac3318a7b1599499e5578a89154a03cc64e4de3a1062c2c54e908f1bc538168418b1115fe2d145058a4915462d345978b5315aa074433182f51acb22cc1a888d711ba23644808877118a259447b800d19720fcc1fb8535018a17d41c882e3247924fe290926724be16244059083249e499c6918e052186494c1b99269220e499467f893f138e271403388d9235649b415982af23be35945648a9711662c126b2ccff138e25ec4e4926b160e354c1b28d64a4d72efc93751df966a1f0c8ef5265a1062b7456c8ae5151a2afc57185f31ac63fca49fd253249e430c2c48d2324d2441c4059083230233fc4e389c9139a23645df883124ca0e34935926d24e224fc937d26f21224544565493f96462b2454b9089127d49be68786bb1daa49ba938cb0315862a441a88e5ea4df25ec4d680390d761f0c4b78bc3177e10f421d88bd05ea0bec17e8a8b159a206c277871305762daa936caed151e22cc560526b96522c2c54e908f127e2b3a932d2530b12499c70287e724ca16c491389f4a4d32cec5888aff15d62a8c56a87c305ea3c4c45952678a42493c2c4880b1a5a348c86192532322441c8a4903386be40ca7ebcae115ba3f5c56c5149a3223b948a49250a4cb132c3a152638f8614ea930c3671881433e10e86909c0b38142c487e3219e2dfa92fc35b2451496e67f89cb12ca271c4bd8bbf11b2496c91dd23b158d496e2f98c9d097237543218555186e141c0e891ed95322a2c54b86bb23da249290ed08315e22bb45478af70be63ef47f94e059c0a16243ef8b7f06e649628c8caff15d62af43e392549c0b38141b9919123670d846205191a49e16244058e050b66494c1b9835f0f9e15942ba919115ae2b7456c8aeb243a2a9a8c8cd2d2186491492a910723662aac5578a89232217cc7de51b39a5a348c8d950a38772428a92acb11141629245428aa3157a2cbc9248b529c0b16245bf828d1016494c927837324aa48e41b48c3f1a5a430c92d925d13ca29645708ad714422b7c56e8ad9154e2b9455f85f31c0949768838d2d1a463b948619148a4b734b46918ee521862cec5888aff168a2bac5058a49150a2d3455e8b2f1c4e2b545a991d70d761c4c1a68de90bea102292ac5890fbe2dfc1b9925524b3086434852558b1216cc405924f2186494c6918d2d0a42495292bcaa319262af249dc93b15794956772908324a249148c089011176271449990b50a762a8c0638abca4a720242c4525195ae2b7456c8aeb151a2afc2f98f36a49f1ffc2c45219a4322aaa600ce7f180229ea6b3cd6715d916262908588a4632bf49188aba9b07360c1fa524d89961a3a925c21b22a53e9610a8fa4a47f134c3474e2b952a38ac54d5161897a170a5f0c0c7069e2f827ebcae31c5717cc659458986e638ac5748b43161e45844038b59101e482467f89c711b21624569835b1fae48a22c4c8b3154216245e6516196862c3c57e8ae91c560dcc8708abb05de0e3c91f924b1fae2a8441488c9178e201c8b08b58a4972ba455d838f05de438457e8b43148a2b4c40383b3069a3d3c5ac90b922c2271c4e688cd117a20c46548f73102d48fe4078e2a9faf16247eb522b869a0d445444e2b9c5648ac1b98b2d15fa2c3c2b38ae9247e2b4c9238c758766074407983511166237446c887711ee04a41fb804305c231d2923d241154138ae57e8b0f16862cb45228a0715d248ac336858f21c22aec177924716b2424c85c9117144a271c4e28dd3177e22f447285c100ba199433390d3014a38aa923cae91576438457e8b0f165a2a045228a0706e620145a892310f9e49249234db19c4a0fc40608db0a4930e3c177856703a2031c1a98c931052))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec2f383012462284456c8add15d62b7c571856724ea2b9469786dd1ff631cc5744a119d522824331865b21ae28447158b0516122c3c36f92558e5a2e6c922c5e30e1538ae75483010f6e435c3dd92310cc6196c3df85e7248a06cc180908324aa48549198a250dbe271c4e58d27177e25946398be71d9e059459392231c55491618087bb246206cc93d50d79d521eec4048301246206cc86b523195ae06cc9224ea98ffe201493c8ae924f6196c18092311d522ce2724c3ab1c922bd43e38ae10bce452c8fe8b44a2971ffc5a150a3954632e456a4e49875639248519253036534be3a98a5913ca34bc55f83bf069a3fc44e388d9177e3d8c19883330aaa08a4113914aa4a71ffc57450a395d21ffc851925186be0b52851cd2f24a139261d592711c9249fc85181b38b16011c37484f50c5606f40d98d68a1471f1c180925524a6428a93fd28124fd4a0e3ff8b0ea5030c043ff92310b1630a293fc3ab24e239243ff927aa4fb0d4c545527b965a281c5408b0f16a229149118aa09c93179c180927915fe1f545129245138e27344188e490b160d8461452798ffe2bf26efc34d12b60c441028ddea4ef1d2c57b5271a4e249d64048ae8a4e30eac93085e7100a2024932c7c723fa2d6286bd0d7165949864048afca4bf284c8a0525b9d3e191a7fbc43b198d24fe3e380c71e223fdc18a48e9931e22e21d5c58916820dcc49f83ab0cb6198c59b88e916910eae1d5893f0b122b9c57d87c7168220345a7880316ae494e6ab8753249f271467f52498f8e20fc4218819113a03041058314a4770edc8694e8d8f8e3a32916c7c71b7248a440e8e071d1548a638f820717610eae2c48ae706020eaa719c7c71c6510263e18408a4471f1c92451d78faa48b27a7c7c71e9d42d63f490b4980f1f1c603437d8e5a0df20b4c01702d13ede3e98fb697c30bb45f051cf8a4248a2086c3d70219400636c90009e231f1c78851818f22460283cc33301f603e483c49af9f2226ba686c7c51a1938ce1a98e329c2b46b470a41a180460682651cdd519453d1e0478f469ba71f1c6e94df58fae37d28e3c7c70a6d45063e291cea2671fa48994c0786a6301a682c0391a092e4e3dc8b929c4b1f1c7125111a10644427ced0e1228105a67ce81689c8b10f4722519d8ace471a704c7d51c112f863e38be085771aec15d410d8f0a043266ec7b919b93e2e2e08f8a9ed3159c7b442258cce0892414c7c7105136e63e18db8a29f149c8a7402b8ada00aa765c5b51d953f2e2b58fca991b0bb46464f1f86da3c7a840c7812101460634c91d6a14f0db48c050338962467224fc087093d3d362588f4c988b10346224059856a0162759c81d107e2dac11288189caf3acc2114e239c46213c101881e97371cb434843aba06624fc2c48b5b06e6163c5018a4114fa2d0457d8b2b161a2ae47eb8b4f0f8e0bbc1c79249153e0eac85391c717361eec32d86650cce2cdc39686910d1e07fc20b830f1192234460288e316ce20bc47a853d184a03044108881029e395c86c51c78f8e03242e08e24a14f2ae41a590b1008e429c7c751658a4e2562853cfd304620f5c8244f47839218dc9114d038bea2e760e48642844b1d5c11286a297371bac2c7888f11d31cb4348868f085214a41088958911f2d3c1c782ef15f61f1c5868b4114fa29045018b5d166e223c0608311119e23244688c05105a25f45b3882f11ea2eec29e8c2511d22ec438f88951c4523a610386790576388a447c38f0f8e223c46788c911a23014416897d16ce20bc47a91cf177636e4612871f107e212c44ac7571f021a8a447c38f05de1f1c1888ca9040e08145ce888f0e3a16fc474488f871e20fc40e8919103210ec44a88f7184a223c4bf86a50d423e044f6c75516d5223e462888f0aaa17c4248489588762efc4bd8895177612421d5c58915f62ae43e38b0d16562d045ad8b490cc6471c49983ab1d1a27b21d5c58f0b123f5c55c8b9b21620d2c57d87c716922d043318b4f07561c445f785d11e8e0ec46818fd322f10eae853821104322dfc3f38d3f0756060c8648d2893db1f1c5a08663238e24cc4b58b4f14fa29045018b5d166e42440018a130b6627b25cdc58915f62c3455c82ef16921f643e38b410cc622e44be91c7119225ac45e898d11ee2d3c3a58b2b071e163c7eb8a7d140630941888395195203040ff9091214e1c445f786f70ba20984136826f1e8e32ec68186a7173645e2853c3730d2142463e38b4f168229f45208b5d166e1c4c8e750338b1240cc573506187821da43f950338b1224fc400858f1faf2d6c5018a4116822bec5958b0d15722d5c89687c705de0e3c3ea83b9144a271c4e289cb177e22f44728965193a199433390d91ece39647258dc88ec31d8411490a69f7f17cc6ae4f5f8e4a459249fcb550b131624405852106e63d7c93083730b1224fc7af925d1fae493c92990831f7e497c7488ae115ba2b645468abf0ea617cc6b18ff09d23420c3ea9181053e42d48488acb138e2efc8a8429f8ea61f548418cff2302271c46c926d053e2b0c58282f50f863a4214fc75319fe273441889cb12ca271c4e4925b11b248ec5df8ecf12f623643a987d50be632747b485c11baa155461b843d087647b40e888b309de03b456487c30cb61aec45e82fb1976207c17182bb10860a7c1fa4fbfa106) (q (ReplayFast.packedGroup 6 0x38ec30744058bea2b9c5a08a4114fa280c56882f5076622fc3e088b9105e237c418898f11662a7c1b184051692162405c80d90a762dc42d986310fce0e3418d80471b0510163a58713174e09a4204420383660eac55c8afb15ce2d6c5aa880116ba45dc59b8b4f16562d045208a7d14062c341018ad1080a13c63fd861b0c3a34ac62a83590a5227c48a744058b1e0eac0d98b4115ce2cac5ad8ab915f62d544008b5d161a280c53e8a41169e2cdc8bb820315a210141ab8ad122ee13c432785b3111e25643f3831f16e203648e7495987524574005488f87b20d0c08291ce90bf149c2c4885f213616c429484a112b24274890485f9f1e0f647e9464f95ce0bec17e91771482280c57d864d12662f445b3895f0aae15546818643087607446ec464d8a7602e42c4d0dd064113c645f8cc7118a10d42ab80e7068a0d0c16c83d90ff201dc6ce84f12079101655c8afb161a280c53e8a41169e2cdc8bb820315a22d243a587131a3a10f421d8357080a0bf417d8819103e217c48e85890b8216fc41f848d05ca27046064589a2ee3b247a68c0d131a264469389650a763d9c8e08642880b22fc45c88c512fa155c0178b7c84070bd445f88b91fee331c41788c512ca20b44be843d1b72155c7b380fb01f22e5c75989250e3e1d5c5d88203197506ce2c485e70756163c32681b3146e2c9457a89fb14e22c1c5708ab30ace193c59f914b14122d1469e8a25138e27144e58bbf11ca259464e85551ed23d9c073840517e22b2c07c888f053f198479d881f107e21fc1c88e59141906ce32683ab0cb6198c0d98aa715be2b8c36e925d15d106ce32686630cb61eec2c485e707563a447548a091a7a06cc409829f0dba49748508b09164e2d348ad89c7177e32740738bf11fd90a7e5048d3d0bce2bcc5828b3516762c8c51289c7177e32740738bf1053d06ce2c48abd157647dc55a86dd036631ca754cf2f0ffe162430e861b0bce2c3c7548afd1fae0d6c2948527224201e41eb8ee69faf2cb42b38ad318ea491a797c7ff15753a4649f88090cb62ce436b866321ae3c1a49fc809157519362c485e7075619345928af5160e2b84559864f229628245a28d3d0faa28944e389c5177e32740738bf115960bd448087c3111f3fb4598464f90122d0a326c5890bce0eac3268ad9154e2b5c56e864f24ea2b949298a0915d634f43a98ef517e208840738c9d128a2efc4be89c71aa61a8c3f6915515be1ae492e90c28c9f2b6456b8add0ace16242f38abf24ea2b949298aeb0ea60efc3f989c7177e32e40d98a8c8c9b16242f383ab0c9e223c49f8a091a7a19347488aab16222c2c1ad8ef517e20ee45128753044206f476089c7196e25ec58286a30d723e948644e91927e16245048d3d06be3f4c7488bf1037a43247604e91941234f41af85e7157a2abc8de89c7177e377464e464d8756193c447893f0b123a445558b1116163fb43264e9187561624327888f127e3a442f38fed1e5e3f5c3268b2e9fdb0d942c48a090dba086c7d2824304ae0ab418e4fd787561624327888f127e179c797829f8ace06cc14f8aa323222cea797cb530faa45ec8ef89c49d23179c55e8aaf1dca2a942b38d0903662a2249fc7ff127d39ce54b8ac918eb32e466488b2927f162430e861b127e2aec6e5835b07ae315673990be945b217c065493f95762b4c5968b0f0ace1ba45ee893f0b1642bc63a8aa0927f2cb458785670dd22f742c58aa118ea48d459c488f8b1220144048a091a7a2aec4478bf101ce2c3c5968b59222e01743ea8fec911f179c0d99083161e2d6490d8ad28ca30bd464d8cb88c9f16242f383ab155249e45048aff144a271c57e88091a7a193c579865106b63fec5f8821b1f91194646c924124d9193e5048d3d15f22bfc1dc85e7196e193c1108ef48c9f2bfc57c866d0c9b06cc748460f981a322424643ab83e60eac328860f16ae0a6c57382ef15f62c343e38b410bce0e3c447865b0cc62cdc5a48b550e5a149c516864d0c9e315423c8d27119a011c49f8a9e911f47f45ab465183e62d0432886631692196c59b8ae707560c042c78fd70c36187469587811e5e2d52328c1f315ce0eac180858f1fae186c30e8d2b16aa194444787d916921e04797c72d22523cba832cb7516ce3d8c7b8855520af089c65d488f83e62b9c1d5858f06023f5c5aa8801169e223c6954f2f8a5244ec82b8958911f179c57d8b0d16822b9c595888f16b60bbc3e388bf118a155c0738a7d140629049118a9f0ff638ae1ae9064911f0bbc3e38a4114fa280c56890b1076637a2328c1f315f62cac5868ae70756163c1808fd716aa20045a785e71f1634ac15b8b5b166e2d7432887d9111e0d2c85883d71c511946573838f05de2c343e38b41148229f45018301117a22fc45d8cc711ce20bc462896b087a155c9168b6b076e067c86c41f3875607cc7158e4910162d0c2f3860f15fa1efc308858516b228944e388cd0ca23aa41c7882915423fec1b48f2ea1af1c945a54ea98cb62ce2715c1f31c5639264058ae89c5707cc40583ab03e6183c2f3926515f928464148aa283e70eac2f3858f1c921eec3df8a11146e2c9457a89fb160e2b842b38e2b071e1ffc5a29159144a3e2c4e389c5177e239464e855506ee0dd42028e4b1cb207cc6e44e2b94222d0a697ccc914f5284675486630cb6) (ReplayFast.packedGroup 6 0x423c7c58567167e2d4c7b688f712c2271c7df8b47027639648478b3f16a6418451e89ff1652232c0d98f8d0fe61d9c62a8a9d03a2368c73b839719453e3637483b120120d7c3e78d8d20f60d0c2c58b7f0936455c29481129edb159c53c89ff1bb23c663748db115393b9e09d8e5903662bb457a8af115e62bfc57c87530be61aec32d8a5d13ce1ba474889c710e623644bd89ad2362354c21d82211d522b041af87cf06820d142b2858b079a039c547904906a6074402181289d530bb41df834d20f13a467f887f315820ec41af852706863f4c294803c9cb31ffc4654e3b877a3a7a525c1d10ace340c74f80c5149614ea711c0f30ace25bc4398bbf12f619ec00689df0052249420e80bd23c532060e880c71902190c438802b0256069c8264dd99a4e21cc4668e329b7f0b8c3d14d65807200d401b8f1891972aec09d8813027634b40d9836d0b1e2c3c5968b4315fa281c5228a8116722d442b3865b0d76364c5a5860b1aca1d2c4c689a31c1a1e8c3d082e505c6141c6ce85f51f1634744238057087622d4491848d0df209c478480030d46232c8a04d9d8a0e1d2c35d865b0ace2dac74f88af120603247c58e8d16f640cc49986f912ee3c245be4d9390be27c46e58d8387aa34f26b2c97b119a21cc693896f16722d0c5a886bb0cb62cb42b38a81140e2d2c85e8ced082e38cc21a86e91542162c77449f193e2058c7b64d3d82c245d429390e898ab162c620c6e9244927c63c082832102128c387485f89421dfc5d490c88c9f196c2b386bb1a3a10f44b089a3138e3da483089db10963e3441f413b90122aec09d88051a5a06cc5ac8b390c9e425c250877117523f9a327cafd165a2c3c8498f8b1686196c2b38a81148a281c5ac84db0366163c3278c410b7e14a4299907f16961fb465989c7138a0bc41798bbf1316217a299c4a10ee2149c5d4808082772aec0d98805027618ac0dc81bd037e2fcc6968b5916862ce432d864f212e45d47f3413b9576201469681b3161e2d645968b4315fa2ce484985330f7a425c09d8ad30a4e14a44cd9183170e27c48ba413b9f16159c5408a45140e1e441df834d18aa16cc2df85290a4e266c0f1828518e623dc4e390610fe61d243b38a390e16056c8c2838d1e9e0fcc83281c9119204ea639c34d11b22efc7b18f71066645342aa4c55869a0efc2b38c5512c2271c3208d0320c21fcc3b3884b125214340ba893316ea4194002907898ab349c46c8bbf14263d8c7b885550452415a299cafd165a2c3c8498f8b1686196c5ac81b30c9e31042948533138e3efc5a589591f9914ce2948afd0b7e196c5878567150229145038d27119a2efc53f88bd00ba155417980e70876206441f85271336460c1a1834b06c227e42998f9c98832cb4910836111a927c60b091b892b31fc43f683b10e922e1a46ac6e31881223e70c830e90bf155421d881f123a210c246871b0de9193e5878b2d16862bf45698a07148a2a0484983bf069a0bb46f4464d89460a1403e460f8b0a30e21d5c409075516263ea8b58881316145ee44058f4e1c7428543ab90162aea1b9c7d505ea36fa101c6e1201506ce0d983ab15722b9c5a0820316ae0a6c1b9865b0cc62cdc5a4925d16a90dce55c8b0d16ae0a6c8968b4115f61f545ad83b9144a27144e38bbf0aaa2cac64e89cb12ca3d9c4e688311a4e163c5aa8373102a1cdc348900123290dce21d88e515f6290453e8a03166e45dc6dc890105fa0bec40c881f107e21fc1c88e5906f20a3c13183f5039232ea18dc21b1f4a0c6a101c1b307562ae45a082030cb6198c59b8b4916aa1cb48cb925d0d0e1a52101c1b316b60eac55c8afb16aa200410184050436454c00587e106e634ac3fd904486e70dcc6c9440596562d3c3708ae715a20ecc17a8b0d1482280c92e8b490fb2101454f81d11ac9101610d83631f4a011c18dc25f04b60b34121420383660eac55c8afb15ce2d6c5aa880116562c3459b8b5d04061f645a484050bce17c42fa837308122b9c56883b3169e2d045208a7d14060c6c1a58363153e074445980f309e2235c46d88dd11b202f40628bd112fa231447b8db90ab20fdc21d82e51d650c6e5688ae70b1202e42788a9f01b22dc4023831b16fe1f8c89b44f183a20d4445988d5001910160d98b5504060eac55c8ae70fb22d2420284f1081306cc1d58ab906ae183a202c1b3166e2c341d58ab915ce2d6c5aa88011656080c3ec8b4916ba45dc5688c75153e101430d861d1a561fdc20480d101b22dc4894916488130d8c190820f217d10165738afb18ea2a7c1b18b4106e62b9c63a8a9f169e290453e8a030b12011c05c80d916e210142d9831b8fce0c6c4ac825f01060ab2202c53b12662f444bb8b6712be155c2aa8bbb1ece340c32080f9086a10ec28285091d6611d438f841716f5080e0d983ab15722bec5ad8b5510022d748bb8b37169e2cac58682030bce0dcc202835703662bec58683ab15722cac5ad8801169e2cdc8bb8b5d0bce0dcc2028ae70812183e8fa885e88132c342fa85f116ba45dc59b8b4f15f62d24204871316821d2c58685f50be2290453e8a030b8218bc3d089a3134225bc693897b117a262c5c2867d16fa0bf45d3841d0a660afc711440996922d748bb8b37169e2bec5a08a4114fa163c764841d081224e432644098e261d2c416898f0576))) (q (ReplayFast.packedGroup 6 0x1ffc4ab890d1291255e3ff856712ae24f4486c8791219255e3ff856712ae25fc43b890c92af1ffc40285671d9e19b4640925115420d4c0e88f1116a224345408ad31a82395c43782ed01e6241c5ba8f04925f32fc78880ed12ad193e021813b0c9e24bc4d28abd0f222efc55785f30dba159c2aa8435193a039c4fb925124cd2696497813b1ad604ec91c89a493ef0da4023858b1ad23bac23c8e11085a021428b49a58086159c63e892f12f62efc4398d27027619b44fb8c6f018e0d4c0e88cbf00563c4409585bf01ce20f421d84011e661a9c2f989a493ef2efc2b38ecf05da0d3472c8a8513ee2a8a72ccbbf11b217cc7a1869d0aa931f6497813b18fa35ae59788d919062b1c1768cc31923315454a4c839ff64942640c43b231131f609d8043125e31542b3897b10e6349c3368c7d018e0d4c0e8879f997e3c4409585bf0f3e20f6022883d084531f669387c70ace2f9c5df88d9154629342f98555087a10ec7548c6fa4a22a2a497c92f1e5d27de0e88567177e2364439922b01e6277c2ac8029025217d434e8045066e20d41dd884a927f412c094492f836604ec3ff8043165a159c4399239121b2cb455080c706a600ac8b680e707a22fca3cfc43b08021a82327c93f0c9e1e7c09d804313ee1f1c5df88d91a4e159c5f3892f0ace1f1c5df8d270cda31bc4048a9d213e423c4868cbe98df159c5df8d27212647947ce890d9e6616fc3608423121a26124d2cad5044232aa497c9a5125d1b5e36b8e8e92af16fc6e8479f8f3e24fe49f8ab68f3f193c09d80430f3e255c4fbcb2913bb202459649578f8e2efc46c8d270ace2f9c4ab89a5901229e45a9908f0aaa10f421d8ffb1d522b3a4abcd270f8e159c5f3892f977e23645408b59212615547fd843d08763aa4569479f8c9e04ec49788090f3e2cb2497cbbf24a2378a3cfd0830dbe2efc6938b5100ba424c5508f9d01ce03cc20b8ad31d1e35ac655464f8ffe030e4028b5080872bd43278043138e1e7c06145c58be63fc2061caf101861712021c64f00862bd43cfc7530b8b49e457f40438c9e49e40218c8115e22bfc06189cd1062272c4b285f31552288c4f382d518aa2a3a16ac35303a2191c3cf83f907ee0e5c1cc83c323c1030e2f98e90808704ec57a864f24f22bfc57885f312f62efc5548c55151e420c02187b70d46155c65c822101ce0b52021caf1151e07441a990830be625ec4668873144619b42c78043125e26942e283991906030c80780e701e60c34560881718de32aa2e2ca5d13ce211c02b899712ae1c842e286eb243926964fb8e76925f329c4ee88f280872bc454781d106a6420c36e88cd10e624bc1cc8c83018623e4079830d02560b8456081ff00863242497caf10be629744f3858f151e07444d2892f072e015c4ab85c50c8627de4ae89dd978e3a42497caf10be62a3c0e889a506a623e4172892e934b142473b89a50f4124be57885f30cda494449748f98f4623e41fc492f94ba279c4128863108e227c5df88d9119a2b04176834d12b60c441058e53044e033408c8c7c8c9f498457c42d599562b0209dc13b1cb20b545288a1913ba2acc5558aa9155e2ac48fb8ab7157a1aec2b38e410be6347449789611ece193a497c43b087a27745288bbf12f632746a980e704422e5c6558aa485ab04ec72c8ee705aa2cec5988b232112480459a89f7138e3fc43f98ac907620d7c7e985270a5224ba4fbcb051f16159c5368a3313ee2cc446c8bbf193a155437480e7087a10ec7548ac906be1f3c1a1858b07622a5c3f9835303a2331427789cd0b7e2d1e79f883107ed07360e68642919725844d187a705c6232c2fc85f716d6467c79f48cb938e268c4b08b470c8d0b5609d82d51cb2232c77349aba0f646dc4d548cb9196320662a908291972c0c58888cb138e3d742fb89a312c223dc5858b070ea6289c5308f6d039e17041cc864918aa2a441a98f2519013db65818b110bee17e45858b070d761d4c7068a2714c227ac79f87a70f4618dc38f8e9f18aa0f04548835307ed3d765858b0716221d4c7f887f315860ec41af8fd30a4e26ae29489aa91971ba46d88b0314c227ac54890831bb10b567738e5905aa232a76ec1c90c8d2d1e3f983eb0f4d232e5928b450be6315454c8ca301e6039c76e8aca85ab232c773813b1cb234b40d98b47165e21343748f5d138e42d41df8ac706be1f3c2c582d49ebb1ba451789f3109a196c439897b117a29fc4d68d5305e60bb421d822110322b1c41a835f195601143e780e70aca162c54a80c706a6049a5e1cbe712e22f0a5a3c65b1dce232c35d85671aca39645a388f712c2268c62a8f5d0be61d4c7c581650c9e30dc65189d89ebb196c35d85671aca282c5428aa3018e0d4c0e88f6d0be217d47ae875716d6212c41a8045025621c47c6c96d17a248b27aec5f103a20d4c32d86bb0ace35947068c810e3e3e342e083991eb93e362fa85f103a20d4c0638567107e2074425883705c601143d3812b0c5e40c44384c8186a61aec3d087a30c5e0b8c6404f6d9546328c07380f315aa3b766558527046214a401f4ca38ace00ac76e8556968f1aec2b38d2d12de2efc5e18c5513fe17cc64e875301ce2efc2b3865b0d7625ec5dd86a1124a08846558b471baa269476a4b4792f6159c6ec91ec93ff2a146ec8aa2919704ec72c8ee71652) (q (ReplayFast.packedGroup 6 0x1f94341439d844620245a1801f04462024299860b0c9a42bc0d9836d0b1e2cb46918b39073a159c85b8a0716b2424c5228b4b15a630d483f8e451966271c4e28d27177e262c6dc85550dea10ec2468cdd12390e762b38b39073a159c85b8a0716b2424c5408a45169630d4659871b0e32271c4e289cb177e25942aa8f6708763374421460b803e088c1b288d524a10e765968b391a460c0485b8a0716b2424c5408b4b20fe39143f68cb30e361c644e389c513962efc4c58965193a15547b380a70876210c41f888d123207c463c4223906e007c0d98365073a088c817860b07a23f4a1ced279106d088e00f83650a6606cc41b839d0c16425418f8217044643cc032816120e6489c0ee8d688c1720dc3ff8b2d003e14cc3268d23106e1ffc857860b071a2ce44d58b5116862f742c588f914971d2c5a548f98ace1aec6b28bc315022b4c550835103a223e471182e305ca2584525864893572d0c5a88b4b0d761d2c5ee85650b162f0c6b289ab165927de17c881e93571aec2e08a8115a62a841a881d111f2388c17182e511ee268c1f98e3b0f410e760d983d1208a26ac14482a5073926ae0d983d117e20e2c62a8096906f204c41b81b31076007a41bc837102526965b38bc7220e347c9084837803e14cc41b49478b4e23b241bc1b307420d9484a831f042e43cc62a92268a6706cc00f88370a661ca614289471b1e1dc4009816107121ca47d345338a5206cc41b88090a65251e3b982831b1d14ce293853300fe45aa41bc1b3106e1ffc6c948378366007c41b881310770e8481748378366007c7ed815f906e0e8441d89e3063a0d9c0af483b906e0e841b28217063e2dfc8ea815fa44e2fd429390bf02bd20de2948527007e43ba3a2c7391aa9193e03280630e89193609d801e84473e9c034815b21e5057e87483e282771b7c1b2900a81870e843ff8043018604ec3ef85d121fe45a209dc3a111da2fbc39f874102b63d445fa8d8b04fe0f8c0df80851a51030e02183a106b61b7c7d2831d21fe2fbc0ad8d8a80871cb487f869502be1a4200fc01f2506007c587801f162204ec5768aab0f8e2c1c5138a6113d606cc1b68809106e030c1df82ed069a010c58486630fa2295c4e389c5139a233446c8e1b13163df44188e131ee23dcc1148227103e22c442182711c1d030e00f813b19062b0a021c72d0a4e010c4d5910b16fd010e39685271cce14a466f916e803f04ec021801f1566452c0d98b4501862d0c3a48809220e1cb4384870b093609f432740c3964a2d0c5a28809167e088c06185e10e5a149c294916f0b4a126c81042238be63e2c3e3856714e228dc4fd85c5077e0bb41a689c71392272c4e68d27119a23645df8d0f12ca20c47b18f71066615547b48f7301f2210c326822305c6207c31e83fd1a75193653889fb1086155451b8c571d3e10dc6a08641103e18f41f78f82818717cc7c587c70ace29c451b89fb0cda2b2c0618b3d0fa23fcc4e389c9139627346938bbf1a1e25944188c9d1ed2039c4d2883b1e7e19341e089471a76284c6e98f33130b0bc46e849478c7a26144a3463d8b660fc41fb838d0c7a30ec3f349858696314241dc0f1130919362b385550f8e29c451b884f107624543268d3a934b35040e889859ff62a6241dc5670aaa1f1c5388a37109e21ac48a8cd50a7a1936799844081871cb43858285128d007e09d81b3003e20dc59681b30276007c41b804301861932415c0771d8220ac7ca40c381861d243a5883a909b03e42ac483b95762d2c41d884d15a5255e1cb8e9e909b213491c8aa0909b03cc6f28e17194520ee1e885290a4e2e1c4cd464d836604ec00f88370e9248245ac907f0e4a3d7c7a287090e16372c294864c906f20243ff883b16a620dc883483b8ffe20248c088378e5a1ffc36e8b9b0d1e10b4887864fa03e464a00fc64f138e04ec00f8b89036621343f783bf19062b1a360cf0b0511007e00f8f2f0d811e7e1dd82e307ed1b0600f864f138e2af42f987f3077e31549288aa4803f1e7c021813b003e48e43ff86c10aa62a82360c7ff24a22b4a00fc79f0c9e271c4b088f7008604ec62a89570aa607441a980c70ace19b441b8933127a2d9c43c8ecf1a8200ac00f812b01ce023402288351076212c4c286c105c60fdc1d883c117e62b522a9c1d106a6031c2b380f3001a328c4378b7516ce154c2ac48378cda20dc2f9925115a920de65f85bf1e22159c74687c717ce07441a980c71946375401a80ed134a04ac41e88371a363cca4d2c87110de30145b38f330846374448782f11eee015a41bc045107a20d441b800708761994451881d0d4e0e5c7c0822a8aa71a742a98e3682a322040a8479f836604ec021864f12c2268c4e392390f3d243679f87a68f3f159c4868957018e0d4c0e8879f126624f44bb8b6710f2234c6408ecf1c9e00ac09580ed008a20d440c866705e21a8c0f28a868f3f255c0e88353018e159c33689a5128a25244be88790f3d26962b387c717ce19b44ab80c706a6074465f8f110b7e105c4fb8d41134a25fc43b812b011a011441e88371e66381c3179147211d26960e88353018e159c3368c81107a108c095890f10e2228460289a524a23b3c56a8a550be613bc830882693ef202436b8b591f7e2d2a4d2c35305da357c4148a87072e082a4abcaa30be63fc4637490d8ace) (ReplayFast.packedGroup 6 0x1e429081610e5217941c48da183f61acc21a8da11c9f3a3c57e4da196b242dc1d745e58bca34a44ffc0651b411ca671a803f1012193c365811707621ca43b68e0b13fe1ac421a9183044214847274e8f965a159c5874e599cb22b1a727cb0f165a2bf42b38e4e9cb33dc45574e4fa1262b4c55d855519923dc271ac64f007e3796365819093ff12843bd8ba8807f045c6f2864f007e021c04283e3047e27fa719ce330b6113e627d84f9194138ce2e78b7f203e38a613c83889bcb432401fc03f1025363e293852922f913fe368864e8323149c2948c9680f3311c03c84ff0d6100fe32786d1022e193c01f81911b76363c3584dbb85ba1e326c7c64f022e08cc01f4cad8fa232b26b7c74d0fa21c4c32e8cad8dea463468f4191a006471414287e70712056c5b8403f8a5232b429390bf007a00fc03e83e30f960d1208bc521022e193c3658191010a021c684c77501310ebe8498b2d161e2b4c7da855483232024294864f0d963424630838100261db40b08f0b070e0e2c0fc81fb075e01940c88d28875f0ebc77a88d506ce34e608a81e10381235646a8d389a1314a432786cb195b149c64bc03f00821aca4ffc6d107bd045e290811688c748ac2314117822e193c22485290a4e2e940404117822e204a49dc6b30d5e0b6c3c64631970e1df400945c58e9a2bda235ce35165d118e1df883a87031ac411e81fb08c6405a08bd17f0c9e348436981170a520e04293917d174a08cc21a86b10e921e340418e171b2611ac168908502b60e1489f81ff075601a41c69083095a35ac1a58d6f1b1e325c3188d09195a24ec1768abd0b8a2aaa49dc93b0b8a2aac5eb8a908c6327fc8418c971a1232b41768631155532b65618ad5154a29544f08acd151632b47f94d09960a2cec2e28ac893ff420c6968d0913fe363e5768af115fe171456049ffa10627fc64b4d6fa11e449455b4c97965e2c0c5578ac7152a0efc5f049ff9ade18c45888aab15220efc60346318b8217145058a49150a325c55e85f50be218c44ff8f3f11ee0fe22e2c5f30b8935be5618ad5159a17cc3e8865d198d34265828b3b21122b246848a969ad71f3c22f825c870341ec399849b0fce0e042d84d2186be35422e2cbc50b89311e3598da70d5d045e409864f0d8a045c1ef823321912f6627d84f90d5d045e32786c5022d266e32b815b17de439c34741179356266c32b8161022e437a4cdc72d1cce439434746578b6234a4263924c8c9f030c403801e893b48ac93e43ab8dd20da46dd422f83e63b046b541f386be2f62061c521003e030c0f983aa8187007c40780c283b7198c37b40c38186102400f40c3803e202c11780c3076218b42c781db04872c3c57e8a0716b22a045698abb1542127453d856907320e5c46b8bd123ca45847ce41db8b0a011c1b491eb07c6021c12140c3845e030c00f880b15a634b45ac81db1a46425c55d8c4708870bb46de41db803e202c5ac801f0c9e202c0ed8283045e34841c6838484871614374804706d23c3432b8b9883b71ba400f864f101608bc2c28d6f0bc2090c6e5860d0a2214a4221899b1b1e0e1c1c281db04f2171c32c4d8f871a2d64690cad3093b0efc6f244438a22110c24e8ea684871614042861102c214a408a81c10caa195c2d8918f1a42090a6b7c01f101634f46e584a10a52149c4cd8d5b22ea38a47d54b858cb625c45c2464f803e1614620422f803e161461540c38186045e2948083010e149c03f822f04224302061c01f0b0a30ac08b880b0dba030c6c78dcb219238ec108864f1c661a4c6b7842d049e01a271dcd33219138ce32782b49b1f1b742c2861102c214a408a81c10caa195c8c79171085a090e8ee8470818734f46e5860d0942030c2e58d8f0b8d045e7fd86dd003e161402383690486020c29481172155090e8248243042235bc156825e86ff3e9c1bf8059099616c2714c15b0569385e6c9838a8867020c04382d71b4e0e2c1c2825902b610ca6f2cb0f15fa2aec6eacbe11541325e57f8b1115aa2af464b8aa29b2714a413f852700fd363e13e872f0e1935ae1af8cab00f20d0a061c5270a5245bc06185b09acb441c3f74c47a20e311a3a3c06500c61d1a428c85115e9346e55d8ad305da2aec5698aa1069f0d3c5434cdf85d208d412e4cdda3920e2266acfbd0fe133464048b58995b37644e3451783fe0962266c1d1154111e623c8477099a145a641caeb1c4e2bfc92b8b2e98fb2b745788a95155e0e3c4144c7ba286307c89787f2987f0da461f4c6f951e0d445604c5996ee2aa2629c5751855314603b9048987715b46ec4c0f8ada38ca5f9c7110fc241525ecc3cd1c51296e8718a5a97871f9c26c901e9713485c55b4b77869a31ea538cc0f005526ae2e88b7f17de496200fc521003d2696168825c856b0ad41d748f982123142453c03d007e0d12446c369114d20ee66887ee906f3b6c539464d971a14ea111cc531ab9057e25b8dd08187056c397401f84464a0c1118b0f04462c1c0af8b090cc62ddc5888aed0366007c40483a101862c2c5828c590e261f0c3268ac3077e425452b81ff1959193638983a10fa2198c1ad91a1063a039c0ff867d12d626244d28ba7076209847d8415f8446007c0d9815f161d182e0ff8682873b349c45e853705f20bdc5ec415f9076057a111c223101220141ce8afc8a67)))) (q (q (ReplayFast.packedGroup 6 0x18de0b88ed517ce266c17681751ee61c5479f80570f4e0fdc31e890f0c6e471c7998e569c2f32045b98b7c9bc33b545f3899b07762dac0ba87151bc105d676a8be70f461e840ba8f3e9b1f38ec0ad8bee8b5b0f543fe44ed84522492096c801169e13b42d68b0d059e363c0968ab89bcb031429d48539b7225c464440f781ee214a096d05307b204b26c7cae70a362bec1678b2b14fa290450182390cae39548219223153d34ae5b1823918c2410c5d54c6184723d52096d04f025a3b02628c039006a1564513412d9002146c09687d9841e432232bc23920c504b6827823921f2454c1ab8fc9025a0ab412a44ed8b5a09041678c6109da395432b8c508053212c40c80f90051195e36489ab1e0e1f6432b4c518d9226ac32b815717de379415847d982ae2fba276c801169e146c8bb85ad0482318434c8b5b059e280c5208a7d1656395457d8b0d16922b4459b8ae7032a0bd432e87130fb21f0445f88df105e22cc6dc8a9f09da0d2c8588ab9008e1b5477e819089db0bd43ec88bd131a22fc462882f0f8220c446f83b3066613b407c86f70dea09b41378a6b1a5626e62f8855489db0bd41d98d8909da34aa415c6d50f77344c0c845ad8482200428d82cf0b5a0c9c81f83d10e921e0c415816117ea30641c582d1203e1f8413081f91a9a38cc26381050d2a2d3c23e8b5b140629f45958afb16922cdc55c8a9f0e2637644c686fa8b5b16b41ea82cf1b1e16b41ea82cf0daa02623c2cf3f07ed16b629482410ffa20041678d8f02c2045c3dd838b070e0bac0fc81fb074a314436a8f0a859f148428d85ad0c9e1e141208f6505b20e043ff82cf07ae0ec436886b50da20eac39589b88b5b16b47304d9395ba0ecc563499b8bea3d222d6cb55100215342d6851b133606ca695cbe71a562daa4f8c34123e60d224cdcecf0b5a146c2a68b5b056e09042c789f107a62cac5a48d93157236744f88087133536765a08b4f0e9629f45208a0306da2d7459b87131c2e17d42f88b6b1f1a268470687a10f460b9479f8d9d1d1a20bc4c84e1796ba2d043318b4f0e960db468e8e171e89364e1d08d929c2f2f445ae8e8d1c2d266e37089ab133534ae0b8861da35a3cfc40e839107e1186e1c8881c8483186c30e82411b961ffc1208d2a8c2f00d467142418a36185c12089f10366090436a88d49d9f146c57d4e918ffe2d42120c2410a36193c2d6c7851d21090630b851b1e9a09043c28f508483146c30b8f2f0b5a2b9c5a48b370cba2bec8628b0d0fb21e145ad85e71d9e2b4412083d71f0d3b3e17a8ece9ea33d5411e90be9e5f146c30b8f2f1e9b16b40d94f458e96198c68e843b087a29f4501894112f2155c5be80e704422e5c1a48ad09c2f2d3c59b871316821d2c3e38a7d140625b44c590910f1232240018057108e248c45a82711c2d3cbe28d861716b6179c3c285ad16922ae45738afb0fb20bbc7978d3d166d3cbe58687c70f0a1974767ccc7086a44e22d6c3d30b59385e37d8ecf142d16b62d68e169e4b47344584e4d808e3932786c23920353ba62c08ee89e17011c12c423b87ae08ea66fc35d008e337a1b5c36b04ad3bd6370902a9dcf0f5c83444f189e22a7a76dc2150d29364e6c98f788f770f540b08f0a801b07441a8800c8df71eec37d4ecf89ca3d32753d1ab0016403225ec4bd096e1902748c6d51f2d38d65a5865d1671379669f87e69b07360c72a4dbb8cca3fda158cbef00d21f9c15886909b430d8c80547bb8f761be26c7c7831ca934f611b8f549a13073c1f9441188221aba630c78321a131460b08d38988f025c1a449a598a2369c4d24c0195d22b4c1d989b995d22cb45698aa11576300458748d58efa3e5a3d8c77b13711b0611c835f0c33370c6a845e597b21044623439f8efa1c3a1c0c64f007e0e04042861d07aa058447788070ffe14a430c8387071614842f281fb073e3bd47ea8d388c3305841ea81168703193c368803f0c32186c32783810a521b02395c3651ad50e0600990bb0f0a0e02360c03f0c32186c32786c10fee405a360c78500fe11143574619807e193c31885290da21862318c3d31ec918663278619007e004c3c180988c3300fc3278c97089a01e47b28014889b1e0c22686ae8b8b23645bb411781060b4201fc03f0c9e045c365880905ae171463080130c2218640b081bf037a0e2c8ba8d4d1b410ebe72783ae8b8b193c6f281168a030efc56942d789fa14043574117807e193c08b85c50b5a0b5c04181bf22ea1e3436883808b8b1714294803f0a4e148440587b08b8b045c01f864f0b5a3f6c16b8083037e0e2c8ba81fb05bf1e3479342d7802609fc1c586d100f10b46360838a859b0b4416686b085a70b4c16b86b0822f00fc32782df010e021486485ad047e3f4201fc64f0da6045c327803f086708cc1ef437f8b8a2be2121c96f0d060c2c45e403f8486203c01f425184fa1cac38542438c9e1b44327803f06fe090c2c287cf10160d941198f270f1a0b445218dbb04a210ca1bfc2431b1e193a121c64f0da2193c01f880b022e18c4142852100f20f3c0b0838904860dfc8db8fa68487193c03c81b103760ec4316858f1ad2090a394c4550cb118c669e8630822f00fc4058fda807f193c01f86cb1c6a318408b80851a11045e01f8e35022e005c1b2820f11a9045e71a8117230600fc404864f0d96) (q (ReplayFast.packedGroup 6 0x2294455881b00ea17c421b8554914f025456d47f78fee1fe40e041998336066419948a186c6080a430c50b04122284498482b8cba1c4c6168cb0813b205404ac095100e02723d8c351153d0f6e00a90ca875b1b2478342cf85de20a2120c50b0f41027619f80958a36027432783ad0ef2025436287ba812b146c04e8381059e090432783ad11de1de44308805012a0f6c29386d10d6208cc87444d78f9a1c2a04ac8ef012a0f642508d9f09ae1ec21d6c521013a146c32786d10d82146c04e838110c2229c294882b0ff2193c120890b1faa24341b283ac9217146c04e838110c2242a486c085022a34e40e08065031634a2485cc55180120ae04e851b1056193a46dd0fb22c5229e453809d0a36193c16787f90da20262453c09d0a36193c16782410ffa1e0c00880150026223e3688c9690c31ffc04e485f95da2b5c5608d671efe49b2426c8c50ab11f6643080ca8d6f2394869409d8a4202722d6c6c30d5d169e62c8ac08aa7459c85244f195ea3074579409d8a3602742a981b30ef213c425091ef0e1e1f3422486b689e302742a982410a3606cc5958b5b059e2d5404a8ad111de39540db81b107621de45738b0d0a362bec2d6847d0936169c27887c30fb22ae2278c00b136247e45b881930172036427847d995a20bd458690b1071e46743ec8f4f1099169e2d38b36909b0e3c602830f06222f4453e8a41140636e410382051c3220fc7c788191e7608cc62588968fb30bd446b8d350ec30884383c6d50d611be65e88c05111e14da343c0b91ae113b63ab84ec8c6f2bc45548e7f151d0256477877907b202522d6c9b12159169e39691e70d0e49522a9c09d059e217c6c14029908620fc40f802901f23bc204ec09d16a9057e1ec90670022229a096c21b0d2d027609682cf0482146c04e81b3100240fc2d684fb02be1ae437c8b5c82bf146c167809d025a06cc120903f100247c41e8815f157216b427b84fb0e922bec5ad858f0aa645e4719815b0b4e2fbc8738bc28aa72d3c1e88b4116922c345958a7d14062cdc6ce871305c60aec3d1893910ea233c4d18c0f12f62a7c5be835d04423fba240c21b24d2454a0afc3a11f622fd40ad816313e243f40fd8151854a0a2204ec09d10022d3a04ec12d0a3606cc16782410f2216b404e834b21622ae41d087d90639027612082cf025a146c0d987910b5a136c5868b4115a22d245958a7d1482280c5ad815110e2235c47a894112f226844cd815f15720e8431b83a10e9633b43b08d5f1902154c65d816b013a0be484390791b5247420afcb4916822cac28d8afb1336090416787910b5a136c53e8a4114061f1c176815f127a349c4698e130aa61ae45ae8e3b07623dc483c8f7304523a7c5b58e07103a1c5420c8481116d1be64d58d8e8aa71d2c73087611d3e2dac3d087151039057e3e3899b09b61e441208e8d02be1ae45ae8e3b07623dc45bb8229044e03e471782e507df0e5c1f8415f9d1a0bb43e3899b0e9637842a9415189b61e4428d81b316822c345958b5b12da2f444c5815115720e841f7894512922efc4be8879106225840af863796ba086c4f1831d01720d8c0068a9e82bf0db428d8afb16562904501815f0ec217d40e483bd1ece38521f7cab907421e4428d8b411656266c0af8b5d0436278c18e80b906c62a7c91380f3001a2fd42ac886f07621a74755415f95721d2c1b686630a362bec5958a7d1482280c2c783ef11b6343c4be8e6116fa1d84640884f104e01d45b5890b124622d47038f0918f21ed40af8e570a6d0fbe55c83a10e96198c28d8afb07de1ed43dc90c50c6e2e3c54f86ef84360d8c18e463794fa29042c783b107763ec45fa8bf3104e09840b188ed124631e45bf83fb22090fbe55c836d0a362bec5958a7d1482280c0af8b3707de0ec431b816b0b822fbc29d88ed01722dfc10e89e28c6f1d2c2a982f905ee385c4c0897b1062268c73081751c5e1c54171839b07e1154e3a59079066200140038c81045238bc4bd89a31cc10fbe5fa815b17de251a0afc3a10e96198c53e8a4114061c4c33e81ff13c60c7405c83630a762a7c2e081d11c46268c0ba415189b61e4428d81b316822c3457d8b2b14fa29045018b5b059e09042c781510d722d742a98a9f1c76011c1d8815f1292237c7b1863682bf1aec35c8bd11d1a0bb43e38c050f22266c31b88db11ba23644b288f71ee6057c11482270d3a2134717415f8f8e30147b9897d1a1e198c4808bd10e961a9c21d83ef05c60b2431e86ef202a09ac509815f0a6d0fbe5e88e8d0f8e262c602874b0cc62dac74f881d1c0e1c5450985370c921e9465d8ba107de1be40f3830e8c6f2f4474682ed0f8e30147b89079044208a411380051c5e0a341cb82eb0a2e0c3a0a8cbd109b62d043a58b0d0a362bec5958a7d1482280c5ad8151128a2524687897d11be398467687611abe3d8c65d870716d50546586851b15f62f445ad8b2b1d1a1f1c26d8b410e9606cc1b68a7d1482280c120858f1336054433686e11c760ec431b88db1a1e25f473081750ec23a7c38a890c8c6f0bb43e38c0517a21d2c83c8c81130225ec41889a30c6d054617687c712da1e445a08a7d14062cdc8489229191203e4060882502a202aa2d6c78b0b5a39524dcc43d1371398617287170f45385673b83f705ca385271dc7fd09f645fc6c7cd8f0b61) (ReplayFast.packedGroup 6 0x2c0c5858b0115862c445828f4f0d76483c14b432f91e235cc841890d065e2b5457f8b211e9a2a8a197c32f0c99243654a8ac71ac633d2326caef15f22b046b387d30ea60052197c32f158a2b242da8f5b0f861932197cfb5152e2a4c54e87c3196e196c3e98fb70ea60cbc00a48f195322d145838af515963ed4592488f8fa61d4c58d40d790ba23b428d80d690bb1ffc62a83a1111e281442e8d47054a1514191485d90ba038c4fa488f8b9a00fa42ec18f13e92126040807f00fa004235bc3a124e5035e1d08365205e44dc18f890d01ae037c3998d8b02ce020c0db82891f6113d627a84788c5317b451245ff9aea2bca1edc4bd0a6d0ede3eb8ecc85470a8c12c409b96e21f9a03bc5b517ad01060088e54807723142ab40318fb605240e283b70bfe03c435b885c803b0bbc0a580ed01763bb442488d0802300447d28966802b00b42fe8df08023005400980111e52004c00880151e7a00744a9888f01361d4c314862d12a6004400980151e7a223c03b809b20a217cc00e83db008200ec01887ed0d721aec4e384791cca349c5df858b125e253465c8f94806318a482889530be61a6403b87ed138e25ec0184077802a004c00887d3124e146c32740318c52414464085f30026004400a83db124223c476080770fda39144e38d27177e155c01886a3172e32ac4d3492f9d8201dc5d98e5d0c5a3cf400980150022010401d86dd1ff611e44a6857f1352193c8358a66806318b431490511e7a0f6c00980150022010401d88f100623b0403b865b0cce399436e84790b1615fc4a689a9197224bc4d38bb31cb918a62ba86290ffe372a314c0150022004c29080411d82158c7d286289f6b03cc7e58fb519393ea62f48cf89997332c14b47cb896237421edc7cb07b6395479ec0150026004479e47cb8f2239542b28013002a0044020803b1f521f2c7d284789f5339542b28c289e6b17f479a4fa59016372a7a8c48f0b31018e031827d2009255e63b879f12ae0fe24eecfa51ea200fc8ff864f13ba204a7a8cf5116593e9659685190b113e7687a87ce9f2f160c62045898c5a2c3c550856b0b113e4e2b88be49f1f0b2c044825488df11bc7c94f8d8b6a17b471641a18fa606843f64f2f875e0d6c7974f87963e1ffc590454989a60c8c87d85490bbd3dfe56a8b1115fe2a8c575856918e93de61af8c388ebf12243af86f49eef299404a8a849edb17cc2f48ad5012a2b126fccdf913953d7e5658ad50ea617b43e987ec9d87367454b43af875e15d4761461b8726186a1d7c8051012203c84983ae9ebb2d642f68b1e875f0ebc4048ec30aea2c3a1d7cfd5101226d47618565100a0ebc4078f5d0a9a2a845968ad303a2190c4b08bbf00ba039c8274f5d8a9a2a847ae8b2c9c17304414b46cb958e2a544598adc8b132a847ae8ad2875f0ebc1ad89b51faa203c1d7835b1012473c69443af8d962f342ba88090d962f34402880f02763d7c2c190af1a520e04574858915a62d641d79093086a382a7afc80915a61b2c407880510122cb45e68565161e2a847aecb5921263f627a2cac1151e2bfc56b902d15dd3cbe40489dd8d9627742bc880f1e8a3cbc7a8cd2915422b4c57e8b59163e07442b685ed19fa0a5a797c52113b9382e7058e3506e5277640489dd1faa2a824eecf2f070220247d7880f1a5235cc4ee811921060744321895d178e3d445888c3115853d4608c908319f22b4a797c8091e5d3d3e58287c315d93d362da8cf89e9316d467e4f2f9faa3d147978aa09e8b203c5964f2f9c4e2c3c5ac8afd217217cc60b89c7177e277c5694ecf8be62f1460b4e279c4e429c8974eab877e2b1266bca9119ae2c0a748d0a7191d39a6342812a93bb203c4ee46e58dca2f3272bc189035a07722e2cc31077e17144e34e539c8e0bb48034e47958e17b45624e3ba03e0e1a719ccff225e1fba711caaf158e0efc5bb4e178fa21f4c58c4e158e261e826f6d13700d137863e283109b53423488a8ffc9b3f37b473f4d9d81e615ac7774c998e3a32626c7c21d00d1360e63a8ad499a308e45db4639872e0d4c1fc82e519a22d4a0e6c5b9039903de26f8639177e16e42db8ba7143e07ac14784030b2220744218e9f1226207c21f8e5301ed0a565d887a3133a0a548764d399cd22bea67acb29164a2c4c5c08cf5165d34d65798b150b6a2c8a694cb1f165a16d457e4ce38c26410264bc66b1201320e36986c098b33a445a94c4d9c8e14f2625cbd9094d30b60de86249803209c48b85570aaa338c002844097e701a45f78d548c572bf45878b1f0b6a3132312c625012a18aa538cb4f16822df45a44a118a7616d458f49f18d8e1a3a4d8c35f136200fc7138365157a2b5457f836915462bac1c78be10a422c424d8c36506be2b541b4834b1642251c59789ab90162d624a3cabd05da2a8c57f8a49141618b40e885b520d615b45ac910117ae24f45e888090bde234c418895f16a6384c3cf8c7f2479242e615903b0b0a15d43278aff165e2c447658b208beb17d40738abd15d60e3c1778aa30c5a193c57f8c83180e0ec411c83468beb2af4575838f05de17d428d8afe8beb2a8c5388a108be32b54551835103a203cc5428a4910122d4c4858aeb116631d446e88d90be217d443b88f702521e7c826490d863e3ea406f82b300d1242e28d803e8f571eac3f34437845a))) (q (ReplayFast.packedGroup 6 0x26162968e9310162cbc39591010b6a2c8401f85f48e573a4c5ef80d71efe0ebe1d78fd50dd2413c82982391f9206ec10b83e11a620b7439586b4860f2efc33688090ffe202c34c865b130a0c1c5a987d3117a27641af8365159e0bb455b49d996a6163c2968bdf1616159c64e8c5501ce378c54e834303a20ec43218c110e09261632d87ff101614b43f189b117be2c44693852d130a14ec20e8417004e2efc2c78b810aaa10d462e89d91b8a162c57580d72201317652488bd0146207c53f82fb157a035c5754b819a4e14b44c2853b01722a1420f8417004e2efc4b78bdf1622155421a89d90b162a8c8808321018a07fc4a1884293b31ba46158477008e428a4c2d08b13622f7a3f1c65b083a107c013897b0fa6354c3a989ad117a468c3f681ed138a272447f898b1a1e166c2cb8ed50152139440f88b1123a123c3898459174e31a45d64307964627cc5348a2f16522c945978efb0f86196c35d87530fda271c4e289c9139a25bc4bd88bd11fe343c41889ad1aa607b43e583030b2e100c2728819103e24a448e8307083e142c70a848e860f1aec4158ebf0e3a123a181c1ed0d76196c3e185bb0b7a0a544218f21062e1a04876830706050a5635d92290e3e0a523e5c2f305fa2abc06b8adc860707b487682ed0606225411545dd90161ffc57885ed15fd0d3e1b28bde83d30e042d985dd01ae1ffc3f181e915522abc5568abd0bda3f5c62a832f99b22a220f4c32f070217743ff85b3130a1f1c4ec8a2f16262e0459781e9111a2a541a980c70f96271c4e68d27119a2364418853b0aca30ac7238e5305da0efc1a78f4301d622f47b9881704422edc59247cb93b20e042ee88090ffe0cbc0f48b2f16522c4c5c0854d18ba30ac72383bf0fde1d243a98e99164907a6197888d130a0e044ec8b130bba1ffc597880916522e044f98a2f0f8e16cc54a80c7197e2b1c17685c518623ca407589c7138a24cc46488bd11fe14fc1a781e90b2e0ffc33a87ca997f314c19749d9930a0cbc1c085dd0ffe202406b85b3197e340c67a8f4f070216cc2ee80d710120cbc4c28cbf0ffe340c67a87d31b9229cc50a89d90fa61f1c2a6857517be30ac1a591fb1a1a0bb42e289c7138a334c45e88ff03de165c2cd8407033e02946f980fe9b9324cc5e38575185634366188fa49a072c845518353128e314c56a4cf58bda2c6c54980c70bda0d4c0e8856d145627bc2fc87c70aea30ac7238eab05da301c1cc83970a7624f45e8883112be1e7c91e4cbf911a0cba4c2c32f111a2bc41c08aef0bba1ffc57f880915f20cbc2d98985151e0d4c57881d10bda1f4c4f38a5d144628c42ba85090a0e30ac56083bf052e17144e680ef1062368c79e83f6930b0e04577895d178e0a5c6298ac0865f0e042ee87e30ffe202406b85b31ae6315484191011fb60cbc5788aef1fb22a3a197cd7306da3d3c1978b031b922a5465f8933178e320c67a432f865e38b4548432f8fa61f1c1b68fe7138e27144e58d27177e23fc4b28cbf17ce284c7468d3b18a215542cd8597153a3ccc25e832f1a1a340c4c28cb29fcf3b847ad83b1077e38b47d28a9d06be35443a98a989fb7420c5448aaf155a3f660e886431faf257c4ae88ff178e3d4a7e8c389070a06dc1f14fcd8ea63b82681c7d30ace3e2c3e389c7138a272c6938bbf11fe259469d8a131e6624162cd85971ed2340c320814d09ba24126e4c7c71ae628bc4f98b1317022b1c5948b03165e1714176834d1e6a3ca41df8fb7186203ec07c81ef1192271470988ff0b36165c0a684071b913e965528e2d15153e564b68bd124bd3d3e5568b131c5a2a4a1e9c3d507a601027a6c78112993cf61cc8f3e9e530efc5e38b750fde3dc43a4875304423c9c5924f0d97be35ca1a7c2ed069d3c2e14283889e03199448049a5a092020c4d242a38a3e147403e842f1de9083610682a3227d3b0611e8a430d61396e739851f0a3a01f410a86c71cb539ce8638e731d813bb6551874d15353b06292852300fa1b545b24e738896431a738c5ed15e1399659d8b230bda2c5272ec6b107be1e3272ac5291bff149c03e4081958a16d4563407f9b5a1fb203ec07d010201fc0204dd784721b3c7714dcb8eee1dd40204d758bfa2c7a5ebc44914692b7e3ea87db16220254580436b9e160daa533cad905ea2b0a502cccf1eb526ce1ac8dfe9353088441d49a79eb62ee40164177840a1f14001800f061e05dc6eb496790360ff429e495387ae0f647868040929b188430f8040925f1fb416387f0924f1b84610492195aa3b84561490d86ca26ca485cacf15921aec56548f187b20102447d27715f121765828e7315bd21266a38545204d1ade04383e281af035c05886b68e0b1fcc44787f08d6f0e844fa464d8ad633e2197cf670b6a3b2c681859b0b2e137c0a684031e9621fa06bc8090ffe202c62a83a110ba23b438880d707021adc1b2831d063e02e4071922717fe0e241c38703050a1c141d88849065e0f3c11785230826420c78086230a06088412482390a0a19345a28b1715ea39c44788b248c9b35cc326890d15fe2cbc5908b3b121616d43e18f88921b243458d8b2915f223c64788f5a921b1d4c65b87f315e62c8c58a88f193962594765464d96162c4465b8b04865f0ec40ff83810c9a1f2429184130d5e0cba326c1ff1a2a148c197c8f1065e) (q (ReplayFast.packedGroup 6 0x3bc4478a31153a15b45a887c7156e2d3c06b8ae50f862cd43ff8b53178a2bfc2da8b1b06ca33a40c84bc5911e03bc5a787c7156e2d445188a9d0ada1ffc3278b1b0b6a2a7406b8ae516a62bfe7de8a249463223c07787c7156e2d3c3e192411669223e07787c3111e2cdc40490ae93a31ed488c8cd4911f223c870813b16a9223e44780ef0f8e202455c49478db21a3a447c21b0e6e215231bc5b30b3517763db87b50e2e09a437b454981b214ae1ac831e86cf15243f34319812a330206ac0950d221a4c39f8bef0816002c06a844b0a55035606a8322850f1d0486740ef95f603bc870813b215d03be57d80ef10122be207bc7ff21c103be0778aff24f22bea077c0ef15f61b4c57d80ef01ee0a1c57b874d0f721ed418c8575176e33445e6822108c62b0207bcafd15f6202c1b38d2d01ee271c5df88d915da2bc42f98afb01de1ee462a8a8f2106330c2aa8ac1086a2d8a1b3cafd01ee271c46c8afb0fd203bc06b8dc481ef2bec1438af70e9a03bc3da8cff19621fbc56b83bf07022b0457785fd0bda2bb457885731016438485786c5185d03be57d80ef215e20240778af515e62be435d82870bfe223c8578d2d01ae2b5c3278aef15ee279c52e8a230f721ed43ff880b0bba2bfc5128af11b5211641dc8367138e27141718a5b11fe262c5d380f718d103be0778f790b0a0a1c57a8637111e2be40778f790aca0d7c3278aef15ee1ed45788afd0ffe177457f8cb1139627344b288310d46251c84682211b562bb400a80e71955251e55489e714460b547fd8a8e8d471b7c240463781de0d7c36f880920164382077c31b21c2202462a831b21c22aa457c880b15e22b041a6828715ea223c3278aef15ee279c52e8a230f6e1ed454781d10ffe17744a386371fe217141df8ad7138a27340778d1703d2262c418838d07323e6c1fb87e71e7e1c443af431b86ca086c18d44f19b1e0c72143c28715f90c6e36f831b1872135e2348692875703bc79f4287850e1ffc404880b15fe2be41d587490ea62bd43688e990d621abc21a84f11a5a2e6c39682191462135a278caf115da17cc06b8fd515ae420c5e28a248757202c578880915f21ffc57f89e714ba288c3db84f10e222dc4396816b15e634b406b8ad719fe271c4e489cd11b225ec6878dc50c9e2bd45778d530d7631741b285dd04421e8c7068bdf05c23cfc57683ab039227440788a8e89e31ffc57f880b09e233cc01f8ad719fe1a8c31b8d2c99e713c435c87ff15fe202c14387b515de17743f686a31a5a2e6c3478cf5188a28c404384fb24891a8e4e288ff138e23644048af90ffe035c6868dc515e61aec57a44f190162bc44048af90ffe2bfc14389e714ba288c3db87b50d46141c2848cf301ae46ac56b85b319fe271c4e289c911b225ec47f8d0f1a1a2bcc6e2864f15ea13c457785dd14de166c681814b0292100c79f8eb91d65371656b8fd506ca0ebc5ef926c9a071ed46814d0d850e46ac2d980d70f6a1b745cd925d228a2bbc23e8d038bba165a679c80b0ffe2bfc1438d2d146218dc56b46a38ffe2bfc405828719e634b455486dd17361a3c21486a319ea18dc5ec84a5007e2b5a31bc3b919fe273441892390c6d33d68a28a31a03e07a473346a390162bc44048af90ffe2bfc14387b70f6a193c57a8aef0bba1fb44e389c9139627344bd8d0f12ca20c435187a704420b841d58a8f1d0228c456b85b3203e399a679caf101ae46ac56b85b319fe272c4b2836517be2bb461384b886cf33cc67f43198da630fa143c28715fa019403383671a5a1ba439980d715ae2bcc3278aef15ea33d48a284c909321f9c3ff88090bba0c6457f8af9144a1f3c1dc89c70aea162c2958cb711b202d41108bb324d933d657e806500ce0d9c696836518aa3d621b3c6dd17e50a1e57e806700ca0a1c3628bf2850f1ccc3dc87b51a5a035c4058ad715e20a1c264849909361f9c57787ff071a177457f8a250772271c4e288d911ca0dd41308cf50c7201f405a80b11a060c841a5835b06ce3d12681cad70632413c749926c99eb08cc10781fc850f1ccc06b8ad700ce01943dc87b5050e45143868709002e458c13087490ef20e3457f83b922561fba27ec7b7195906f627e81bd00811dce42688be8d57006c00b8c090d561a423b8c7710ee6010265fc7c313f20c4c007830d05e60e647904c8f8b0a204a62ec6bb0eaa469c3d04c118cb6198411646b7810a1ada20dc81b08362072505c2f51e26323a4ecc70b09f61c324e1c5230a422616385870f09961292395c443186118e6292852300f917d62aa85590bd2270a2f8c08521e10c1e58880d70c5a3dfc2f88d72803f1ba41838aff0afe1f3c00f8abd060e2bfc81d8ad510122d4c28c880b06d22a8c28d8b2f03a22c44079856b069a0bb45248a0b164235cc6ce8cf912922efc2dc88df106225847788f630c72496a183c52d136214b400f880b165e0c1c327803f1d2617d2183cbdf003e202c6b98984803f007c6708afe803f202c597836517be2c4406b852d0ace0c1c6b9801f1d260ebc2f8430786ca2f7c588880b165e159c296880916a6035c374872b0c9e2d1459085b518aa2a8c7bf81d10902190c59d89610f861aec69383070a6d261629689850c9e202c62a89d89703162c02386e9215635a400c8e11010a114c23c49d996422cbc2da852d2201) (ReplayFast.packedGroup 6 0xa6c1d486891692223c0748b2b0f22027458e8d3915a2177454f911d1f522c341a881d102d629045018a7d0f6e1ed418d89e3102a43ec05c81810c7203544768bf5071242ec38883b104c2136c37b898d1322264c693887312ca20c429c81250c920fdc25b83aa8d130ea487d8e668637030c5a4831b01861b848bb45dd86c6462a18dc0c301de45dc5aa87c715720a6c1d4831b111e03545688ae7076605ac0748791013a34e458e8b2b1e0e1a4c38884170bba17ac2f78da115a22cac5208a0314fa2a7c88e81d106a20c8c05c8539181624f42848b468bbb03bc07480c3111e1e448bb87c71572027469c8b1d1656228454f911d03a2177206ac7490e962d0436480d50d5d177606180e9165629045018a7d0f6e190c6e6895c8637030c074888f050f1e4440a4165918e2642074c0c301de2d543e38ab922ee03a45738165063623b20b2c0c316aa03bc3e38ab922ee03a457383a1111e200c5ab816516921d343db87b50e221cfc3a082870d1a0c8c3c38bf507120ec41308f61231a1bda143c0c316aa03bc3e38ab922ee03a457387df17de0e840b28b4910062d5c4478287131e27247b083b117ea056c3448b1d0d2627f410a863916190a1e0618b5522ee03bc3e38ab901d22b9c3ef87110742223c4018b5702ca2d243a687b70f6a1bdc13083890d122d7a074c28701de030c3e38ab922ee03a410d869481d303a414dc0ef01861f1c55c821b22ed03a60619177050e03bc3e38ab90d26342c0618b5513a2200c5ab8b4105362c740618b5522ee2fbc388888f10062d5c0b28b490e9a1edc52b8cad01d2271229ac6b902590a1e0618b5513a20a1c06187fb163a105c44780ef01862d544018b5702ca2d243a68a41140629f43db87b519fe32b44e287170e2a23fc4c586ff04da14d42d0859f0c0618044ea4535818605945a487b50f6e223c5aa917710062d5c3a6898b0dfe09b41378a41140629f43c88149028a376c41f8897109610d426d843916821b1c49d428781861fec58e853502ca2d24241848b16aa0a1c6a2888f10062d5c3a68a41140629f43dc87b513a23d844e288e513161774426826f1bb632941bb49d190060ee45ab484d81862d543dc87b5194a0dd229ac0c302ca2d244478b5522ee200c5ab874d0e222fbc346924f01d305ac06180ef02ca2d2424184890916223c3e38ab916aa200c5ab874d1482280c53e87b90f6e1ed447f898b0bba1bdc41f826f04da20646ed884b0c06166c29a80ab01d203d454f8ad101b243da3fdc0c316aa223c8bb880316ae05945a4874d19fe271c46c87fb0fc21a3407780c316aa148458691770f8e2ae44018b570f72454c5688cc311422a7a3fdc0ef01861f1c55c8b5522ee0a1c6a2842d23550a1e07787c701862ae45aa828722ed0c6e6a282878dc20a1a0b2c0ef01861f1c55c8b5522ee1cb43708f068187030c857880b01de1f0c0618d2d215e035c59181650c9e34d43ff8b3b1cca0c6c351cc55152d0c6e3e1856d13a1059607787c3018642bc0b287ff1675059607780c30f862c8c6968fd5152e15b436890af01ae05941ad8c2f0aea473c8448d3513a1059654b8b2315923ed41a78b0482bf1ee43da837706ea392c0a7887f1102207c133882481ef37e451240c382be03dc07787c702be05940618fff1511030e18d80ef0f8e057c55e816501861a8c55785ed0a422ab218dc15f21c203bc3e3856d1099030e07787c702be0594870888f0f221fec55680c3101636ac18d8a9d84962eda3fdc0ef0f8e057c87087fb0b6a21364058aae8ff7057c870880b02be03bc3e38abd02ca223c3c887b5155e0744321895d178e1fb43a48e6b1c811e165558db70be6025455e46a382be202c870416581de1f1c0af8aab0d462a242b490e1111e1e443da880b0ffe2abc55e81d11f6a17cc55281650c9e39045568f490fd91a8e0af90e101de1f1c4058aaf0ffe2af427a80ef0f8e2aac3278aad111e1e4472083690f6a18b42b3801501ce2e0227ac3691d25059636f86c082bf1b740b283650436315461c860f1b5633a45878b2d0aca31545508365111e1e443da881303a202543158b1f1a5225844af85e9177e23fc67c85551dde165c569843501ce11f48a98bf11dce0ab43fc87fb02be097c2368502855f0d9410d83ad04be0abc27a44f78f9e15cc40944f584363ce20b2c16506ca36aa088c4f508f2158c0428110863715d436e8cdb089639ac27b8478860f3e7c2cb41658dbe120492083070fd2202c06b888f0f2203bc3dc87b52106213471386a30be6305c4e389cb139a2efc4b2883118a232742aa8f691ece059461b843506361b145f686b3050e088416d82eb153a334c54584ef03a235043c24a9d8d8a0d2c5f1821b1a1611a412f46a38fd2389c3c887b50d962b7435188d9086a271c85a8cff0e922fb2426cac301ae2b6418383c5111e202c5818a9121061fa43c880ef0f6a213432790b51ae62c044e585b512ca335a426c0d715b20f14362884d16121cb45cd925d0d1e45145ec8c44909b0d440e887b90f6a1d347b0883b139a088441883f705c20d945e446a3952a1b2c56388dd01e62132183c80b0d461ffc597908b24820c1a518c3a917dd223e4478b4f16a248344478b51169e18b45188bc5153a2c6a5e2c0950a42423a54ec5ed0ffe2d4a518c88f01de2d3c3e18b350dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a223c0230a5a0274013853c81cb146429286390a46157c1a283430476302484e906d01ca3d641ecc4470aee158a072c6390abe0d0c84e85f507b214941e885191b56039450481dd0c3e15dc09a461f812a2c7457d8ab915ce2cac54f838f05de20a22fac55f068614941e883450c7208ec836909d0762148c60485190c3e0c742fa461f8abe0d1431c823b20da0d0c84e83d1076214942918c090a32063419085f59b562bec55c8ae71412111c5958563192615dc54f455f8abe18e428c810919d230e4087809d0a46149454f8afb1572187c2fa8ae68c3f025419383d1136e27522fac353018e025458e838f05de0c445aa88d1105e41ac4018b2a8b8f158c310861f0a7115ce7d78b59241214043f744f78b6a2e720d3c72d034e2d52231c04716d1069e009872f0e5a04ec15181a708c613dc7d78abb163e2c3c5ac85fd0b0a3de42808ad30b8a00ec07381d91ad113de396801302760a8c0d3880708c72bf42088d2915762cb45879239243d069e15186df0276004c397816b0e5a1c9461f84631a52281c5a88a4515022aec58f8afd165a2a842b6906b127a2f4443c883112be13341a9802b1c5a19242ba8c2b034e17ac2848ad31e7e255a231c6df187e0a8c04e813b00261cb439288070ae63ebc27b8f79136218e41088abb16862b4c9048aa10a020bb423187ef04422ebc0fe838f050a2ba22d7c7ed144a436a0bfc18902fe3c2a01dcb1f15a62bf48868aa1161e237407985690bfa00ea294caa315e914062808b58899b1334596451f8ad63ea2208cb0f165a17a458f43df8a3e147403e439f8bfa0efc561423d977e17d2009c72d0e4a004c208415791aa2a9a009cabd0a5237fc0098ae30e5e055c28d864f0d8a16bc1cf877b207a0f7a009c7310b8e1cbc28d864f0d8a2c842d884a10e0234445f6823d0b0a07dc009869303aa1ca2590c6110c1a16ac1cfc01105030a041cf423d847a3d52571cb21157b1cb45aa4aa780821dec04c4a098ae2338a4f2c5a11cf6123a4d4c51d0bb2351c39a912704f6276425248db9d42271a3c6c59b0b2e05b41ff8b788bcb1f4c39543a987520c7a0dfc6d1089630543598749135101e60df80788b13112c64f86388a4f241c48788ad1096015c5d685ef14dd038e01f80e28823025440943a78b122cb2166c3bf157906465638f6d1585042e2c183691a29038e04a8b58807f146c0718b7f032200fc1d38410807f146c3278095007e1b4c166810b0d823b92166c095003d042e07185c918aa0254404851b007e485427f810b15c6296456b8a8d15ba2794553856d1bb214844e38ff315b1042e07185c918aa0254404851b007e13fc4e183b90a42485404e82cd138a27346028901106231f432e810b1cfe2a6a27fd23316a51046293852911b6084c03e40e398aa14a407142df95ae2a3456e8abf1f6a2b62166cf61224509fe1af8d1481c7038c0c8c8090a36193c362809503221b14108843304662e9477a8f2708b61e34166825881c7202428d864f01c6025440582df17fe1f9c0c185b10a42149c504807d22e609fa16fc80b01c6202428d864f0da6025401f852108220644219823305bd125e0328bff2355104604a8083141232ba071c8090a36193c04a803f0bca1f9c27f841100ca125c69f80e300fa0d945b044ff8a3613fa2f2c8090a36193c04a84cb0da210462f284111895179627d878d240e020c2f249c3938602548618b218a360e024e1cb210ffe270a59dc64719ee32e24e1c9c316952c8670b8b4d0fae2c82597c041020e158a4eac38b20260e12414d06b17aa20a224ed22b093a2a924e1c7d7163d1dfe5508ad315762cb457e8ed915d114e631c8281138511463bf8781008109fe1198f26849f42742288ca083f7148c629824f12361b7c23287e917be091c13f83dd05b2482c0fd8c431fa109fe1278bdf048e314c36f863903f609fc6428690849f314c127863904ff246c1a785391dca1464404864f0dbe30fc405809d04222e6c18d827f08ca441c71989c71a4e22f43318aa28a731b7c61f851918de246c327880b15521ffc29c44a98bda3572232c7ff003d09fe5938a9b16322ad42da8e2d0bda1ffc5a6424f81ae1464404891b0c9e1b7c61f880b0a4a01f410881fd049e2e6c349869104c2022413f8bdf0aea2fcc21687110fc209643ff89b10952116c23285e1220e385c4e880410a06179c34589c7138a349c4c589d51546076c5938a9b163241ac55a4aa395322c5c592906b1565275657a81db15ed27460aa8d91070e06ec2b1491b88962e9431c488fa0da45ca426c48920391fee3e282ef117d1d161d98a0a8e8339c457746899c4e2b645818a9115562b0c6cf8c308ca32bac6c18aa28a8b16d4665453995e22b5c1c78f4489cf0ee456d43ab955a3d6c555436795562abc6db8c751511042e7218ab0807b042c01e431ba06a2b8c3ed8b1885372b3459382971631060604e8ad715da2b04850865081df202c56e40e989ce09c445a891b00ea180c81940d58db21d12061c09d0a8a1f9a04ec0c301de45dc5aa87c715720a6c04e83a917de0604005409d81de1f1c0618ab9013a0a6c8a9409d911e1e44061917716aa03bc3e38ab901d2027414d80d517de0c6c1b38694863703bc06187c715722d540059177053603545f78181885a1a5206ac0c301de45dc5aa87c71572) (ReplayFast.packedGroup 6 0xb5e14e905b0ce501e616b80788ce719cc76f4a638802165c2aa84b114c613942118dfd088133c61ae809699d3141c2f5864099c73f3c31c44f78bde13da275c43f09ca13ac2cb4cdb8cc20bec45d43ff904a210c440881f07fe3caa66ac01b17d90e7e3f6839f0fdd308e6648afd154214045698b0f0fde03cc2b489c7002a236458f88b31845334609f859a999720ac3f189c699933ebc1c09102873f0e7c7554cc18a2610b423d4c8f991e30ba657cd3b0ace105c32092370aa9325e5cd872d228a1a3c622842d0852021c2f18bec98b33f841ef4c39836e005a5f6c70b0e1a13ec2524bbd94861e3a5a9cd75161d2ba657487a696330e144d5c3cf079a0102379c62d102518c6535859685370d9461c40e381e203b45b6408b8536022c40389aa8117022c14d80e325062c42312c9531a410dfe04380830c4a18c2071c08b06fe0a6c5a980e30de62c643ff903b17072cb474b8aa108222bf46948cc515762d164a9905296330a6c00fc01f16b12bfe3ff8b1e8de71bcc14d8464949715547ee89408de71d245a9837f0116270c5a58a07148a2b4c58f8411149619b45f68f55086a2bfc04e8e4f15fa34a42aa8bbd12822f4447f85370b36165c25880a109161bcc6e882f7198d2bfe21783df03ee1a4a525c08b08222cb41bf89c31c6a292c2bf8aff0ad631045504aff96722b4c53a82ed0f8a240462a89411c0529d66708aba94972c7c5698b2d15fa34a45258abb1faa147c5504a4b95a62e0c51dcc55154111ae58287c51555022e045837f86fe0a6c5a287ff14950dfe62c829b8fd20a6c78c8b5106fe2b3c6578b0b10162b94235474d8e9230521bfd10704fe15fc1bf44bd9d0618a21bfcb5305362d4401f8b190fd23c641bf84bd01ae30bc077880b0aca11ac2da85ed15fd12f63f48e3f05362d4401f8b1906fe3c644058f8d08d50a6e3a6829b1695119e5a38bb909dd0a6e3a687e90536202c23584671dda40ec5668ae50a322c22233d10702160a6e01f8b190eb21d6c3a691070fd2270c04e837f192e202c2358caf16123a5c2b385b50bda29d451d829b159a119c4e389c5139615144d38bbf11fe259425e8f3301f636bc2cb4caf8116441a64bc03f16320dfc3a691070fd2270c776880b08d648142f685b50ada190c4ae8bc7190641f258ccb1b0e9a2c62626c96d17a231343404b5396a61b448834b53992e1ffc5a94ca59e322c6c5948b0b156e2b3c6978d9c971f2ab45448aa51b3a33245c74b5396a61b445a2d1811689325e3688a4b9686292c5a84c85a4122d0a63ec7d10e9a3032631c6d518c5317609e859e98a33f346668d529897123c2cb4c438daa306a611c38101dd308658d8f1920d62ada5f1cfaf0b8927b63ab89ec85bb0b748844bc990122ce25ceca93018e2bba5b2c80915a52bae130838895d333c477046a58786361a162c6a5058a1a82570c3591e35034e0698136822f0f3c08b4add8d9e08e435a4ad9999e312256bc0c713a92a7617b8c96951b2d9431c41a58c0e0692059c0b3036a005a059c0b3036a00623b3cc230ece3dd2453c0ef15cd0b7e30183c30fe104462ba903881df03bc55f8c8315c103be57086d115d236c45468ad702222b6445380ee82230b7c6d8832724ea2b84405857508962a7408842df9b620c9c56e87cf10161ffc575857505bd2b765748b9d151a2b5c28c8ad910162b744538bc8973b042c57048a795ca147c4534adb8376044a56bce4924a62bac56e8adb15ae2e74546903b0a322f8c55f4b9d95c22b6c0858ad695b72e742da8c2115b530fe2fc8edc9843315404a8aeb15c21484316852d19060b7a093c52d013a049a342c52d013a03b405e81278a7a1a140934bf78c0a2fda5bfc5ed19fa2dfa604c6dd1841156e073855c805f35744e38bbf12f6156c0178c0295c3494c93a8ae0976f0d7c7ce4ae1976e2b8428d8ada97c72b64572cfcb186a15ac2f98d6295c32ba4570880b176e315456e8a8d0ad6146456c4ae195d203bc57587d30bda2b8457287530fda271c5df8bb718aa2a3428c8ad919722f2681d8abe976f2b5c3278adb24a62bac6d68c55151a2edc7248add0b6a17b40e8864312ba2f1c93a85ae978b17b42da86bb1f9a271c69387e30a6d2ede62a8a8d15ae15b45cece4915b92dfe6d685ed0b5d2c865bf8ae886372c8418d4b7f90162b9a5b4c2390691229e4538aea96c3108c6bb850c948f08646a24215948e08541ef4b4d8c2a041c7c94b478786352a59dc75b07821fba0e3c5f9038d2c8604a90c295c70bcc0608312957b22ac116441b8f8a38e433e867b040a106a37dc6fb0dfa1d443a78eb0954f08fc1ef49d59cd214ea14fc035053d26e68d18eb28f1b008c3c649b78f8a377a14ac05505291be63e186f8873b1f0c1ce49b19df63ca2344c7e90d110ebe81d83ae8aa7154c57042438f8a090a41bc7c7106d26a63f4917a9053159c767475f8ad62cea398c65b18b91cbe1938e908e4b46fc63e4621813a444230fc6630ebd17d62b389b8801b15ac006411782ba045a2afc6bb245105660ac89a889db1aec27645258a36473a0b3c7790e1105668e28e5480fb056403e415d82ba01f2067c0cf00f9034e069807c81a3034403e416382c601f205bc0b700f902c6058807c815f02bc03e40b5816a01f200cc01902cd045600c8114802f005c0b34113802e)) (q (ReplayFast.packedGroup 6 0x259e01989668c37012430d4303806601241814ae98092326256dc03300923e520bbc04902ed057e019804902bd2a160248033197d0686019804903411dae02480330ed5255e0198956950300cc0248c0094fb00cc0248f20886f00cc0248436805300cc02480288c3b00cc30e4a798066012471746f9809200cc37c4175806605d230bc0490c2d29b60248c7294d300cc0249248936f00cc4db429f80920a7a4dcc049137129960198dd09197012401988ca94c3012475442d580660b5252ec04918752966024803324450e76019839c94ab00cc0248f3e94a300cc8374a4d809200cc70c45c38092170a524c04900664502522c049181d29060198049235d182602480330c1128fe01980491bb528f60198f3a946f00cc0248f56946701240198de8935f012401989ae873701241cd4a2f806601246e641a9806601240d44a2b809200cc7824a27806601246a74a23809232ea510c0491c0d28760198e38943300cc0248e3c942b00cc74f49f7806601246e048238066208a004c033001120860198820903700cc40d49a5809200cc6fa481f8066207a40cc03310312606019804916d5213e0198049109d212e02480331095209e0198049104d21160198049108901d6019804900e920960248824908f012442340578092015a421c04910852076024881c907f012441f490b8066374a40bc033102d23e6019804918d123be0248b9691bb01245b9486f95ca2a223c2c56717891dbe56789e11592242c02480330f8a196c3a987d31f9a271c4e4896f12f622f453f8d0f0abe32041798e0d16f10bfe01982fe89933eac2648cd486830d1456d83408ca3194458846ab96ca2b3a30ac8bb0c2728fc57341578daa055a19ac6130c2a0102019c033148100e635586b2806f1b5401ac44b151900ce0198b6711de289c01a8039006e292404a8a2b13ee157201bc76f145e00cc5b388ef134a289a019c86f11de289c3c28a37006e00d401c88f9143a1dbc5178033142a3f5450c82ed069a0cd446e88c5149a29242f9855c806700cc01a81d106a215ac09448f98ede40ec3c28a370da228bc47c8a1906b618945b680d7075d23e681d8a2310de1e1451b803500563a5c50a48ef91de148451548ef948a1ffc524876f145e1e1451b80350fa617b4368834f143217142c48a1c91b70d7447c47859482236c513803714a228cc5268a4911de1e1451e8d531302237c7f18c53143923be50c88ef149a29245288a33006e1d4c6a98a4512fa035c4e48cff1441294646d8a2703f62912526c7ff1489236e46d8a4493ef17f42f4801f100e28ba46dca41101228f44fb8a2b0a9a00d401c880b0ffe29246b988db1f9927de520876f012a292451785f313ee25145df897d138e23bc01b80390ea63fe435349f7812a292451789a58be600d401c855c91df28f43c2c80914891dbe4058a448ebb1b1c22586b30d2607dc31c46ad85ee27da2c6caed0b6a2c0a267c23920a60d5c6e144718eba296c2018cac88271e14557424d87aa0e1c1c285171ab605740aa8b710e12364440187ff0ede1d2413e81b5027a23bc04a8195163a1f9c5958b41169e2dc403483fb0dd616cc6a384cf09a6027457d863908262c345ad86ad134a2b440498349068616341268470934b01242f48a03148201a42568841166e196c68e843d134a13b44928b6b172e240c2ab848f128223fc2cc49a5809217a44bc897f12f62f4447f8965134616647b38175091e246464c48418dc22fca356c6b90d1e2d7228bc28504fa05740aa849900d10a6e041808516323f42049c35d0685024658d88091639023e5b781910fd90236175851680df0e7c1c08e3280db1ab44d2406b8bd215ac6c0404d965a2c7c5698aa10a3e2c3a010c04900423adc022404b80920084019884080932a0404780490a362992024ca7d1a06024c526808f14fa202453c808d14c201ac036804b00de01240268a5918ae1f4c2fe80910d7615fc81d8a6d14aa0a6c07985c514a1024e0478a7d101229e41b4858301262a14751809081271ffc53e4091811a2984035806d009601bc024804d14b2315c048809315d1023e53e8d0b14a2035c52c864f14ca2974404808d14c2023c5f48a690b6a159c5bf8d029a1729f452c864f14ca2974404808d14c2024c1808d0b018e29345f4836914d234bc2b38ecb12c22efc74d8b809a1729f452c864f14ca023452e809d14c2024c5f48a690b6a159c7c48eca97d3202c53e408d94b229f469f834b06ca0da45288a4d150214643278a65011a342a52cca811a1a29f469c880b1a2a29a42b28be914a2035c52c83b90faa352c5ef8a609a97023c0498d2f1b36305a5f4ca7d1a72352c52e8be906a631545264d4b936a29f25f4ca7d1a7234542b2880b14d2343404780931a7e2984697864712c225a45df8831193a46b407383bf17d2295269fcbdf14f934e66868a7d0122023c1a5836506d20d7c5288a4d14aa0efc17683f711ee23646618f711e822982686cd0d14f901f603e806899e30d0467883489a5f17a42f98f769a5b08243404d218fa21fc268bcfe515af083c1ef408d811a023c04e8a5d0b6a15b456b4ae98ea62ba2688c3bf14ad343654287ff1501342e4058a689a071ffc54240439736325c021919699f3043c82e4cf5963e36145874cf39ef6190a5b6cf2f102519ce5208a0316d9) (q (ReplayFast.packedGroup 6 0x1e7c3248b651429150e063854124c62c522a0cf8702572c7c09586df24dd145610d926a825707ec0958b17160248e4362880b16262a4c57286c1158904ae5568b010fd2202c6b98b13101219b428a8ac506be3de42a08a930256271c68c870515de0ec46ee8ca282572a4c1a981d10aca349c4398bbf1a322bbc5ce8cc51e2204ac2df8f331079150628a8ffb158914564058b0116262b9491c8a9289d31d44426442f831e0ea2164c1ed03e20b221f0c84f062e08aa154c26d04d221320cec057121d030e0ce809d01860a8c86640c38552030a0cec0c3033a3e5c04e433f98ae123a0cec0c30552030c4058c0f0186067404e4287a27a0f820cec519207608f20afc847132e1c82091c3b51099030e0618c0f2261030e23e809d16aa030c5a7880116ae05bc0058caf153e1cf46398b0c81872d5406186a10139030e5aa819d01860a1c5958ccf153e07442178b1d08fa02743f391ab11da0e34215851909b22c345bc89bf206e1414287835707ae191c1a1896101ce2efc77740c3813a345c1438547166e2d542178b1d01862a7c595809d0a322c345bc89bf0a2a2b44091854307bd048e5a0815f09d21c4404e80b901be2dc40918045106a0cfc0e6896112c62efc15d894f10950cfe022883516822d243a584830f22057c3da80210a8239844a289a31342253c4bd898b109629c415f8ba682472d045a4874b0906122c568815f09d207443c88a03067e07342a08875128a048c4a780e714aa2f6c3d1822113461d0e4bd8a708a832d045a4874b0f22280c0af87b51a1e25f44c782bb1cc229c45d3883f03d6228c115433f96822d243a587911406057c3da896112be258c439897b13160aec0918a71174e07ac0714287867e06762a38b55050e027431680c316822d5c59b842f163a280c0af847d1a2e2a7c0ce87110a8212be3a985fd1dc2271c4e489cb12f612bc4d6419d8ba646ac215819c895f100c2728d0f0ea61e8c15d87a105ca12bc285892912562444425881d087e04fc0e283c301e2220a350c84907bd151e3508b548a87083c87c45418a322c32061c6d5018511ae1e88c47183110be28d809c82cf186c1bb40c38186059c7d188f101850a9e3bd870e82cf059c60790cc847b11ac153823d0ffe007c43787c516962a5a154cce10139059e0618c8302cd0a9e59187c5155d059e04e80c30afe059a11ecac90f8a2a920b3c167047a030a145cb151d862b2211ec7ff003e027428c880b02162f34235893f0f8a21bc5574167813a10bc11e40c3818644c40b3823d813a1a4c10883de82cf030c54a913081872d5404e83df0a8e059c0058323204a030c03482a9046607f20b3c09d07be08cc033809d07be151c76085430a32146c23e8b550d422cdc0fe816f02ce1ccc11e828b0a82278a0b3c16f0bb21f9c47684d9054e144c0b38814847b02742ec854b01ba2d3c35984350d621d241308067161a1ed43998b49051639745d383a1100626348a98b2b137e08f22a3cad70139150e04e8519161a146c58e83df16aa1a8459b815f0f6a105c2a38543204e31a40ff81f70d621d24215800b23561eac38887430cfe1de44b58b57178e3b42634c09d0a8e2d54191842b00152a56217809c82bf303c0af486f954a21bc55546e5952a2c0c56380f31c4518f652a863c86cf0d9c552415f8dca057c898873b813a1cec28c846b127f0274405857f185631543ff8ac9152e2d2c00f473b813a202c3e28aaf0afe30ac62a85190ffe2a94544846b15ca007a0afc6e50d7202746348c7302be2d5c04a8801163a2d745a28ad11a2e200c28acb0d153e03cc1a887b916562de44df81d11b3a1d7c4a484dd10f2237c515893e82df176439d842b0a29057e3728c6918e611f404e8cbb071a0e840058ae7095a1764667815f0856144c3f084d882bf2a7c1dc8b0d14061ee43da8b2b16f226fc0e88c1708ce271c4e289cb177e23944b2855506ee190c201859102de057a667cd17013932ee6348c73161a32ec6578b0d0dca2a7c39ec09d0e7a20345958ae515a20d5c89b8d470fcd1cf604e873d07be32fe1079024997731a43f486b9013a1ee45ae84cf15a242646578a9f198623644e38f5b1cd932be04e80dd1379326630d898098e7146404e4c698d7223c45e64c579206260261dc297199e3d0a372cb5518762d0c607809d219a2ce435d8b510afe1b9261dcb55013a303c2bf8fa321992776407880513b9303e151809c91e315fc04e43d787ae23c23dbd1450d2913a63db84e909ca3472600c0db03252fa60e48a54979316042a546a1842a0272270c6630fa21d4c27087ed138e27144bd898b0d42139450f4bc5811637da168c041079e0b425cbc135049604ca339c345068608843394b818eae36fa5bccb2b161a44b42f4809516392dce4b28cae96972b9459146d78dae2d2a2d3c5571c46159c1df85a696db007c5818b0115da2aac83583bf16ee2a44073836917010fbe52a83ee96d720844404b6587323422588c809167e196c5884b359afe2bd2339c3b10ce52c6e40c883e96232f2459a46ad909620fa339d11f124900ce01986ac8093012433942d780920b5a1ffc03300920ffa071c0330092038a4f6c033009227b2293c0330092149a37dc04900661bea426c0490066213220dc0490066106a3c6c03300921e32074c033009203a214ac0490529) (ReplayFast.packedGroup 6 0xabe1578519025615f4587841118aa2a840268fa304fe2aec569850114f623644e3851b2031183e56c8dea8887142c02b89308823013428d8faf00762ce45a1865b19c240ec53a90cd15a6110c2b943a78afe30a2095c04d102504a635b8984822301345ac812915f900ee01d8519009a00ec08886dd179e0d2c3368b59140e027457e8cc924720d7c1b28ad30a022aec1768521025610442de85bb074e23cc4648f731a36210c44e820b099b078c31c44118dba00ec5e78111009a0d7c1b28abb15fa48e455080c7199202741d38933119214fc7188d1a874f2d642808bc70ae61fbc3a68b42822300ec36e8111055f31544ee406b837e2d0a01dc03b101e10440269239074d00ee151841100d648e45508afd15a601345ac8b0f0a020abc55d803b17c20e041c780ee88230d7c026806b1ff62a845878b59136a183c57e8b2d212604ec55d8cc51a5204a61c091e901dd01ae035812906be183a094c06b1ff62a845a18b0f0dba01345ac8b2d212613342b581290afe02743278afd0c561894716896112ba2aec6938bc7191e14dc7df84170dad04a60268bb700d731545698b0f154203cc0268b59074e203c6428c23121a146c55d8b5317c5013604a8807165a01340358ad3025210445878625247219345504625854634a2094c519100a2d442ba880718820d3c55084cd10922aea035c6e9022240ec4038b2d009a3fec5508b0f0ad6025420884cd013a34a457e862b1c5a258455d8d27142202e4901404d900a1ba40268111009a40ec4038b2d0dd201ac02691b315422c3c2b58b43012a00d420884cd16a204a43aa8b39140e02746948afd0c5633144b089691576349c5df8831142236e42ab8a830172031452a811d1e2a27d2026c807012a2b4c62a8aa1009a15d42bf8877161d013662a8aa116a204a43748095006a201c3e7834b099a2f3455d88490a3213345508ad3165a281c2088b0f009a36742dc875f12921e644188956825328ec5a888cb0252046440384cd0dd22f3c1b28625157504a65698b3900d62d0c35d8807165a025401a8411161e3674079856b128225144a48bbf12da343c43c89611c1a073409488779a5221da094c119167201ac5a1880719c22aec866849d099a157c010812891972ce40358b4316a21aec32d86e9100e025401a88cb0e3e1c7462991b3154240ec5878411165a281c04e8d2915fa393c68e843d087633644b08d27177e25ec5088a83018a02f44dc48cb80d62ce45a18b510d76196c615857500d62d0c5878807012a104459680350aca15fc2c58d1d013a34a457e8aa1087a33644b089631a4e2efc6878a11150603140ba48a38d7625e44d08c1d1abe1cc440d8e9491071aec32d8901117222fc76b89791342263c15d88c71abe1cc4730842680d731540358ce1100e1ba4035834f161e02546948b83009901ae40384cd154220145a88abb00d6189628c884880d72a844038095161e220c69486250ef201aa312c807012a220c6948035161e2aec5508b2d138618945698d9d05da0a8c4a090cd1c6a2402312c6e90c4901ae55d86e9100e2cb404a80350d621abc110843500d62a9c5694883900e02543748625009921de4038b2d012a147c01a487587a22e1a424c353100e2cb404a8035013a34a457e856d1c5a031c83584110bd617bc4ea893d17be0114418835f106a2b4c3cf884a881b103434747398e7248fa26bc3b106e90abe10d86d3179a135c157473d8182032458d4705964a176458344fd818613f2317c8231579004e0098c088bb317cc2f4801f012a00d22e6c2a51a8d05a62ec8d470b9a407c0b48e288a8f114c4e744f383fe1a021a2c35d02060d1223dc3b91f6d062e06d818b1b2d109e3eb874b143e076c70687a30a4e1f92069c04706ba11ec03484f3084e0aac118810301a50aae12d82ab04b911ee215850f08f5150e1ae8d968a831d644c044e7882e42a2048cd27177e2dca01ac09119062bfc00f8c551526150c58980910da6151c5778ac51f6a00d458041c79ada1552048cb1f10162c5c58f87ff163e315454980911626151c5778541162a27bc00f8753038e25ac4b98975178e20bc43b88d319fe291407780d71559071e58f8091003e1d4c589854715de3154549856d038e17042a08b150d76196c404809d13de18bc556836501ae2f7c07784e71b5a35cc67f8cb71dee27144e482fb05fa343c626829514f918be3a9856d0b7e170435d8a5d0abe271c465883f0a0e18bc38290610786212a2a3c73d0a322c047c388490a8d071e0e38aef163e202c28c87ff16262c0400f88750e7b2a4c1b4873c90eb071c577884995ca2b141af873d9a3230a2390cbc71869071e0e38c551525071e58f81c710162c4a0e3c1c7155a2c7c06b83650e4234543ff801f0aea0ebc5808ae515891c860e38aad06ca1cf4390862d163e153441ec7ff1ae51c8658b81c7155a2c7c06b80ef0e42271c3ff8a25003d1c8658f80910a822c540e38aad184e0d94390873d97be2c02390c97b177e349c4b786bb0cb61f0c4f78d3b0a76155c6dc8bbb083a02e405e80c501e20c844dc81ff12851b067fa87ee838f071c2b685479626150e4058b1e838f2c7c06383010232150458a83530a8624f45e888d31062257c4fc81c70ffe202c6b98f4e838f0d4c04889ef101611945ef8b13038e0d7c0e88ac51d56)))) (q (q (ReplayFast.packedGroup 6 0x336c20e8a5083af075c246451785e6207a24fc8dd1c6d11e631c846f850a27620b4c5db02d106e66ad91750372060c00b4035806a2c7213ec27d1a890a7e32f829e87970f7c119870686cf489c4f1407d850609f428b8041092a127c03e40d38b021b9c06942c181f2288a123c3bd130106467578190829f0e3c17788f711ea2334472831106ea434c16081a3014205b40a741b185c60e42098cf510fb901e63fc86c700f202541518c151eaa1abc69e9023044208cc22281bb03620f54058824706ce011c0984247886a0a8c04e86c716be086c78388a1201604ec20b845508ae0c8c72d834b0fc2016442f86591a5214dc4998b7508dd04c60988b97048e115c349436787aa025416987ff1006431c5738367071e40da169c03b16a90a261698288874f1c34385913d09f6369a1c8c0750795092e0408ad083232854323411d8722285432440818d563154545804d158e1dbc561856b03221944369879115a602041d38ce10afe1ffc5528ad5023a146c56287d30f9e055c042824b086a36145df83df138e2562125c47904961aca3e7cad301021ffc56a865118aa2a2c0268ac70ede2b0c6708aa50a362b143e982a315921e442b581910d322784566808b226600544e389c501da2efc53f898b1b0a29ac606411d95aa2afc71387d5248502060268ac718aa2a2c3288ad303a21dbc561856b03221b4c4f0809d15821f3c55280d70ffe2afc7138ad50faa3c7c23389c71392272c4e68bbf12ca20c464e8cd91cee3d9c6a0808114aa00fc1fa925d0722186c08e8ac88f9f2b043b78ac3009a06445638c551516278466280810702296455f476f92361946328804d158d19463e78651100e33845698aa505462b0c56588090ffe2b5428d8ac50b721dba403c5190ca11f3e5698c551516194428c8ac30ad618b40c88809159e0744321895d178e1ffc3e7465198aa2a2c560864f158a2b4c0268ac7010219445528e2d0ff717b423246519582193c562804d01021ba45638c55151607442b68ad310122f3406b85750ffe2dfc0c886508f9f3d7c28d80348ecf187c213475f8fae22f44d2412395720bbc3ed8a03166e44c43fd88bd118e269453781230b2d15de1b18d971ae215942bb80e71dde2c32379c09d076d177610d8bef00161772371c22907760cc20cdc3f103360fe2339c2ed1de1034e0698cdf008118ae80f8e67148e2e6a2c5c4830b76165a2c2c8db0c7115e6179814c8ae70a146ad89ff19a914065dc8d84889f0b7c527884a83af207c48e409f813e0cca09cc1d7020a04e21b0d2271e15045604892270382045405642af8a5a420c3208cd70a0a321a145c28b16090436086894c84ff1e0c22783d71a9a18e2127c24f0c71096e2b38555088e3414765424399b23c6210fc0a102da05320a7c14f03c321f44c04187978e23f47a9412b8bda2a245528e0b19b104462f68cfd141d02460c381e080d702748ec405d8916120c1348b1a809b202c01dc06b101e28ec0268b2d00d60abc01d8f2f15762bf40888d291eba38b201dc06b101e0abc57e812b1d1e2c3c327804d165a3d74694803500762ce403586e3199202745ac81a10122017460b80e717821402095c2af0c9e01345968f5d1a522bf40958e2d147504ae2ba806b0dc62aec617857913b901ae0958575185601aa007c6bb0cb6240445d8979138a23243b38d5316760b7c00783e080d704ac2ba8bdd15760abc02685211992027401d8b3916b22b4c28082ed069a01ac32d8dbd0ae504ae09582af043e2c3c31582af070201345ac911b15a616140778afd17ba315455d838f1ba902464e58965138e0abc57e809d0122190c2c58cb5154106864a08bbf17a2271c29b853b083a0682048c9c70122272a10fc04d16b22d4c01a8b0f16a20abc57e803b16720d844e3824312f615942b48aa104fe2d0c62889ad044210d43748bdd008e0da412d82ab043e371a13fc04d16b22d4c5878361138e23641578afd048615a4550827f009a2d643a48c850da23f543588abb04423f8c6418ad286c3013401a8b59055e33246188ee115a6320c642415d82ba0e1a121cb0f16a201345ac89c7177e33d41218759087a2d0c13fc2af009a2d646418c551845090e01d8b39055e027457e8b0f009a00d44e38d27065633245ac8b5305922efc67a84351392343c4b78b51140e09fc40e871f05ca0d845a186d104861104488892908121e94379850a88131d243574243809a2d645df8cf51a4e0abc6648afd013a00ec59c8a07000a001c20e865f0486259a13fc03b16720abc04e8afd161e013401a89c71a4e0cac6648b5916a60b245df8cf51392343c4b78b51122609fc38f83610882107432f853d048714dc1218d2908122aea1b0cb5116b2281c904829518a10cae20f8ec48593271447f89c71a4e16f429d816d0b3509fe587804d006a2d644e38bbf005a039c4e6883113922d4c1578b5119922bf404e803b1672281c41f811d154209fc569850101f203ec51e8a5506e622f42f2839b06560fc208ec83f1a4e119c0768a55130228f43ad83c1117a0b2453e853d023a046c1fb427f809a0abc664803b16720d842c5867304fe2d0a339cb5116b2482435d86728e9b14dc4998bc716ce23f416f892f005a166c05286168daf08c48e5462b9906193a312ca37107d0abe81d82ae89c7138c208c84b2351) (q (ReplayFast.packedGroup 6 0x30c15a410b85aa00ec094810b1016146415181b98022020424e87ff003e0164404808b007e270c1cf89c711b21b9443782ed1e86273441889c513162efc4668035047a0a2c0dc8d9d117a197454d41b985da37ec5848b0b15222e9c63e83bf1ee62d941e482bf109904a601d87ff003e04a401d801101020164404808b01ae01344e183bf0fde271c46c812b1cb231541108ba30dc904ae1c0803b01ae013401a85b50bda04aa094c381006a027402c89c30022020457b803b009a035c55481f3003e1d042e2812915e619742f2412983f60b3203cc07907090166026803b025218e406b8059070200440dc822f0ffe0e0e00f80350fa6020461889c711b20e0c62a86e4870700d42c68081003e1f4c61889c7177e23642d385b5059b31546b3412b870200d404e801101020db415a8aa9155e3154095422f8ffe08bc0dc8059070200d404e801101020db400f82b58fa60bb41a68c310b8a179466989c7138a30dc0f788cd11fe166c2cb80a5033e101c40f887f043e1aac0a6422f837201641c080d7101200d404e86eb002202041b68aa915562abc55b85670ffe007c16687d3075603c44d38545138a272c16480f907fa23fc4b28904837301641c0883c83071a6401a809d003e060c3e98f01138a26a20d6cf2708a5060e6b98035003e1f4c0408c551352420c24e89c71a4e21cc46c8bbf0a5243545b68f430aae3914477412980b20e04008801b050a060c5c58b711ab63c2c0aa87ff056a04a20c1c0590702341c14280d7101200d4008808119aa3eac7f089d9188a13143ff801f0fa6060c2f68aaf05da0efc1a68575037e2ef46a18bde830701641c08035050a1ffc00f87d31f5611f44ec8fe11a0e20244ac89c511fe168409e91752166417c16e878f0aea2f9202cc01107060f3c3a485190a3600d41ef8d5b22ea060c09e805900761ffc5b8801f1d4a3eac3e9839f08fa39e44e2405987060f7c8ba851b1ab6060c00b81ad00b206e42be880b0cb208bc7d384d1098a3eaa117d1751ab6060c11744599936155a1e7c383170e0f7a1c1c3df08b20e0c28d851d187201945f681b700220ad44c286b7100a1ffc1e744598a360b541ef82851e16116466a8fab1fc242cc4ec8067098e131485d89ff101234c43c78ba504661b4c6b591cb0afe350a22cc3df1e162e2c01d43cf85461d1a02cc28500b213221bec80900750b5606b803a856b11447b742af807e00ea117c2b50ae507ce3ff803a802340ec00841e98186165a0efc9c713962efc4b28eef19ad073642f85b519ad069e3e9896112ba2efc5e38d851ada1fb2078c5011eb500461af8bdf0076320c1c087ff055e30ac3e481cd0022341c0d38d590169004601d8c55039a025c073804d03d2320c1c087ff055e30ac3e4856501e2035c40481f306be00d404e81df07623f4c6c6838705d6274c80f8b8b08d211b416a8bc30022126401e41df803e1f4c85a89a7138e272c5858b03160e25943c241cd8076315402681e919061ffc1c08d73055e30ac3e48565006a03c400f87d301ae20240f9835f013a32ac1a1822107620f3c85a822f03be271c4e28d2712f623fc29481cd05aa2dc45c5837d0a76166c05c813d03250df601a85b51a6a354c59442d58fce0e8c80f82ad13a6143c24a8469178507360d3837d0d1d03c6641803b01ae2aa41c0801f18560d7c2b28bdf009a1d044048af915ea1d4c01a87d30fda273441889cb12ca272468789c7177e2bc44f3835f15da31542fd8015151e039c07881d106a607341a18e770c860ec431e42af813a00d400f87d31012035c026808b0bc211643368f7903f61b7c2b28d071ae6188c34589cb139a25944188621055e2aa44f38af915ee2bd45768c55002a2a3c07382d51956088484642af939625944e288ff138e2efc693856503e600d43e985b50b36165c29b8641027a11f420b850518aa0b44157845f0a0518863e988090d16271447f89c7177e349c026809d155e2c945938af113e62c0c1db858b18aa15543e582f10c4210ec53244599012022c026835f013a00d400f845916462c945938af11e1a20240268b290d7627cc6ae908d105632cc4e389c9139a1f8c3e5896f12f6343c418830288b3202404e8035003e1f4c2f6884915e6279c57c8af715ea17fc35d8d5d211a116441589c7138a272415d82e512de23fc4c58d0f133a1d9a424c01f006a17b4404808b009a035c3e988490fda271c4e58d2712ca30843c2c01f0b6a17b41af8c5518561ba45e785650c86335c65a8785152d217e2da852d2106027477089c71396349c5df89650a6e105c1574849809a2c9455985ed1027013459285b51c5a315454c473b86021cec01f80350a9a348c404808b1386013448082ed05e20bcc3ff87cf1ae61a2c4e38bbf1026159400a85550876194440d83c105c621a41f8835301f9204e4e18d2312020bb46158080901f07241e183f2900f008c012830c81c303841ef47dd94aa0d341fc879f072e1ab23e7c01f16ad1dbe245848316351c1e0ff8e6289f735ec386870b1fa213ec58c46e78ea236fa0bcce770c8620fc0bc86ab87320c42230c38d203e0fe425681cf107d04ce23081328d2720747e0465194460bcc48045db845607ac0038c78813f028c04f456b801615246f644f186b2002c2a484f081670d641e88549183202cc1a1448d989a) (ReplayFast.packedGroup 6 0x40ec0269083002203bc641864f006a1f6c08d82ef013a042c0f9801f1ae604ec512808f0b6a271c4e581df117a259461b865b1216335a09dcaed151e0e3c088411b80761ffc026801508262aac81d8aa902160044077801f144a271c4e58bbf12ca32740738beb0c9e00d462a85b5065d04463ea83b91bdd023e00880ef0faa042c5838a9922b2490a045c51b006901be51f85a0802b315400a402f812a00d200ac13b0222270c037801101de348c00a8a99005e02048b38351002203bc17a836519c22f7c04e8fb9160d00be0378111002a2cf454c8b3113f6348c085804d002203bc1ad8ce117be193c57a8705006a00ec2da8cd9101225740458b3f0e2628ba00ac02f006a0054047835b00762024296809d006a042c2da8111138601bc026801117be1ffc6b9801f0b5e271c4e589650f0a090a047c111005e00d400a803b1012022c296809d00de348c4e1804d002203bc04082f5117a271c1b28bdf0ffe023c00f402f82220aba00ac11b06b6163c08889c300de013400880ef19c22f745ef8af715e600ec2b287ff15da36d4404801f10a200540178af9077232dc073869d2341046e2c78111138601bc026801106ca33845ee8bdf151e15946da8180822301bc00880ef18aa338404e864f006a1f6c0c1808105ea00ec0d381ad02222a3c7638b351f720d3c5764111984e01bc670864f006a06b462a81830076069c04e810b0b6a0044077808105ea1f6c3ff801f1c4e17b41b981110fe22c444e389cb1a4e23644b2853b17ce14dc3978deb033233a404f811b0802237454c41ad80de33843278c55030600ec0d38081006a0274085804d002203bc1a58c6f0b6a2f7c84187ff003e35cc1b9885d0342196c8a8418386b60044077806f19c2193c01a87db18aa042c026803b1012060c3ff801f1ae616bc0d680e717b62fc411a85f1050e3d6410b87cd074e1ccc20a870e835b271c5df9083005a16340ef41a780221b7464b418386b62f7a0a8c7f708a104ae0e78be8822b03641d4406f869e01ba03fc6f705521bd2037c07f021600ec4048b0b002203bc56f89eb009a0d947d186d30ffe159400f8ce1013a2bb47ea83af1522020453383dd03a20d4409585e71b4a17dc2fc803f24ba055c582808500de1e7c72f815113020e3428485bf083e1c748178649181604544b080bd064a25bc50e860a80df020400f801101de23dc47988d9178e1cbc0378c4f04421d2422281ac82a30d440e8879f1932397a095c35103a230c44e389cb139a23644b288310792191c73b879f1cbe141c64c407f807601fc362926e80ff1534670804d1faa420c08585d9002203bc03f8a8f18ea02041ad87ff075d01fe67086d1179a15340268fd521060044077812b006a1f6c04e810b0bb21a642da818302a20d9422f84090ffe007c1d781a1005a01fc0408c3701f227141b9854511fe298a0c1c12b006a042c2da854d19c201347ea90830bb22a5c66c81a708c9054609580350a9a33840268fd521060274232810b0b6a1b442ec854d009a06840d381c7039904ae7ea8ce1012a3cbc1b2801f009a042c2ec854d002203bc2928c1f0256271c5df8de28257272c4b289c511ca271c5df88d91a4e1534670804d2106025400f858f013a042c2ec801101de020493684470aae277c7b48f6700760dcc07c829f007e2a5c36280428253043413f824f0ff9042e0948bdf00761ffc085811906ca004402681290076146439288c910122ca4557835f010226c400f412986fa07cc0268b2d02520044026812b02a200d481d81b282a304a400880ef003e1f5402683b9216a271c4bd88cd02560d7c5948b251606042c08c86e920761c9484189a701ce2ecc1108d530a2a2c8a095c129009a2c0c0858119002203bc6c986cb11b2271c0f9801f0faa42d2094c1f3009a2c0c00f801101de0ee4369810b0232320c36588d9138e3d6c67f80350e921eea085c04d1921035e0fc81508023013401d80110cda315406b823d03710046008805983e61f3a008c10b002208f402c89c301021fa41df803b009a202401f80d7216a35cc4e38d2711b22efc0948b6d0b4e04ac62a81831546359a095c1290076035c026801101020bb40958aa8825308f40858059138601340088081077e00ec40490b5139a20c44e388d901ae00fc65287e91ae600d4045828b05da3dc45bb8c37069a04a45838b0516122c0c37182270cc62d9461e8a911b460f240e880eb071a0e5c3b78a15195a322c60941298252042c1518b30825300440408059138600ec01f8035021608f402683bf101242d44e2828b05da022c09482cd05462cca166c4fd076d0a2e06b82a3156104a606b8059101204a41518b8882531c4402c803f006a08f408589c3002202041df8809216a273441889c511fe271c46c80d7194a1fa46b9836d16ee3d8c0948c370b661f9c1c682a30e7508f628c804d051608f4579810b15ea016457b89e7070200d404e89c300220204578837d01162be42ff857517ba2aa4176888285170e0401a810b00b208f469189c30022020401d804d01ae0a2c55a8b2705da16d441b888d15350a2e01d804d01ae0e0401a810b05162c9455987fb10250a2e01d823d0ffe00440408059013a042c69189c3003e0a2c1768901138a3442145c03b009a035c095c12b155d08f60fd803a845f0bb44db41298b2e))) (q (ReplayFast.packedGroup 6 0x229c1dc865d0cda06e41a782ef1f6e15ce28c81cc89d719b409a852682cf13ac51f8167122515ae45382fb0075157e3eb88ff0a72122c2cb455388761074525453991fe24042cd82fb147d125609a84950a4e14a604180870f0214e224ac13503720b4c3888527021f125422887f9021e0d5c1a14495929a1ff481f83d713b218e438485e304f6125403490fb2355149e0fd81f30e2606b2292c537126a3362086c10d1de63d9482c80408a431b241a5801f06a1147604e82a3069d14062db85008a3710fc48989171036089441345158c7211e41e98d5a8a1f1b8434745018b722952147c7d719da33944bc897b12da23fc4c589a30cfa1bd45d3839f1c1a1e8c3f281e7051d13fe12588a7064a282a239c23f0c3111a63d184bb0f4d0b667f582d9136507660ec84690cb10ffe4d68ccd1f990ae62c3804708e63bac28985111f1e407c58c42958fa60ffa12dc5e904b50a3e15c828e83431f0c14a40518bfa0682027c051009d0006178800089fb15a434244f580ce3a9a026cfe1009913463eb858a8993163c2ef40178b1e005a00cc58f003112ae2c78d06894b163c25241638b1e12aa01ac163006913162d18034896f174401a44a38b5200d20adc15b006905860b08034894316ac01a449d8b4a00d224dc5cf0069124e308803488db183401a44698b9600d2232c5c90069117e250803488a7124c01a444f894600d2223c49b0069106e72a8034882b148401a41118f7e04421ffc5fd0e99096e2da825a8047008c1ff44138f863132147c28f0a4d0a5635d87e282ef18fc7a3404f809e0a5203fc7d700fd00060008176881f1be471241838f7a060a204cf910835009e0138a8485831f4c22740b381f60b0204ac0950165100625b8b60823f008c39e40e3823e038a16fc7d305bd0f3e0138a7c8793009c53243af86b215aa16bc6d51689080e1ab8202804b009416b43ab8f8e2b8a16dc2db111d0ea63ba8bd6874f1b544a9439f8fae187a1c1c7c50abd07a63da81e880fb0a1403e415982b20f7a1c0c1350f9d0df64118fb28557011c36a82aa86d716c401a42ab8472318c1558d311aa10da63678c1a86cb1f543f8435f871e44aa008c0111ca10d6e0088576824700440914351802244d21a7c01122610cfe0088b78865f004430a432d8022184a024c01100910c960088e8485ab00441b542cd802239ca157c01122390aa60088a70853f004484c428b802242c2143c0111d9109fe00890d884af004486242538022431a03dc01100f5093e00889be8493004462f42438022319211ec011140508d6008881483f700445a441f380222d3a0efc011102107360088b0c838f00445ad41bf80222bea0dcc011157106ce0088a9e835b004459b41a780222d720d1c6a5125e212a0ccc92f0c2d060e2cb859f03463c5a0c0c557014e392c45f88c70b35053e07e843b104221b209dc011165504d60089112823700445a041118cbe1984014410b80221ec456840ef80221d0a047c51308e90206207869480bf0bcc3b740598492094c7f7404d8e1601f4384403f8fa6168201dc01114062b9c5a4814b028a1dba00fc2390c31005617a8f131929004e6dd85b50cb6116448088bf1466484c07d832d12f2231c20f84ed16fa0cfc2cb401180b2023c040803f002203bc1d9801f06fa042c026811b002623dc4e38e81216a305c27a8a90802700fc00987c5011e0204085834d002203bc1c783b3003e046c01d805f0bda17dc00a8a911b462ebc09d4015803e013402f87e91ae6042c2fc85f70bda00ec0478081002203bc1d988d9007e0d3400a8ee500260e3c4668de1013e37ac08c851b13ee3ab45768e0910d2384c8c3405f803e00ec04780150022013408d8c550d1100ee01f8013011e02041a687c5002203bc1c788cd195208141d988d9002a3b946f0809f1e86201c085801f009a17640888c49138a27344188b650076053c29689b70cbe355a01dc08f010200fc1a6801101de0ecc085837d071e31244e6883107e20b8463881c3119a201c00987c51952081c46c8f63002a3b947a18f8102223c645b28a150bb208846f580e703fe378405c87e9003e01341b4813504ae15942c186d301ee193c1c140138026023c040801f009a2c145a586a28027023c040801101de0ecc0c18013141e017c4e34013803e1fa400a804d002235cc01d801318aa486202fc08f010200fc1a6801500223b9446c8f43044223340c180ef071e0ecc00f804d0236283c34489cd030220c402f4183811e0204085803f069a0044077838f0766007c00a8ee5009a046c2ec8c490c1e271c4e289cd186e334c46688e5106208841ba83f103d60b840c082a3029f31244e68831069a0e3c7c089c7177e183c07c80fb0766420c0a741818dbe00440778369187a095c04e81ff195100fe0478081002a060401f411b802203bc3ed87d50235060662a922a807f005400f8aab011e020400880ef07663b94085803f0f9e025462a8b8e807f023c00a801f021631544374013802600fa0a7ca6d086d04ee0a78cfe803f07cc28c808f0022013400a888d003e04ec3bf81fb2429007e0478015002203bc040801f111a12743ea8e271dca06fa09dc37d0022013400a84ff013a023c00f80ef0faa389c772810b0c9e00d42f68c7b139a20c42a987530cb63bda08dc035012a1f3a047cc5318aa) (q (ReplayFast.packedGroup 6 0x3ec45fa8185063a0c7c06b81f9075e020c05780190935016e1d8852d027608f417882f300b640440e3405b87860f0402d837b109621144c0883f1102288474680c907322f44693885712be054c2f68f6680b71f443b185f70fda271c4e28d2713163a34423883f116a20641388487173d012e1e183c1076214b4453866d04ae1f4409d823d03660abc16181b9018e0bc4179804b144217044c083cf0ec617dc02d404b87860f04716804b0bda17dc0f081528097031c1a981d107860f047168a7313aa17dc49e804b0732216a161c3a117ea489c1ab831e83d713ac3e782c3023619b402f800104ae07ec3e8871b0cba22f44e38a570f9e04ec0fd811b00220d1c2fb85f90be619743e8866d04ae24044bc88bd131a0c1c1df83c11302213c457891506be09c40f58007087e300a1afc98112061f4432e8b9f18f2001c20183e118050d1e336825719650c1e09d85ed19650b0e336800104ae07ec27587cf0fa2149c32e813b0d320c1c2f682c30d9a112c51a85890e920a7c77b42c3827616d43e785ed0cda095c29687d10e36197411e81cd038e331c22c88bd120222ec3e0921312a2271c4a089330cf2165c2cd81810a761bb43788a6b033e05b43fa888505862132183c66d0002095c29681fb09d61f3c3e8871b0e32197409d823d082a073419f81c7117a25844e38b471ece18943f642e783721f4411e87ef17f60b743a4876506f620fc1b4919a85bb1f443528a370fdd017e27587cf0276017c19f82cd8bda105202fc71103f61c4c38c871b0cda0b4c29384eb0002017c12b865d05990b462da8f8919b10b363e783b90fa222f44e38364857b1b342c4418b84960f141b6835f1435034e2c281b280bf07ec06987cf00220bec17e866d04ae07ec32e813b047a33fc02f89cb12ca01bc0c541e98b8237920c5c7cf0772046c0fd87d1082a14b409d823d039a071c4148f6708762c6a01fc0e7021200fa069c2ef03720db4196866d04ae14b43e7865d027608f402f80d3138e27144e589cd177e2594418806f03160d6420a841b039a071c11f91990aad062e3e783b905de06e417d836d065a0bf4296823d059a06cc7b38cd903a2211c1e785b30c8e230c3f38505071a397c1fa834b05c2104c15e86b9209e17c416e87b281a72894037c415067d017e2f685b50c52157c4e2403f993a0732000c1bf0002022a001c1b904960d441768de0800319b416981bf03f613ac3e785270e361c6409d87110bda01bc01f800307821fcc4e58965060e017c1bc82b700821f3c2f683c10fe6271447f81bf060e07a44e68831138e229c0fd87d10cba06cc000857511da0e847ef8d47054a0a6a000c1b3056e01040f488a7037e07ec11e89ab0afa04140dc800106960d1c1188ce705a1017e09d87cf0bda0f043f989c511fe07a44e68831139625944e388a7037e1f4432e823d010a10440d985790afa06e4000834b0b02034c1d2818b0fcd0006466865d00022d94412888100be0b9a2bec3a115c115e60d981bf0f9e1adc2ba88ed07423f7c2e68fb08aeb092c2f6872b0371104609d8379823207443218519049d0c1e3e785ed07821fcc4e288ff138e229c0fd87d10cda08f42d985b911da20940dc834f110216e432e82e714fe017e02f88bc85cf01c42d085791179000e01f866d05a606fc03788a7027613ac3e785ed03f61f4438d87190cba08f438882e709121fb44e389c5119a262c37f83070b6616e43f388ed104a211c1c681b9069e218c45a827100060bc40f3830f062a0d4c066430783f612242f687d1060e1fb2173c03f037e04ec27587cf0bda0b4c0fd87d10e361c64389823d0e220de408d8d5d138a273447f883105ce0dec60986930a1a24a4668884a86f7073c0e486ac85cf08f42d985b90fce211c40e838d118626041e181c905ce0fd21bcc66d05a601bc453813b09d61f3c2f681fb0fa2149c38d87190e261c441bc837b039e10441e18827126204ec3e7850d18250af615e834b1aa1104609d81cf0f9e17b43f989c5139623fc4b28645082204ec3e785ed19a10dee38883790bda08f440e898107861fcc4e5896514810de62f6823d0b6616e43f388ed103a0e344c08195078607246e587f306d223ea01fc1bf027613ac3e785ed03f61c6c38c87130dda0de41bd803f11fe27147ad857286f71bb43e78765027617b43e8823d078628dc41f85b9039e167447f895f138a138c322437983f61bb427587cf0eca00443b187490cda0b4c0df806f114e04ec2f687d10a4e1c6c38c8713047a04f41bc83b107862fd451b81b906d2230441f85b9039e0e642cb895510620af21bcc13b0f9e17b438887f1138a273447f883106f22ed44764379847a06e41bc836983720da414543798bda2d9440e8981101e3af42cb406f827613ac3e7806f138a18a2061c37506f6186c2be406f89d61f3c1dc836d027617b416981fb0fa21c6c32e871111ca23fc03780c30de20de42cd856b00763edc0f1863903990de62d985910fce0e341bc406f89d61f3c09d85ed047a07ec38c871b0afe262c47f836d0cda0b4c3e885270cba1c4437f859704da09bc2d985b900de16843f3881d07f605244c0857509b6002c0b1816e8aff23fc2f687630eca1bb42c185b90afd160e3e887630eca1bb42ce8149028a1ab22bfc03f103a15f60a489808aef23fc53745758f9e) (ReplayFast.packedGroup 6 0x8dc17486b50f6611543474199871a0e3c92581b882a70cfc659410d83f600ac02f809d0236198c3e8813b117a271c254806f1ab902be364925880bf00040d687e904ad012e25682131c1d00ce1c6804a805700ac00081ad0e22069400082d300561f3c09d8033036607440d6823d0e2206fc157805f03720bbc1a980c7114e02bc0ff8219021a08d43f38791071a407c18684ad11a2301441788f51d1a329c0cc410d8b6638b42f684b703b902be42a823480bf00cc15781bf00020b4c01587cf027606cc0e887b9035a07ec11e8711075a086c08d801100be229c19683b919fe480c8a989c7139a02e41c6800b1a4e20c41fa84ad0a760a642e080af0331017e3e788ed0742278c2d9915301720a7c29d8b8d14ad00ae0198001035a1c44015824b065a0bb40dc821b05a6085447683a113c643ec18c92272386019c879402b82a6179c02f802f027600cc0d981d10f7e000428c81bf055e16d40fb82ef20d6229c499893d17a20b4c1e8903f12ee21e44af8801021a1d24015864903e6046c073879b0c4d07de0d681b901cb0d5c072415380be1464017813b006606cc3dc8001035a06fc15782d10172031c90181b880bf00bc01981b30f7200040d6813b0e22073419f824f00be06fc16885b50172031c28f81b92406092a02fc2d302a60f7c1088430806700040d68711006606fc02f82cd05a6054c01783d107be10c40b481f703f21f9c1a4838b074a041400b42cd806606fc00081ad04af1c440d2d0710469054e45382ef042a06e202fc033037e00040d6824b05da06e410a82d2806700040d687110a5a00cc0e38153034a092c19682ed0372017c16941a58a5a02c20a9c0330a5a071c31c8001035a1c4469986d9046900e636386391cd6112c01c4033827600cc0a985b50829054e00081530f9e00cc3de81ad027607ec12b81a505ba0d1c4998bc7059a1fc21a3c71703e61ee43888537082e34043dc853b0172046c52b89cd10623dac1a583050372086c19042dd8762404414f42578f7204ec25d84bf0a6e2f444af82cd0c81084e130901f070906963e7813b034a02bc11e8723033226544cb81cf05ba247c4e5896519e506963e7813b047a0ec41dc829f07820f0c4d981b9015e0bcc17887bf0f7a1c8c0cc89951d1a22b440c8a37109624cc138848713121bfa0a9c0330a5a00040d6871105a6054c0dc82ef05da229c12583d12021054e02f832d06b2039202fc02f11da148c02f80d901a213242698eda80bf0e84671403382321efc3dc87bd000206b409d81cd067e0b4c0a981b900be1f3c01785b50066349c5df853b0a6e060405c84bf1e66480c12582f7079100ce01785b5037204643de81fb047a23dc4a889610b36165c7b384f70152122c01988a70ad60bd417d83711ed6206c4708354806702a411e836d0742053404a887f0066092a02fc11902a606e400082d3067e07343de81ad027607ec388805f138e30d45128ff30fda092c45381f3002213c447686c30e71017e3f482d3067e073408c87b90f7a04ec3888bbf0aae029c10988ed034a16cc25c895d0e42017a109c7e905a606b419684f1015e06b406a81f2834b2efc2aa84df1a4e23b42d982350a6e1e44799840082a70004169833f039a1ee43de81ad027607ec11e87111f16054c49481eb03e620043e78213034a095c4e38bbf0aaa137c28642578d4a24bc27141a585da0bcc17788a710021f3c02f833f027619042d987e701aa407a02fc1cd0f7a25844ae8bbf178e2fe40d2805e842712ec26084bf097224d469d41eb8e2e1c5441f415385da0cfc0e6813b1f160bcc17882d30f7a00040fd823d1032054c1cb82990e2e07cc0f588010f9d07ae0f588f304260f0c0e483f48427219c07e8a371be232720f5cbc717f2068a0a9c2f305e20cfc0e687b9027608f40a9802f0f9e02bc0cc84bb0982388449a84b88333015c4cc872282a71ee43de85b50ede165c4a88d27177e3ccc29b40af8f2208d202fc7bd039a0cfc0cc855680971f9c169403f8f7a17b47d087ec800307ac02f800103f613ac3e787d10cda149c169871b0e32197409d823d0e22012c01f82ed05e20bcc12580af138e27144e68d27177e262c418815306120c1406480c7023e203c1f88825108e20fc51b886d116a03f45d68c9d0dfe0734245841482a719b412b852d0276054c2da85c1079e14f40bec415038d054e33682570a5a04ec539853b036602c62c281c6815f0c043e8823d14ae347c3528bfb0fe20b74057811b0eca0dec2f6883f10fa288417380c90732054c0be88f4807f1c4416984eb0002017c29688a7037223b401f821313c643ec1b18fad238602c2057c7d11a3e1d940574213914e06e41d081fb0f9e1f441838357030a04f42d987cf0276092c10b8069093617b47d0829683bb126c034403f80be229c169871111da16cc1d081fb0e321c6c275800103d6012c29687cf063a0c7c217805b03ba0c1c913803f042601a424d8019002e0342183c38919ba035a109c24b05f20bdc18f831d0a5a1f3c3e8813b047a0a941098fd101a20adc1fd881b015e271c6938b9303c318e40e340af8d4a2fec4c0403f885e0e8418e87d1007e126c0348213083500fe2d9813b0bda1fc44e38d27177e2e4c01f856508c5016e04180d70535012e45387cf03f60ec414f804b00b606e447683a106b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f409d81ad03f6000408d874b051d01763eb86eb000208f437a805d0ded00ce1dc87d10fea00cc4e282691316076a01dc8a703f6000437b826d0dea08f403f848900760e4c75d8048825b1b6c096428384861c2a01ac15b050228e401a4281889e1c22114c3c70ed208a43604013887a004a138c2830f021c2a12bcfab083509463ad8540810f1dec043423b84761c22122c70904a208ee2238068846f0a04020421381f603e402442118b6a159c2ab853b01ce1a1a0fcc65b023503a61768901117622e476b89a1138a25ac4c787a319622dbc33e87890dee31f4769820501d1044e32d87531bcd02de02386e11fd1021e22f870880e32064574405b8e921c22000c2110a4e000415181be800f044c6a640018e22000400382110a4e0b4c0fd81f30e2e07e40e6807100b6200c3e7811b0e96198c296809d064e08f404389ab114e08ec05b87e6810f1c4400080070422149c16981fb03e607e402d88030f9e0c9c04384650fce02dc45381eba03e10b428740b78fa2046c3a58663039a14b404e823d19fe271c4e2897b117a262c6ab82fd05f606e4005842d0a2614d426c8a29190211f441186ff115609b411540878e220004108852705a607ec0f9871703f20734038805b10061f3c08d874b0cc614b404e823d0bfa3b8465989c7138a25ec47f80870fce02dc4538d5700660bf417d81b90b7a002c0f5842d103214d464040b7a03e10b428984d902c61b8420640878fa214b404e823d0b661754019859b114e04f471d405b8e22000400382110a4e0b4c0fc807110061b1c4f887cf12761a442168429178a10d402d8d33083607fc401852d114e1f3c0e6809d19fe0ee44e380f1119a094c27881b90a4233aa02dc9ab203e1f9c1c3805b08ca175c00b80b680e3084429380070e22021c1098211046e1f3c5e281fb03f207cc29382d3000e000408d85e1048a1f4428881cd0a5a01c42d984650c96195432985fd1dc2271c4e28bbf11fe165c23e8503086a36142ae825301ce118a038c8a70cc61f44296809d0e2e08f438887e711da407c0dc842d178611f422985fd1dc232cc4e282f105e623fc4c585970b421bfc2de81eb10f622b40a6807104e109160fd811b0cc6084411b87cf178a1f440fc80010a220734296809d03e61c5c1698527047a1c441228cff138e27144bd88bd11fe381417d81b9235610b429a84d9190211f422985fd144d09160fd811b0cc6084411b87cf178a07e40e6852d013a07cc38b82d3000208f411dc5b308ca17f4019423785a6200c0004213807a1b2408641f98422149c388816c83330664167416d8dc234cc31c40338fa20ee43fa89c511fe13442af4025847a23fc2af859b114e04f41c44007800205b412581f903720bb41a88025005e0a7c0fd87cf0fa2001c0df809d000208f4388866d05a61194406803303e62f147b087170e2a20ec4e388cd1c36384c10941f9804a07e4000871105a6087623288ec804b07e400381bf013a092c00081fb0e220b4c108852703e6200c3e7829f1ec2271c6938025037223b42d98d450baa087487580b91c3e14fa012cf610fae271454e89c7119a1c5438b82ed0516240452f8e13023e009418941f9865a229c18d8007037e0274125800103f608f41d981f903720d441c782110a4e07cc33682d30e2e1c5440187cf178a3d8441d89c7119a386c1ca82139f0629a2108c2d3101a00020fcc00102da00040fc824b114e0ecc196831b000e027400081fb0e2207cc16988030f9e3d844e283ad1d9a046a0fcc80d05a5001e000800702db0b4c4068526800f1c4449340018e2200040d68927000d01e647e88c880bf336409d402b821218e41ec823b0f160f5c3fe400780be1f3c000802b005e07ec3eb80790236198c0ef81f30e2e1c54057854d027606fc2da809d05a606b411e87110de622ec45f88bd12f224cc463898d000e0abc0fc853f017205b42f785eb0c72078c10881eb019206e476d8fcf085a002a108c74b0cc61f5c43d884b0422167c245811f114206e2108c7d70b263e6410f416d805e16d43eb823d0b2e166c050816d099a1dba0fcc1ad082e3bd431c40078fae198c45e898d117e231c45d89330b6a1d2c11e92130a7606742f785eb03f20014003848b07fa167c37f86a702da0afc50c41f9882e06b411e8423120e243c4888057087e03246768535037106763eb85970b36122c0ce40af827606fc2da809d023608f40e6833f117a071c0578dbb12a222ec2cd89330a760676211816d033907de10d832283bf017c1c040af838e484a03cc001035a017c3e7871100f200f63648d3318c208e45b1868f0f06102c5d583d7007a0d2203cc05f0f9e0b4c0ef81b9000206b4017813b0e221b2469980af0d221a3c14481ff082e0d4403c88a7071e0a8c28e81bf03ba32a42da8f2280f31b24347842d203e01e20efc001035a1c441d641dd8072071a0d2c3a111da0c1c39c81850991017e3f4805f0469043611c8e5c80bf043400081ad0d92017c3d786b1048a3a1c169405f8e2200040d6805f021a06941d681b90d9206fc04e81fb0fd200ac09d81dd0e92372c0ef8e871a661a3c0ff80d703ee08e45b1840b007a0d141a481b30762352464988a683ef06b438883ad03721fa414f83511a3e271c466830f071a0e3c7e888a683bb1b243d9868f08aa16b20d2c6c90eee) (q (ReplayFast.packedGroup 6 0xbbc1c78c05061e081410388e5005e1f6c00e813b047a092c1d9827f06ea098440081f3012e0c9432f8f030cea1de451f870f0b6e142423e84c2812f003400381b90106229c01787db05de0d3c480408d8cbe18ba041c00d000e06e4017834f003a200428c83df003605a40418285047a06b409d81cd03e60cfc04b81a7023602341a8824b01661594127804701b62dc404d8fab13b2407c73e854681b705a41d2817f01b630048398e4c81670bb4071865b050a078c05985551a3a25044a28949177e1d243aa896d1a1e237c4b090051fc20e0c7b1816b0e22022c2db89ae81670bb4071865b087a02cc22c8eef13ae25044a28949177e1a7c4b68c051a1e237c4b08e0d070628ac1bd8178812f1de45c383d502ad02361e8887522ea11440da82310691020e28c8007100200340dc834f003a14b40e68097000e00bc0fd87d7064a000428c801d067e0f7c00d8801001a06e41a7869906fe01ec04686b91a2610cc119874907a6058c35984350106092c0c682ed049e22e43e08047131e234c10686f705d6098416a8d790709020e35c83df100208cc359843300820f4c0b48519001a020c6a68cf108d641dc71d82ad05960752046c519003a001c1bf802f03f61f5c1928001035a0f7c400800d03720d3c0b7824f011a0f4411f8d4d1f8a457a046c24b05da22e441686d50466011c33e820d011905be28c801d000e0dfc01781fb0fae0c94000833f100206b41ef8169003600340dc834f02de10d422483d302c601040c6823f1a9a06f408281b520ee40fc2358e3b0596022435481d58fc2117412c418d839a092c1768cc682df1f5c0b786d5193d05be0e6824b05da116476b80f3082e1b5477481b281c713b45ca86e281c32e040714097835a046c32d81a7005e07cc09d823d000207ec14487d70e9610f421d8097076e22e445e8ed712f22684416898f057625441548e61133a109a04bc1fb03e6046c3a5802f0fae000432d823d05da0bc4179824b1032206c1e88907114a025c4bc89a105521b9c115409792da262c50b804b0841022e321864119d214241bd407b86960d4403d8fee800f1f3c003800d069e0074296808b0a320f7c75287d3047a06e40d688a7027603840e68a2507720e3c17784bd138e27147db81b3119a23942bb865b0cbe434c08d814b0daa08cc1178ee3021a092a003c7cf003a3a941ef808b001a0d3c3e981b9035a001c4ac8285046a271439381d511fe3eac4ec824b08fa460c2d0813d22e9001e006801d069e3a940d681b9047a022c3e983df03c614b400081fb064a1cac1258007023600446ae8cb3138e2714179896f13161bdc37a8261091608c40fe881903fe241c2994007801a00741a78ea50a3206e404587d3064a1cac12583df02d2006c11f800707521b340b186b102de407c3d54007839a1f4c1a7818d012e001a0eac7270e56090c62c41c58916122402440f189321c2201ac03502c21dc200ec803003903861a780e0803b203400e40e18f9e06e40e688a7064a0bbc23d401d8a320a8c1ef808b01e200341a787cf03e606e40e681ad0fa617f400e80e1114e0bbc0868113023503863e981ad001a06e40f9834f01e206344e3896f012e04340d3811b07fe314432d84350442472c1ae82b903fe139a04bc9c51316271c4b781ad03e600040fd8325178a2e9c1308231021a07f40d38cfa803b073404587cf0bfa1f4c0d6800d037207cc11e834f07be078c0d98353012e229c177838f0772289400e8fb7138e27144e6865d0cbe23344728831103e0c3c1ba83f111620b8c1394097835a07340f987cf001a0d3c1ef801b0116174c078857b0c5a06344e3896f038a0384142854b082e10ac80f87e701361c4404b8ebf023507160e687cf031a27144c581b3035a07cc11e800103f6001c63e81a7095e046a086c35d0555020e35c835d08e5001e36a810d01060f34003418d8bfa1f4c770895917890566263901e8233056c5f740f19006203428c82a3001a06e412582ed039a07cc3e7829f047a056408c83510c5a14b41a781ad01160f7c3e985fd1e6a3edc0f185c50226088432f80f90236206c4a5856f01e210d436a86b282b30034125829f0f9e15cc0dc82ed02b206ca070ce6f038a063407041c59e160f7a0dbc2d7034d06ae1f883f30327071414c40978356129411b81d50326025c0db8d4c835713e4153410f84f238a414d801681bf1ef42cf40dd8a52043a006c00d06ae0b42006cd17001a0374401829f0f9e174c12581b307be037c1d0832d114e3c740acc08b140a330a06fccbf0135037668b800d02b2003412580dd114e14640d981cd049e0cfc63a40dd874223b404d873301be2b5c875400d83561f3c40186a103561f3c4008215092e003406e82dd09ea01a2006c1ab0f9e04ec017824b036614640e6833f049e36744a48c7510f2229c00683a101722b5c19141ab83f608540d6824b059e0efc3e882e903e62f147b08d6f138e27144e688d9177e262c5d38d1704c2092c1df81b30a32073466180f3065a0be417b833707420e2415f813d035617f404541ab839a03cc11e855d14d6288c0e281aa85d32034125813b0a3207345728d1703650b762158bc8859f0d2c16782d18a320f7c68b823106810b3e68b810a859b208c455429983962952066c09f01990a3e2f78980848f0eec12342899a46) (ReplayFast.packedGroup 6 0x960078007004a1f3c0df8bc5064a06e4453914919fd00963e7800f0636001c04e80251a46069c883823d000207ec0f981ad0236229c1dc8cff08e2271c4e4897b117a0aec15482f501070bec17e837c804b003c18d8007013a1a6411e81fb03e62f140d68325039a229c1dc8cff1ade271c5df88bd065a0bec17e810d209e29ac1298936801f1f3c0008025010600dc0d38d2303e606b40dc800f06a6034c145400f83f61f4408d8007037e08f404e800f138e27144e4896f01de05fc53b82bb0cf60bb4179822b083a0b32007c1fb023613843e8823d220e15343168d1f19622cec14f83c3077e182442785850366049c0638979001e0aa417883e08107000400380250106441c0d38d2303e615341b681fb02361f44270808f1ec2296c23889c7138a272421f897b1316343c48982a90dee39844578f08811f001c1d88179053d020e1d0808f17fe03a44f1831d010604bc5a68a0918b618e2074c08f17fe0acc034851309aa1b546cc408f874208740878638804b0094003862d000202740478d23034e08f40fd87cf03e606fc5e281ad039a046c0dc87d109c203a44e389c5139225bc0938d0f191224b412040e983f607cc5e287d101d2046c270823d1dc2276c59d898100ea213c48188ab024e25e415483e10bb629fc4c6412792da240450b841d001903ce1f28f82811f0db404e81fb0f9e07cc0df8bc5035a0c940e681b90fa203cc01389c71ec2023c14f810d04a5009e69388cd117a0bb4125810d0366031c1a98f110cee009a047c7cf0fa207cc11e8f6116762fdc4ed83b1053e212c6a88b69021a023c41a834b01ce06cc20e8045018e049a079c1cd037e1f440f9823d013a03a4125810d04a606cc23380c716f6107404789c7138a272445e8a7f1316343c0068ba70f4622c45d6408f8fa21a647b08b3b17ee0ec44278b69122a003407384410ee50096003809d004a069c00081fb0f9e07cc0df8bc5035a073408d808f11da08742d985fd19963b82047cbff034e027404781ff041e2ec44b58bc71dc2106a047c3a113c60c741b18082804b0e84003809d011e23b410e85b31a8a0a340fd87cf03e606fc5e281ad064a07343e889fd0bfa271447f898b09a22e9c1308024811f001c3e781f3178a06b4192808f0762414c14f408f839a07ec3e8823d0d320e8404e8f611ade271c4e28bbf117a262c36a808f174e133c12981b303e2092c0798f7d14d615620fec92903f9023e36a8363137a011c18e8efd060e0acc0688787088a10940474279874223b413e84fa849f197c330893311e6232429e832b1ee6047a10ac65f0cc2229c1068bc716ea075459d884f04260c5c608833882c3119410a8161092611b403181bd00820e940ad8cdc847f219c42583bb01f908ce1d082c30a92026a0b0c77d0ef608cc0b0423b909608de52a8ae90f4505d657481748467124c020423199fe1fbc3e98191164108be0ba8a550e3e089622187a6842b11940b08063036905863be877b008205841b584470e024082106c7d5164107f6574850b14aa1ea20eac607144a2c820decb710475050630d861d02820dda0dac1b5088e407c034841b02b63c2a0dacba908350646396818d04ae111c80f418d88ca1f9a0bfc6f30829043e3f38d450bae043a0bcc9b3058504965f787e102b60e1a075c41b08ca2fbc3f0815b070e460c23684f906d5033627781b28177046410e4083a386489c6c540078546001a018c1ff1735007605d80eb024900361788516800f001c40081ad0062046c32d800d000e06e404188a7071e0bbc01787db003a04ec11e834f034e07cc28c81cd067e240445f88bd117225e44d088c711ce20b45378163070603341da82c50eae089413f843b1c1a28fa066c65b120225e4066416f847a00040fd874b00fd058e3ed81492475036e08d865b071e0bbc3ed813b047a073419f8901117e22e447a8979118e20b4612816914de0e0c066ca15019a1c74574881d109627b421e8c1c819b196c45f88c7120226844bc8ed70e621ea42808a550962165a018c00d000e06e4018809786a20d4c0d98801021900c60038083035a003404b88d711ea00c419286610cbe03343bc8c42819b229c0dc838f026a07cc0b48699047a092c64a8d370c5e03e42b94031800e200400e800d000e06e404188a7012e23d44af834f03e6033428c8163119e232447e80db131e00c20b1c8a7071e07cc0b4851902c505a61da8c6a82c706b4177838f061e081c188833f03e604ec612823d021a06cc12781d10321048e08681b2819b007409d800d000e06e404188a7012e23d4612894111ae0e3c177802f0fb60d3c12583b318e2368c1f88b65038606cc17181230ef2033446488e304fe0dd409e82610e1640143ef8560819b1a6417781ad0a5a0c44187820504961f6c50580cd045a22a4431412385c60b94453824b07660e3c3ed81ad047a00040fd8123119e2324416898f11c601fc13f874f0f2e052c204898082471a64453838f05de06b41a78311061e081401b81fb114e092c1d987db027608f41a781cd067e13fc091809f0c7610da04bc00d000e06e404188a7003a23fc4c580970a32200406d83250061036e3bc83ca8167098426b4031805e073409d833f14de08f400081fb021a0e9c32b81b316d200c46168d6100fd025e0068007037206b41a78083114e))) (q (ReplayFast.packedGroup 6 0x198432f8089042609741108338805b073400381ad013a310c46c832d049622f480386610059005600781f30ea6046c3a488a707723d6c232801501f606e40128c4300cf476c085401583e61d6c3ac81d5109622444278839114e09441dc87530e92001c0df81ad047a0834316809d011a092c033801511e61e5c1fb81730c3a01140e9841f09fa28748eb408d9886046a00ac1f30eb61d640ea884b114e09445128007037e027400a406784960cb44538b7519b622ec803802d8cbe084a00ac24b065a224444d88a7077208f4106862d005a25ac49988f300c615a42a88deb002a235c3308a1d11ca050402a8053083e1c740e9867f18e20822031c89b02e22ba430e8055083e19ec29e867f0cc228740608208805b092c196820d042a22ea012cb71037a019c8d54003801e08f40f981ad039a000c01281b900c6271c4e289c9139a25bc46c897b1a1e20c401681a70236196c60e8d53190246c421a822114c2092c04681b9035a001c04e834b06a606cc02382b91f1e105c633867b0e221c32046c23d039a25ec08d8c810372236432d91b114c2092c0f98d530442307421a896f07062efc4668007037e18b404e80fd011a1ef4709809b021e0b84047835d008e0ae412a841709e5023e0e682530199023611e897b039a046c32d91b101fa320446c8a611aa629dc45e82f306f900b60e68003004a018c4e388cd178e27140dc8007037e06b41b6800f0c5a02740b087d30bfa29dc079802d011a009c08687bf0ce219bc14f824b0626093c29882b4811b07344e287d314ee03cc01685fd0d32271c46c809d011e01cc086808c805b07342fe87d3138e2efc4668d27037e027412981b3005a0b240638f1101da27e41e7408d847a0a7c1258b771ee21cac07c808c81e70d4c091828a811f271c5df88d9039a06fc0478f631506048c125408f847a07cc4e48d0f139a20c407e81cd0bfa1f4c4e388d9138a06fc04e808f01e6094a07ec3c105c605cc3d1871f021d03ce53b869900ea22ac116810d1fc6092a047c9c91a1e271c693832b059208ba031c1b9000e06fc0d681f3047a003c04e8ee102c2069c08d865b011e0d2c1a9828b0366161c023813900c6136c30291b1087a26ac020897f1c5623142ad4063801e3b841a5828b0b0e011c09c80fd069a05840d389db000e027403189791aa60f840f1841a80c7276c77086eb12da301403187bd01e503f62c382b720c201042f3851103b2106c5b8846e81e70e0c04d839901920c540ff86d70835018e59d8062811f3b840b0811b0cb6276c11e86eb0c5a023c3de80f30c0a05ec8d8843d1fe225e44bf897b1a3a25b45e88c05118a268c2b483830aba049c709881d0b8621a407e83ab01820c4429f83e50cf21e8a079c6eb047a3b840b0811b011e1ef4316811511ae23d44bc89a1183a354c6408a6101e60f041718f8102e60e5c08740f38f7a276c770862d109604bc3f983b11b1a05d44ba88d31c262ba43d180f307c105d632d84650706026c0b58b7100d2144c22384d9082e0f840f28680825f212c3de87eb0a9e04bc0fe817500aa24e4416809a825f384c5ea8170822b196c4ed8ee112da2f4460283831c26026c1719061021e268c4bd8c1d1902153c08a8127883e1c7433d41158b86284c4dc410f88d2089204dc98110962074574841f1d7d023e32d89db1dc21fb459d8bf71096213c031897913423074640854f001a22ec49988c91c2605d2031c9811206213c32d896d14ee2404328800d083a225c33d84b5092100960018007037e07340d681f3047a0db4007809d06020e84012808f0fa617f44e389c5139227344b78bbf12f623fc687883100c6069c08d865b1aa63204089804f03da026c1a58329063a0bfc0ff80a701521a04016852f0b35026e6a981cd0bfa1f4c08981ed0cb646c46408c1d060208f43758115021e065454181b3024e092c17f8549015218dc04d41278b0e0c9c8e98363008e19545cc411587820b8c44a817308d20e6a087ca23130202a448189e480c7073401285fd0742001c13c87df23a61b540974003800e06fc0e681ad03e608f41b6800f0c5a02743a487530eb6046c0b087d30bfa043c4e388cd00c606e453f80fb0006009c62187bf0cbe19c41258cd3075618ba07dcc430515000e0e689c7037223640f9875302361d240018f631886092a001c1b91392343c4e288ff138e233469381cd0bfa1f4c0f98753023606fc11e809d024e0e6416480c904a604340014063801e07343a481f30ea6046c0b080631a8a043c4e48d0f138a23fc4e38bbf11b2349c4b785fd000e06fc0d6823d06da18b404e83a104f2026c388816b036a049c07d8a83069604540d941b58742073435c91d3025f133c12981b31972092a07dc16b074217f411e836d024e0f0c54181b30a92036412589e301f607fc19987bf0cf9049e3e9875b0eb20944425887d03fa107c2dd8e7b043e14fa087c11b1eb6310c14f40ef888e1362047c0250fa61fbc1d883bf1b1a24846a2823280d710747a540258742119410e802501361c0c0ad8388804b087439a81b4801f001c00787cf178a0c94453802500d606e2012c007001e00943e788a7064a06b45e281bf03e607ec000831b0c5a0274180808f01d300dc0d3408f877233fc6b789c7138a27244b7898b1a1e322433e8ba70f42398426e81e710c1) (q (ReplayFast.packedGroup 6 0x6c03981b90236198c702401b8dc2120200ac00301060db400f800f000618b4003809d047a1f3c0f981bf039a00040fd8bc50fa2005408d806303720d4c0d98587008e1b84660901f00363f342fe89c5139232cc47f898b1a1e0bc42688a1f03b60e7c245807080371f4400d818d138a2fbc4c5815b15d6076a00fc00f0006001c04e87cf03e606fc03388a7041a0ee4047806d02361d4c67f89c7138a27344668831003e080c0dc838f05de32a47028e091ee6052c40b401f8e5a229c232818d003e0e3400580310371023e3e788a70772001c0e681f3047a027400081fb178a3d844e389c5139a262c418808f0236198c0ed8d57117a06e41b788a124960fc41f982530366002c72284ad0325023e3e788a7077207cc0fd8f61138e233400381bf040601ce45381b90332048a033c00301060db400381bf039a07cc3e7823d001e000c316809d000207ec5e287d1002a046c03385fd1dc232cc4e289c911fe262c687806309a2287c0ed839f0372122c0f8807185e620644118929116a142c5d687a480cf07ec00381f3178a005408d86630fa200040e681bf0cda027400d89c7138a273469388bd131620c450f81db04c21b8403181b900ce159412980471982407c0c681190711019e11e862d1c8a2e8478885370a7a06cc25980b901920c242c385430b86070c17283f8802b1b1c00a84ab00ce01ca036c07100d9020e39686e11aaa18aa033cb631a92019a039cef90d5e0264222811680e31cb436389f1173610b4214914517b21292018cca90dc200c2036c4650e5a007c0c686c713e22e6c15891450312106c2508c9f08ae1ca2033cb6316d212ac22280b480c70e84925401b802a35941d8812503d6063200ac0eb0029003e001800f06a22284085400f800619b43168007013a1f3c0f981bf039a0a7c125800f114e0cb4106801b03f6018c7ad85fd1e6a3edc4e389c5139a3cdc46688d911ca20c40d98c9501f222840dc838f1ee632a41ba88171e59018e001872d0dc200b6699841a803f144c21680ee803708f47b0801f138e06e446c88b3004d003e00381bf04960a7c3e7823d000602741b6800f0e5a064400d82790fa63d6c2fe811b0372271c4e685c5056a1cac333866505da233441880f90b7a16ec7b98b1a801f092c14f8007037e07cc3e7823d000618b404e81fb1ec2271c5df801f0372003c2fe89df004f22840d9401f9ec2273441887d1138a2a744e388d905da2ddc7f18a7b1c0222f407c88191046198c44888ab005a08b200dc0030e5a1b1c4f8842d0c55003e23283a1017608741c38cdd001e362a00ac18d21ca27c2007c73f17fa1adc00d84a706d5000e3168007013a003c001854d01d208f43e781f3037e06b400a8071064e009c08d87530cb6018c0dc841500e61f4c4538cff138e27244b7897b117a343c6a9804f003d018e1a980d2802b06b400381bf03e61f3c11e800f000603a42a6862d013a01c4193802702361d4c32d8015041a229c67f89c7139225bc4bd8d0f1aa6013c20a88bd003f0bf43a98cff138e25ec6a989ad139a20c44e48d0f138a23fc4b7830300cd00560d680270236196c0df81f3047a03a4316809d082a1f4c03981b9002a22f408988bb1346271c300860312d6232459d8e13003d005617982f10fa60c9c11e862d0b0a06cc06380151aa625e44be897b12da2f444e489a305be293c59d801f009216f4031401585e60bc43a98083138e27144e489cd12de349c4bd88ff1a1e20c41c189ad060601b429f801507c2180c0d040838fa60b7c5278b3b07c101ce1d0817913562824084833d0c720d8418f407184960a7c0d68007037e07cc3e7823d000603a42a6809d082a1f4c03987ef138e27144e489cd12de25ec47f8d0f1062020c08d865b045226b46a98d5f117a3df4181804f05da01b404686030b2e166c0d08403027e01c433d408d8cb6212c28d8899083a34b2041c037000501ce3e78753006e046a033c06d00ce180c0a4859a80db1f4c30084e50b2d019e17e82fb07c2146c1718403021e051406f4027804e019c3be833480cf009c67c8f9280c7107429f40278896328431c400380061f3a00fc84b013601540fe401585c63e041cc810e8007003c3168007013a000c10681cd114e005467f89c7004e0d2c031832703e633fc4e48d0f138e25ec4b789c5035a08f400f81a70236196c6a98c81009e46c44808d5705f60bf440c8823113224a4455820904562ec41718404803f1b5400f4063869606b4003809d065a0d4408588bd00ce161c023865b16e2046c36a80630e161c34633847713b201b2031c08904ba097c10b87cc804f07cc00188a7002a33fc4e688311392343c0e68007035a08f4106862d013a0234013807302d203f41c786b9034e133c0dc4027864e07cc67f89cd1062271c4bd89c5039a06b411e809d004e069c08d865b1aa632040418900804f2efc693896f077207340df81f3047a027436a8239021a1acc12981b3011e10d42aa85590c0a039c07689811096413c50e8063004e06e2046c8a719fe273441889c711b20ee411e832d049620ec45e9007198607bc32d865f01f22874449862f005b0b8c3cf8173067500560e681ad03e6000c106800f0e921d4c3ac875b023600544e3802d188603ec0dc834b11b2001c453820d013a0cb4125810b00ce22f402386d5200a) (ReplayFast.packedGroup 6 0x71c0e688bd1052391417e82fb08760024498850d187e191c0e88365138e2efc08d87d5037e04ec11e809d038e073445e88290aae0bf417d814e80171f3c0318011002a0174453800307720d944e58965000e06fc393800b235616cc25b805f00d206cc1ac9136802b06b400381bf0f9e018c00887270dd6027414f824b002a06e41a882ed0132007c45387d5071e0d940c589c7138a273413088cd11ca20c4141895b1c263dcc5068f7d032d007e03180110e4e014400880630e4e00d401f40158f9e018c008801f114e06b400a811b0cb6092c003809d01320dca012c7270eda1c2424e91ab00ca009202ec727006a00fc028c44704ad00fe80f8f0b0835007e3938035074223b41c484b70936469200ac06300221c9c001876d010e3cc4140870b088e002c8d584b7098a128c0de824504f60a9413b83dd0646010406880ad01220702008c0630006001c00a873703be07ec00881dd055e071c08d866300ba0142008c1fb00c6000c00381df037e1f3c09d823d002a027402885ed0b6a00fc0dc808f02360044254801f196627144e580830147259427b408f800604ec00381bf00a216d43e785ed00c600540ef809d0e6e023c01f81b91c5a06cc19381fb0fa2340420b8537126623f42cb8489052a16140e6403f837e04ec2da87cf0bda07ec3e8809d0146046c00886630952007c659803f138a229c09e898b07422bac37b40a3837e04ec2da8737013a3a1c3618d01034a105c453853712662f1c314408f8b6a1f3c2f681fb0fa208f414f824b1a4215144e389c51396105c69388ff13162a744b28d010a76166c268859709ee046c00880a10f1a122424586630dee206c1328980811316fc1ed4051802a0144031408391fe1f5c2cb80730916003443f407397a201ca028c737005b1b6c016401580c6000c00381df03f60c9400a8051055e071c02ec585000604ec00381bf0b6a1f3c2f687d1047a018c3c8809d053e092c69083730e5627144e588a7037223fc4c58f7d153a25941d084d10b36165c09e848b09120e2440d826114821d9437b4051800604ec00381bf002a1f3c0fd81ad064a018c0ef8791013a01442da85ed03f61f4411e811b002212a4659803f138e27144e582c90152349c4c589651b7214dc1cf81db09ee190420e869303e209940244051800e0274001813b037e06b404783270b6a1f3c2f687d1047a018c34c808303720af40e680510aaa060402e89c7138a29fc47f863080bb04ec2f687d10d4a1fb4497876300b9020e001813b000e06fc2da87cf0bda1f440d680630f2202741808089138e27144e582c91a4e22f447f89651b7214ec2cb805f0105023e2da87cf0bda1f4411e829f049634841b989c7138a272c693839d11fe259429d887f0b3613dc10f40158006001c0be87cf002a004408d81ad064a07ec0318003000e077c0df809d082a1f4409d823d039a0cfc0a982231f7e391405389c7138a349c5df898b1b7215540ed86f5087607c40eb4015800e000c0be801480e30344190401581320c940fd80630006077c20a86990f9e1f440d68007037e000c09d80630f2202740e680a30372023c00a8941138a1fb43a48070802b073409d8f8b0fa208f44b6890114ee0054179841d0352002433e89870d7d028e0e687cf0fa2001c031809d0112271c4e28bbf117a262c2aa843501461b3464f841a814710d43e780030276001c0df8c9d014e1a643e8823d00c6092c19682f7074229ac36686fd0dea09843a48fb1053641d435a4099800601ba047c1b90f9e1f4414f824b06a20bb448088bb11ea271449988c91ee636e417340898fa230c41258d210762414a041c6410146122428680cb10ca24c2039c8ff0a76087c2cd40718aaa10d456e4063800608d202ec13b037e16d404e81c7039a38b40288a8080673d9c41f85bf1d11000e4068002803f07ec33183b90fa2000411e80331dee1fd42de82fb05fa27144c5805c802b25b45e8890123761a0a007c5bd1d15000e0038003001e1f3c0f98015003e00c6396816c803f018c08d801b037200c400f88a680630ee41778070803f07ec3e880010ea60c9c0df823d0a9a18b404e836d082a16140d9801f07860f0403982f105e600c44e2898b143e0e7c022c48b009100c61e083c30fa21d4c52782c1108a213c41a8929110221b4022803080e70d4c33188bd0f82263446981db143e384c5438291109900c6063835305e60034080848b143e26344c8898b10e6231c4d0812107d6072c3d281830b76142a00fc35303f6198c0008753047a01c47b08cad05e20bcc4e68489090620c40d58399072e1dba00ac1f30f9e003c0018007013a0a7c125801f02361d4c00a81b906a20bb437080710e5a08c45cd8031138e07fc1c68d9480e307ec7b0817f1389005600180150e5a09e4036c6e10085005600f811b053e07cc3e7800f0ae2000c00381fb1ec227140bf80150659019e6ad863880c71b1c2c440318fce291c348401f806e003a00ac3a1000e1b84450821b03ee489c5fa838919ba1adc5fe80891b9e010412c81bb0ac6116c77a8d8b0d2d003e0018007001e007c1a5801500621cb403687cf03e606fc453811b041a0ee43a987ef138e233400d81b90dc206646998b9b0d1e06cc10c84290b0e011c5f98103019e04da018c0070f9e06fc0fd8bc5114e33fc4e389c5119a)))) (q (q (ReplayFast.packedGroup 6 0x2f444af84f7127a20c4125801b114e0ecc2da823d075a00d44008bef0366042c0f9816b03a20fcc3cf811c8037002c0018013074200dc08d801b0e5a145200dc003100207cc00081fb0cc61d2c001802f0fae0e8400381bf0016200c09d85b5013a086c37789e30172489c29d83891e1e24ca005c013000600bc00381bf060202740d6803f027616d400d88010252125400581a70236229c01d80dd0fc2009a01dc02f0276046c32d81f3047a07ec3a588530076073c1c9804d03660b644a6802a807716d401d895f12ba262c51785ef00fd00ee2da84f719d200ea026c5b5028a07a406280439a4e215a01dc07f14aa2702013c357063e010c8a9401b800600bc00381bf007e04ec2da81ad0026153411e809d0496006c08d865b004e1bac09a81f3034e00ec453832d0fb60ecc45c9213117a240445d882d12fa107c20e88e711ee25844a0893309da13dc674853b104e01d44c080c30172013448b88b50c360d6c21f8273038630747e38bb08077009c009801b000e00fc02e863907423c2c1078366804f06b400d811b0cb6092c001802f000e06fc01f813b0b6a02740fd87d7004e0cb419786f311721f04909896b12ba267c4bc898f11d6107427b880100750136125823d0366042c05e88dd0e8900ee45383b303f61f5c0d6811b0cb607cc0d382a90e96089c027803a804f000c01f801b0002004c400804d004d01468f88b90804f0e8431c820f13c634940c78496803700dc00940158bd60a3a009c0130036001c0df81ad039a000c017803f027616d419f80150236196c04e85530026002c45387db047a0d5c00881f3036e009c375805103660ebc256873300c23d9c3218ce900b6070c574805f1232254462540618fb616d4180896112be25746938bbf11fe123429d818114de28b202dc003005e229c3ed8007037e16d411e809d0c8633a40e1812b00be25444d185970f4611f402d405f9a4e2efc10840518cb616d42a987db0a4a336420f896112be258c4ae8bbf0a72343c66d8eef0bea1c7c070402783f600040d6802f0b6a196c11e81f3036e1d2c4298d1d145e10f44ae899f09ee3d9c373823a802b004c16b80028027000c01781cd007e004c09d8007037e16d4125833f0c9a009a009c1ad039a00fc09d8003005e001c0df85b504960cfc32681b3047a027400a811b0cb6014409a81f3034e0174453832d0fb60ecc00989ba80bb0d8c001802f000e0e84026824d23a626f418e871108a210bc264820f01e20342028c1ad0236196c01f813b000600bc00381bf0b6a092c32681b3047a027400081fb0fae0134453832d065e0ecc3af895d14660fb4321404d82360d8c0d68003005e001c0df813b0b6a02741d08011137a0c740d38043817207fc29d8971176100560e6803f0276000c0178007037e16d4125833f0c9a06cc02383630daa3bf4021877902ae23543588c6d010a111403880150bc640f438584cb0949010e0e6803f0276000c0178007037e16d4125833f0c9a06cc02383630daa3bf404e81fb064a1f5c02188a7065a26ec4809213086a257c20b80611d95010e1b183a106fe26f418e80d101ae11341e98fb0807f200c0014035875a1cfc2ee402d800e027429b853b082e02e431c8fcf14623b6a00ac3a1000609340ab40119002000a005c003000e0e841e880950585002637384f7109d000e003800300c60044004800b002a04ec3e781bf037217b42da8e2d036602c409d81bf0b6a1f3c04e802d035a00fc3e985ed0c5200d4453403f8e4e271c6938537082e251a01ac7270fda1fc43a483b101aa0092016c7cf0fa606e409d823d0f2200b4453862905de375c4e281f9120100b62da87d30bda0db401a89c51396028c016403586da16d43e985ed05be24bc3f8802d11ea257c70e86430c82068c1f584e300aa0cac499818707d21182016cbd114262f4429b841d14ee2dac0394025809a38ea00ac00b0006001c00a801f81620aba00ac011003e002400381bf0f9e1f4c001813b0b6a17b40318015114e010c31487ad138a11f4677401f835a002400381bf0f9e1f4c001813b0b6a17b418080110dd6027400a88a70c5203dc4e389c513960b2469388ff12ca14ec29b8db90b36165c02f841d0142137424780cb10ca248a00ac009000e06fc001813b0b6a1f3c2f6800b013a0e840c3893312ba14ec02f80b90a5606ca005c0090006001c04e800b0cda00541a8823d02761f3c0df824b037217b42da82970fa60bb471685c50e5627144858c3b03de23fc2cb859b080e02940cf882110da03fa00ac011001620cc031400b8012018c00887270006001c04e801f00161f6c09d87cf037e06b412585ed0b6a18a41b980151389007e04e813b0f9e06fc0d6824b03720a5c2f685b50fa62714395801591fe090c73a8596801700240088003000e0274180813b0f9e06fc14f824b114e17b42da87d3052e0e844e389c51396349c47f89650b36017c09e8bf51e1633741f1819503c214ec00580b906960c7a005c9c711b2349c4e282c90a7601cc04f87d88013004403180090e4e00b2004c01100c6001c04e81ad002a00240dc809900ba229c17787cf07721f546eb811b06ca196c6de400980c6004400a805d114e0c9c0d687cf0f22000c00380250236196c037800b095a10541dc8365139625944e3811b0faa06fc09d823d013a) (q (ReplayFast.packedGroup 6 0x8f419f8089033900b600188030275009640d8014804300245cd8e630e5a000c1e880810042356c0ac8faa804302d47e1401d8012000c396803c802b21a44c080ff0ce500460e8801d0f3e207c40d884f002a141c32340098006002c003803f0012200400840198ebe23d431a8c70802304ec0df85670ada071c1578565035a02740f98037034e00642c2895f11ea046c32d802f0b6a08f40dc824b06a20bb400881cf01920e6470983f91192234445d882f10b214fc2ca8143083a19143ce87991145004600882ed01c626844bc895f11ae00bc2da823d004a285401085eb0eaa1cc43228c1d0f4e00041f584350666039c2e38f4d0ac50096176897912be23d446b85b50bde07241de8c770c8a0ccc3cc879d033e03d460e88a31492100c4b588fd0b3100862da809b142a2604425884f12e625bc40e8ae910d620bc20f88b70a7e11fc0608ead093d006609d81c7055e161408d81b90cb606fc017823d013a092c1a8800d05da24040fd87db114e00bc32d809d03720bb448087db180a384c071896d070623fc2da80190136136c2f583d3004a0c440608a490e3a2ba443d8020804b0e34033402185da256c1888205043e047c2428598803330141768e13005e065422880190e223f8431c401985da25b45d88ebf1492293407a81470155002600188010011003608d824b05da1bca004c1ad0012000c017803f0276001c0df800b03721fa404e81f3034e0064006834b06a606cc010894112be25e44d08585027616d467484f70236011c32d823d039a0cfc2a98f8b0c8629540e1803b0422017c375893912a220b41c18057104a26e449181811c961f6c09840218006002c0dc800d06a606cc1a58007005e06b401f813b001207cc0d380190236196c0df85b5013a25b45e88383001e284c29b853b15b60f3c18287110002078c48087db114e0f441a18105020611440788024801b001c001802f001606e40d6803f027600240f981a700320c9c0df85b50fd2027400688f51282257c4bc89a109ee33a40168021039e2d941cc801707f20bbc0d84021827607cc01785b509ee046c02380350042034a023c71d083e2e1419540218b6a0744063807713aa31fc010403b80023e140fd4035805e33a4193823d0fd20bbc4538035207e179c4a68641056e14241c883ef011500d611e8749124a38341108a55035e1e8c2288000805b04ec01785b5039a0cfc06d8cc51dde229c0d980e707a2024a006c003000e00bc00581b9035a00fc09d800903e6069c00c811b037e16d411e809d12da2f446028383001e0cac509853710862b6c0d4841d001a1c44000830f071a0e3c453801b98323bfc126807d08a21c2200cc11b037e16d411e809d04960d4417680e3002e00644af84f719d2212c008883f013625c4195401187062f2c0084019837e0bb400b80e30cb608f404e896d17a21bcc2078adb0706284c29b838f15d20f3c0d488ad044e09d40fa40098006002c0dc8097000600fc003800b0372200401781bf013a006446b894112be26840048129027616d40e6833f198a048a004c1f30d3200bc09d81bf0b6a06b404e824b05da005c00486b900360924546401b827616d412582ed002e33a427b823d039a0cfc4ef8ecb1dde15540d985050a1203e421a804708ea105c69d8933127a23f44698011108620fc088891510f6484c22087db080605342cc401781920e647124009806e092c176813b03e600bc0df85b519d213dc34c81ad047a1fa40e6833f13be3b2c77785550a1203e421a80090dd6280400b8221046e08fc7b84009837e16d40f98ce9035a00040fd828700d6002200cc02f027616d45e8800f20d6284c29b81b3021a06b40d48c0512da00bc12582ed0022256c1e7838d071e078c33088a7003219f435c8a770fae07ec3bc81570d5e0f54222815c80331c4400087790e1609843b081f4802f36243b5401385de08f445e88bb11ce26344998163001e01fa008c207072e256a005c003000e002c008880311420aba008c00b000e000c008803f055e071c08489b305b20f5c4a683d8802306b40058003005e001c0df823d0602027412580110dd604d440181f3038e04ec2a685b50026046c0d3865b002e229c19687db076622ec45f88b9117a25ac4ae88f3118e25f447384ed00321c7438f801b1abe307401680050872100c04685ef0b2d00b63ed816680371d543ca879306f619141fa861b0029006632d87db117a239c45c897d1176267c4b58ed70cfa1cc420f80c304e60a440f38f24802f002c00380030022200c0e382af005e0e8412686391e16005c0c291d28023002c001802f000e06fc04e800103f60c943eb80130022229c196832f117e22e44cf88c7131e00fc09d85b51002046c3eb81ad047a07cc0d3874b174e1e8431988f88023002c2b28007000600bc1d08803055e071c0088051008e0d8c4de831d1d3a03641078307003202b2009c00b000e000c4018037038d002e00180130016039400d4027882e1c1a00dc0270016006c0364027804e046c001802f0036229c3ed832d000e06fc0058803027616d4336809d000207ec33186f31176484c45c895f1266105c4c784f70a7600b40f9874b02de287c37b8053017e122c13783c8805b1cdc09640278006002c0178007037e200c09d85b5002600b400381bf0006002c401813b005e) (ReplayFast.packedGroup 6 0x2c0dc8011007e04ec0028013114e00bc3ed80090e5a001c0df85b5013a2f4447f853720d6105c0d987b708fa39f42cb80b7067d004e004872d00060f446c6801b074a2fcc001805900410016001802f000e06fc008803f027616d40f9823d0012002c0dc809d000207ec00288a705de0e3c00b801505ca09a401188f512be004c6748e2502d22604060802510360804443830e804b00bc0fd87d7000219a424588e90df9008e13482e5071e0bbc3eb823d17a223944c5888914260dd410083b5038a1bea00bc4f702c6238c4ae40158006002c0dc8005114e0e3c17781fb000200bc00381bf002200fc09d85b503e608f4004809d002a23d44af80131c4a05a4063808b0366179c19f81290055004e01787d703720d4c0d98d2b0236198c3a58012802b0bbc01787d7027616d411e8bd111fe262c0078a13006e0ed44268a1f0b2e046c094833e800b000c01781fb0fae000400381bf002200fc09d85b5064e07cc004866d001606e43f4809d06da005400b88f51282257c27b8ce9004e008c00282e507e20e441638265004a3894060802d0cd60db401781fb0fae000411e802d0cc619a408d8821025222040a68028805b23a437b40258f7e1bdc4c689931a4e48bc150402387a206e4017834b06a60d0c0d9901101ce3bbc0e64005800a001c04e8003005e002c0dc81bf03e6004401f813b06da002400b89a112be13dc2da8ce90cda0054013803303f6000411e866b0fae00b445d81e719790016003809d000600bc00581b9037e07cc008803f02760db400480171342257c27b85b519d219b400a802700660f440fd87d7047a008c00280c114263894499893d00f6262446986630e96012c534402383f60094334802280671efc17982f10045009e01781fb0fae000409d85b5039e003c0648f67126624f419f898910b604a42c98a1f0235008e0fd80010b6a08f401a4017813a19b40df801503f600bc2da8bd120d614ec0d9801705ca009c182802303363ad427b402385e20db40fd802f0b6a08f404185eb0045009e0178d2b0de6046a011c02f17a214ec509898b06da07ec3eb8001047a1efc18580831112179c132903f00921d2424586f4802f00bc2da8bd10a7614dc007898b11fe0f441b681fb000208f401180170bde13440ce40178cd600bc3eb802704c209ac1c5884d18b9005601781fb000216d411e838d07320e5c60c8eff027a098400a895f09ee005c01940278fae009a019c36d005e07ec3eb8001047a00b433186690cd6046c0948028805b1f5c45c898f004f1bdc27486fc802f0bcc17883090ede14ec6d980de802b0db401787d711fe262c011859b0cd6179c8da86f6802307cc001802f000e06fc11e800b0372092c1a882ed005a16d40088015114e0e3c1d98e25004e301c46b88f512be3254612816907e233a4427884b05ca21ac01985e91d59005600880090e5a000c00581b9005e001c0df824b05da0d4401685b5002e07cc11e809d06da09c401d8e25018e03040d9802711ae23d44a0895f134213dc674801500aa0a3417287dd07e2070c1d883bb048e21f4481814d007a253482387fd0082041c3fb8155108100f602a802f0b6a33a4375862d049608f40e6833f1d96155421a803d023605dc21d8201091e256c03c8598807b1de46364015800600bc00381bf0b6a33a427b86eb001606e41768017047a0024336803d0a9a005440e84ad203e0112013c007037e002400581b9013a2f446028537004e256a01dc011005a002c1a8824b03e600ec46b895f1342002c0dc8397071a0116001802f000e06fc2da80090e5a1bac00581b905da005c3368515007b16d4316823d039a0cfc765808b0a1235f46c486e3103a057c3d189830d7900ee0018011005e001c0df802d0b6a02745e88537082e0024396850e8023000c00581b9005e001c0df824b05da0d4401685b5002e07cc11e809d03f60044453838f0766389460380c1006e235c47a895f184a05a41f88ce9109e212c172886b006617a407f8c8c806f0e3c3eb85b517a2239447f816306ea09a4137826d11f217ac53c40118006002c0dc802f000e06fc1258351005a07cc004809d06da004201ac76f004a00d428484191c42349c45b40358fae2074412898111021d440a686f502ca167a012c1fb000208f440f804910860b8c3a885090f49008e5e8853b0a6e284c47f87d700763884011401183f61f5c17685b5047a19b40088e25018e030401286630cd219ac08d881f103621fc01a88d712be13dc674821f002a1534014403597a2301429b895b082e07fc5e940298b6a18b411e81cd067e30cc01b89511282257c693825a804b0bb42da81fb0022389406087d7000208f445c88bd0f8200d44c788f712c2234c27b8ce912b63dcc14882010776011437d40118fae0bb42da8017047a0e5c01a86690cd600a42a6803b10e2235c47a895f09ee33a40088025142624cc49e88fd11a60eac01e8509090619242cf83e7014a0cca01ec847113e082a01dc7d717a223fc509853b103e1dbc43f8f2a80530bb42da80170c5a08f40e6833f005213dc67b899a805316d4176803711ae25044af80290a123b2a01bcbd100e6284c5b540358fae0bb42da8017047a22f445f87c1242620dc4a88961105e237c27b8ce9142614ec01a854d002a21f440e84831e5500d62da853b0c5a))) (q (ReplayFast.packedGroup 4 0xbbc1c7801511ea25044af89a1001e005c14e829300360d2c1a981b30b0a073419f864303860fa402f902880370b9409d802f0b6a229c1c782ef0fb6046c712816907e20fe403b8ca901820ec40d988c90036199c45d401783e6001c001800b001219b4008803f000a1cb400e813b0026005447a894112be268400782e500aa00bc0df85b519d206e4453801702360274010834b06a606cc2c281cd067e008c4f48643120e24241f4884b13da016c131869d1115008e001800b0372001c04e802f037e07cc008803f0276001400e811b0026229c00a88f51282257c004866d0e5a2684007802106a606cc1a5805505de1f6c2da81cd067e27a46dd842300b61a6c909402185ca16d41c782ef1c4a05a41f883f9018e03041d881b30036099c10088871951006e11e801b2022073200dc1771d95003e04e802f037206fc09d88a7001e0e3c17787db0dd616d40f9823d0036057c28484bf096a294c76586410a6e070c0e881cd0bce24cc0d9810911c623f42cf813d02a21c2c05987fc803706fc09d88a705de1f6c2da81f3047a008c1a981b3003600840454023827616d41c782ef047a38940b480c7011606cc010c585067d003e1c785b5039e003c06481450085006e08d813b03e60b8c3ab8b810f4a161428481cd015e1a6c4f440158006) (q (ReplayFast.packedGroup 3 0x3c08d800d0cc60062007c1c7055e15940ee844b0eba18e43638e6b0d661a34521878305b62cba000c005000e000c0e382af00160d442b28009037200bc1b6800f00021cb4138894d0c7211e428a83d300820e8c1d29175020e2fcc7dd8e570266158a000c11b04960bb40df823d013a00040fd87d7001a198c3a588d7117622e401686e31192263c7098a1f00220e5c148895a8023120c426883f077a22b47848330801f000c0028007007e071c2b28009089600e43638e6b0d662fbc3c18da7074a2742002c0031002001c0df80090cda000c00581b9005e02740f98011007e04ec2da80050e5a007400988a70fb6) (ReplayFast.packedGroup 1 0xb4c0018801000a001c000803f003d000600280090006002c0dc800703e600fc0e38001114e00c412583b3071e00bc0df813b0b6a0bb411e809d03f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h32 h59 h60 h62 h84 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3292 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z850,Z3932,Z850,Z850⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,(R Z4011 u62 62),Z1043,Z1043⟩,Z1858,Z2565⟩,⟨⟨Z500,Z3625,Z500,Z500⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R u100 Z2264 100),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3951,Z898,Z898⟩,(R Z1715 u36 36),Z2427⟩,⟨⟨(R u1 Z373 1),Z3496,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,(R Z4030 u62 62),Z1079,Z1079⟩,Z1892,(R Z2615 u59 59)⟩,⟨⟨Z548,Z3668,Z548,Z548⟩,⟨(R (R Z1319 u89 89) u122 122),Z4139,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u121 (R u105 Z2102 105) 121),(R Z2778 u62 62)⟩,⟨⟨(R u7 Z700 7),Z3827,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,(R Z2302 u41 41),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R Z3973 u60 60),Z942,Z942⟩,(R Z1769 u36 36),(R Z2456 u64 64)⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4066,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1925 6),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨⟨Z586,Z3718,Z586,Z586⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4155 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u105 Z2147 105),Z2797⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,(R u32 Z1543 32),Z2342,(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3995,Z1004,Z1004⟩,(R u100 Z1835 100),(R u57 Z2497 57)⟩,⟨⟨Z468,Z3582,Z468,Z468⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,(R u7 Z1967 7),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,Z1411,Z2214,Z2819⟩,⟨⟨(R Z791 u96 96),Z3909,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1584 u96 96),Z2378,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3301 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z866 u20 20),(R Z3936 u62 62),(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1661 u41 41),Z2404⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3458,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4016,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,Z2580⟩,⟨⟨Z510,Z3633,Z510,Z510⟩,⟨Z1275,Z4127,Z1275,Z1275⟩,Z2025,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1479 u89 89) u125 125),Z2268,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3960,Z916,Z916⟩,(R u100 Z1722 100),Z2432⟩,⟨⟨(R u1 Z385 1),Z3503,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4052,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1903 u69 69),Z2626⟩,⟨⟨Z552,Z3689,Z552,Z552⟩,⟨Z1324,Z4143,Z1324,Z1324⟩,(R u121 (R u105 Z2109 105) 121),Z2782⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1526,Z2311,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z981 84),Z3977,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u100 Z1778 100),(R Z2461 u64 64)⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨Z1132,Z4070,Z1132,Z1132⟩,(R u70 Z1940 70),(R u84 Z2677 84)⟩,⟨⟨Z596,Z3724,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4159 u60 60),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2161,Z2806⟩,⟨⟨(R u32 Z749 32),Z3884,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1553,Z2358,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3999,Z1013,Z1013⟩,(R u100 Z1840 100),(R u57 Z2505 57)⟩,⟨⟨Z475,Z3594,Z475,Z475⟩,⟨(R u84 Z1196 84),(R Z4088 u62 62),(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u7 Z1974 7),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R Z631 u69 69),Z3764,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u84 Z1421 84),Z2227,Z2824⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1593 32),Z2383,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R Z3313 u96 96) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z875 84),Z3941,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1876 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z521,Z3642,Z521,Z521⟩,⟨Z1292,Z4131,Z1292,Z1292⟩,(R u100 Z2042 100),Z2753⟩,⟨⟨(R u70 Z679 70),Z3808,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),Z2285,Z2859⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R u84 Z926 84),Z3964,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1736,Z2439⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3521,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,⟨(R Z1344 u59 59),Z4147,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2130,Z2786⟩,⟨⟨(R u71 Z720 71),Z3840,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R Z2326 u125 125),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z991 84),Z3983,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1789,(R u128 Z2471 128)⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨(R u71 Z1146 71),(R Z4074 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),(R u100 Z2681 100)⟩,⟨⟨(R Z604 u5 5),Z3737,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u32 Z1381 32),(R Z4163 u62 62),(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2177,Z2810⟩,⟨⟨(R u32 Z758 32),Z3897,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1573,Z2365,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4003,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1846 100),Z2545⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4115,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R u100 Z2254 100),Z2835⟩,⟨⟨(R u1 Z809 1),Z3922,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1609 32) u64 64),Z2387,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z884 84),Z3947,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1698,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,Z2594⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,⟨Z1306,Z4135,Z1306,Z1306⟩,(R u121 (R u105 Z2093 105) 121),Z2759⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1493 32),(R Z2298 u41 41),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z933 84),Z3968,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1758,Z2446⟩,⟨⟨Z421,Z3530,Z421,Z421⟩,⟨(R u7 Z1113 7),(R Z4060 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨Z578,Z3712,Z578,Z578⟩,⟨(R Z1348 u59 59),(R Z4151 u62 62),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2139 u41 41),Z2791⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),Z2333,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3405,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z1000 84),Z3987,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u100 Z1828 100),Z2483⟩,⟨⟨Z459,Z3575,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4080,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1952,(R u100 Z2685 100)⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨Z1404,(R Z4167 u62 62),Z1404,Z1404⟩,(R (R Z2194 u41 41) u59 59),Z2814⟩,⟨⟨Z778,Z3903,Z778,Z778⟩,Z1579,Z2372,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4007,Z1035,Z1035⟩,(R u100 Z1850 100),Z2560⟩,⟨⟨Z490,Z3617,Z490,Z490⟩,⟨(R u57 Z1232 57),Z4119,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1997 71),Z2723⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1452,Z2259,Z2843⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),Z2392,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3293 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z852,(R Z3933 u60 60),Z852,Z852⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨(R u71 Z311 71),Z3452,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,(R Z4012 u62 62),Z1045,Z1045⟩,Z1860,Z2566⟩,⟨⟨Z503,Z3627,Z503,Z503⟩,⟨Z1271,Z4124,Z1271,Z1271⟩,Z2005,Z2730⟩,⟨⟨(R u70 Z667 70),Z3794,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2265,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z909,Z3957,Z909,Z909⟩,(R Z1716 u36 36),Z2429⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨Z549,Z3670,Z549,Z549⟩,⟨(R (R Z1320 u89 89) u122 122),Z4140,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u121 (R u105 Z2104 105) 121),(R Z2779 u62 62)⟩,⟨⟨(R u7 Z701 7),Z3828,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2304,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z950,(R Z3974 u60 60),Z950,Z950⟩,(R u100 Z1773 100),(R Z2458 u64 64)⟩,⟨⟨Z433,Z3550,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4067,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1926,Z2674⟩,⟨⟨Z587,Z3719,Z587,Z587⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4156 u62 62),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u105 Z2148 105),Z2802⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,(R u32 Z1544 32),(R Z2353 u62 62),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1006,Z3996,Z1006,Z1006⟩,(R u100 Z1837 100),(R u57 Z2499 57)⟩,⟨⟨Z469,Z3589,Z469,Z469⟩,⟨(R u32 Z1172 32),Z4085,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1968 7),(R u100 Z2690 100)⟩,⟨⟨Z625,Z3761,Z625,Z625⟩,(R u84 Z1415 84),(R Z2221 u123 123),Z2820⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,(R Z1585 u96 96),Z2380,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3302 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z868 u20 20),Z3937,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z315,Z3462,Z315,Z315⟩,⟨(R Z1054 u69 69),Z4017,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1869,Z2583⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨Z1277,Z4128,Z1277,Z1277⟩,(R Z2033 u36 36),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1480 u89 89) u125 125),(R u100 Z2269 100),Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z919 u20 20),Z3961,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u100 Z1730 100),Z2433⟩,⟨⟨(R Z391 u41 41),Z3505,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1095 70),Z4053,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1904 u69 69),Z2627⟩,⟨⟨Z553,Z3690,Z553,Z553⟩,⟨Z1325,(R Z4144 u60 60),Z1325,Z1325⟩,(R u105 Z2112 105),Z2783⟩,⟨⟨Z709,Z3835,Z709,Z709⟩,(R Z1528 u96 96),(R u105 Z2313 105),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z985 84),Z3978,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u100 Z1780 100),(R u128 Z2464 128)⟩,⟨⟨Z442,Z3564,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨Z599,Z3726,Z599,Z599⟩,⟨Z1375,(R Z4160 u62 62),Z1375,Z1375⟩,(R Z2169 u122 122),Z2807⟩,⟨⟨(R u32 Z751 32),Z3885,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1560,Z2359,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1017,Z4000,Z1017,Z1017⟩,(R u100 Z1841 100),(R u57 Z2506 57)⟩,⟨⟨Z477,Z3596,Z477,Z477⟩,⟨(R Z1213 u96 96),Z4089,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,(R Z1424 u96 96),Z2230,Z2832⟩,⟨⟨(R u1 Z804 1),Z3919,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1595 32),Z2384,Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R Z3314 u96 96) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3942,Z876,Z876⟩,(R u105 (R u65 Z1681 65) 105),Z2413⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4023,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,⟨Z1293,Z4132,Z1293,Z1293⟩,(R u100 Z2048 100),Z2754⟩,⟨⟨Z682,Z3809,Z682,Z682⟩,(R u32 Z1484 32),Z2291,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z928 84),Z3965,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1744,Z2440⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1914 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,⟨(R Z1345 u59 59),Z4148,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2135,Z2787⟩,⟨⟨(R u71 Z721 71),Z3841,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1535 32),Z2329,Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z992 84),Z3984,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1798,(R u128 Z2473 128)⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨(R u71 Z1148 71),(R Z4075 u62 62),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1949 70),(R u84 Z2682 84)⟩,⟨⟨(R Z606 u5 5),Z3739,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u32 Z1387 32),Z4164,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2188,Z2811⟩,⟨⟨Z761,Z3900,Z761,Z761⟩,Z1575,Z2367,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3434,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4004,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1847 100),Z2548⟩,⟨⟨Z484,Z3614,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2712⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1449,Z2255,Z2836⟩,⟨⟨(R u1 Z811 1),Z3923,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),Z2388,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z886 84),Z3948,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1699,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3489,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,Z2597⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,⟨Z1312,Z4136,Z1312,Z1312⟩,(R u121 (R u105 Z2096 105) 121),Z2760⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1506 u62 62),(R Z2299 u41 41),Z2871⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3357,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3969,Z935,Z935⟩,Z1760,Z2448⟩,⟨⟨Z424,Z3534,Z424,Z424⟩,⟨(R u7 Z1116 7),(R Z4061 u62 62),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,⟨Z1353,Z4152,Z1353,Z1353⟩,(R Z2140 u41 41),Z2793⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1539 32),Z2334,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3408,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z1001 84),Z3988,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u100 Z1829 100),(R u57 Z2490 57)⟩,⟨⟨Z460,Z3577,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,(R u84 Z2686 84)⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,Z1405,(R Z2195 u59 59),Z2815⟩,⟨⟨(R Z786 u96 96),Z3904,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1581 u96 96),Z2374,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4008,Z1037,Z1037⟩,(R u100 Z1851 100),Z2562⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,⟨(R u57 Z1234 57),(R Z4120 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2000 71),Z2724⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1454,(R u100 Z2260 100),Z2844⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2393,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3295 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,(R Z3934 u60 60),Z854,Z854⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4013,Z1048,Z1048⟩,Z1863,Z2567⟩,⟨⟨Z506,Z3629,Z506,Z506⟩,⟨Z1272,Z4125,Z1272,Z1272⟩,Z2011,Z2736⟩,⟨⟨(R u70 Z668 70),Z3799,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1476 u89 89) u125 125),(R u100 Z2266 100),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3958,Z911,Z911⟩,(R u100 Z1720 100),Z2430⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4048,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z550,Z3672,Z550,Z550⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u121 (R u105 Z2106 105) 121),Z2780⟩,⟨⟨(R u7 Z703 7),Z3829,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,(R u105 Z2307 105),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3376,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z978 84),(R Z3975 u62 62),(R u84 Z978 84),(R u84 Z978 84)⟩,(R u100 Z1775 100),(R Z2459 u64 64)⟩,⟨⟨Z434,Z3557,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4068,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨Z590,Z3721,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z4157,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u105 Z2150 105),Z2803⟩,⟨⟨(R u32 Z745 32),Z3882,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1547,(R Z2354 u62 62),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3420,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1008,Z3997,Z1008,Z1008⟩,(R u100 Z1838 100),(R u57 Z2502 57)⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u32 Z1178 32),Z4086,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1971 7),(R u84 Z2691 84)⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1416 84),Z2223,Z2821⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),Z2381,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3304 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z872 84),Z3938,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3465,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨Z516,Z3639,Z516,Z516⟩,⟨Z1290,(R Z4129 u60 60),Z1290,Z1290⟩,(R Z2034 u36 36),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2272,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z921 u20 20),Z3962,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u100 Z1731 100),Z2435⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,Z2639⟩,⟨⟨Z555,Z3691,Z555,Z555⟩,⟨Z1330,(R Z4145 u62 62),Z1330,Z1330⟩,Z2117,Z2784⟩,⟨⟨(R u71 Z714 71),Z3837,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1531 u96 96),(R u105 Z2315 105),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z986 84),Z3979,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1784,(R u128 Z2467 128)⟩,⟨⟨Z443,Z3566,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1944 70),(R u100 Z2679 100)⟩,⟨⟨(R Z601 u5 5),Z3733,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1376 32),Z4161,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2170,Z2808⟩,⟨⟨Z752,Z3886,Z752,Z752⟩,Z1571,Z2361,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z4001,Z1019,Z1019⟩,(R u100 Z1843 100),Z2541⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨(R u57 Z1220 57),Z4113,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2236,Z2833⟩,⟨⟨(R u1 Z806 1),Z3920,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1599 32),Z2385,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R Z3315 u96 96) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3943,Z880,Z880⟩,(R u105 (R u65 Z1684 65) 105),Z2415⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3479,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z524,Z3645,Z524,Z524⟩,⟨Z1294,Z4133,Z1294,Z1294⟩,(R u100 Z2049 100),Z2756⟩,⟨⟨Z686,Z3810,Z686,Z686⟩,Z1487,Z2292,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z929 84),Z3966,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1746,Z2442⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3524,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,⟨(R Z1346 u59 59),Z4149,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2136,Z2788⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),Z2330,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z998 84),Z3985,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u100 Z1826 100),(R u128 Z2477 128)⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1950 70),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z609,Z3741,Z609,Z609⟩,⟨(R (R Z1399 u20 20) u60 60),(R (R Z4165 u60 60) u62 62),(R (R Z1399 u20 20) u60 60),(R (R Z1399 u20 20) u60 60)⟩,(R (R Z2191 u41 41) u59 59),Z2812⟩,⟨⟨Z769,Z3901,Z769,Z769⟩,Z1576,Z2369,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3436,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4005,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1848 100),Z2551⟩,⟨⟨Z486,Z3615,Z486,Z486⟩,⟨(R u57 Z1229 57),Z4117,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1993 71),Z2721⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1450,(R u100 Z2257 100),Z2838⟩,⟨⟨Z814,Z3924,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2389,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3949,Z889,Z889⟩,Z1701,Z2424⟩,⟨⟨Z368,Z3491,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4028,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,Z2604⟩,⟨⟨Z530,Z3665,Z530,Z530⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4137 u60 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u121 (R u105 Z2098 105) 121),Z2765⟩,⟨⟨(R u7 Z695 7),Z3825,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2300,Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3359,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3971,Z937,Z937⟩,Z1763,Z2450⟩,⟨⟨Z425,Z3538,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4062,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1923 6),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨⟨Z580,Z3715,Z580,Z580⟩,⟨Z1354,Z4153,Z1354,Z1354⟩,(R Z2141 u41 41),Z2794⟩,⟨⟨(R u71 Z730 71),Z3870,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1540 32),Z2336,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3410,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z1002 84),Z3993,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u100 Z1832 100),(R u57 Z2493 57)⟩,⟨⟨Z463,Z3578,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4082,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R u84 Z1409 84),(R (R Z2196 u41 41) u59 59),Z2817⟩,⟨⟨(R Z789 u96 96),Z3907,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1582 u96 96),Z2376,(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,(R Z4009 u60 60),Z1039,Z1039⟩,Z1852,Z2563⟩,⟨⟨Z495,Z3620,Z495,Z495⟩,⟨(R u57 Z1235 57),(R Z4121 u62 62),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2002 71),Z2725⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,Z1456,Z2261,Z2845⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),Z2394,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3296 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,(R Z3935 u62 62),Z863,Z863⟩,(R u1 Z1659 1),Z2401⟩,⟨⟨(R u71 Z313 71),Z3456,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4014,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1864,Z2579⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,Z2019,Z2742⟩,⟨⟨(R u70 Z670 70),Z3800,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),(R u100 Z2267 100),Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3959,Z913,Z913⟩,(R u100 Z1721 100),Z2431⟩,⟨⟨(R u1 Z382 1),Z3501,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z551,Z3674,Z551,Z551⟩,⟨Z1322,Z4142,Z1322,Z1322⟩,(R u121 (R u105 Z2107 105) 121),Z2781⟩,⟨⟨(R u7 Z704 7),Z3830,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1525,(R u105 Z2309 105),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3378,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z979 84),(R Z3976 u62 62),(R u84 Z979 84),(R u84 Z979 84)⟩,(R u100 Z1777 100),(R Z2460 u64 64)⟩,⟨⟨Z437,Z3559,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4069,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),(R u100 Z2676 100)⟩,⟨⟨Z593,Z3722,Z593,Z593⟩,⟨(R Z1373 u123 123),Z4158,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u105 Z2152 105),Z2805⟩,⟨⟨Z746,Z3883,Z746,Z746⟩,Z1552,Z2357,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z3998,Z1009,Z1009⟩,(R u100 Z1839 100),(R u57 Z2503 57)⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨(R Z1186 u20 20),(R Z4087 u60 60),(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u7 Z1973 7),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2224,Z2823⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),Z2382,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3307 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z873 84),Z3940,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u105 (R u65 Z1675 65) 105),Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3467,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4021,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1875 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨Z1291,(R Z4130 u62 62),Z1291,Z1291⟩,(R u100 Z2038 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1482 32),Z2276,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z925 84),Z3963,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u100 Z1733 100),Z2437⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1909 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z556,Z3694,Z556,Z556⟩,⟨Z1336,Z4146,Z1336,Z1336⟩,Z2128,Z2785⟩,⟨⟨(R u71 Z717 71),Z3839,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1533 u96 96),(R u105 Z2320 105),(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3385,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z990 84),Z3980,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1786,(R u128 Z2469 128)⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4073,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1946 70),(R u84 Z2680 84)⟩,⟨⟨(R Z602 u5 5),Z3735,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1378,(R Z4162 u60 60),Z1378,Z1378⟩,Z2175,Z2809⟩,⟨⟨(R u32 Z755 32),Z3896,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1572,Z2363,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z4002,Z1022,Z1022⟩,(R u100 Z1844 100),Z2544⟩,⟨⟨Z480,Z3611,Z480,Z480⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2709⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,(R (R Z2249 u36 36) u60 60),Z2834⟩,⟨⟨(R u1 Z808 1),Z3921,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1601 32),Z2386,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z882 84),Z3944,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1693,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3486,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨Z526,Z3651,Z526,Z526⟩,⟨Z1295,Z4134,Z1295,Z1295⟩,Z2061,Z2757⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1492 32),(R Z2297 u41 41),Z2866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z931 84),Z3967,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1757,Z2444⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3528,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1110,Z4059,Z1110,Z1110⟩,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z577,Z3710,Z577,Z577⟩,⟨(R Z1347 u59 59),(R Z4150 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2138 u41 41),Z2790⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),Z2331,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3403,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z999 84),Z3986,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u100 Z1827 100),(R u128 Z2481 128)⟩,⟨⟨Z457,Z3574,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1951 70),Z2684⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,⟨(R u84 Z1403 84),(R Z4166 u60 60),(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R (R Z2193 u41 41) u59 59),Z2813⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,Z1578,Z2371,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4006,Z1034,Z1034⟩,(R u100 Z1849 100),Z2557⟩,⟨⟨Z487,Z3616,Z487,Z487⟩,⟨(R u57 Z1231 57),Z4118,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1994 71),Z2722⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1451,(R u100 Z2258 100),Z2839⟩,⟨⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),Z2390,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z896,Z3950,Z896,Z896⟩,Z1710,Z2425⟩,⟨⟨(R u1 Z370 1),Z3495,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z4029 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,Z2613⟩,⟨⟨Z533,Z3666,Z533,Z533⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4138 u62 62),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u121 (R u105 Z2100 105) 121),Z2766⟩,⟨⟨(R u7 Z697 7),Z3826,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R Z2301 u41 41),Z2878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3972,Z939,Z939⟩,(R Z1768 u36 36),Z2453⟩,⟨⟨Z428,Z3540,Z428,Z428⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1924 6),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨Z584,Z3716,Z584,Z584⟩,⟨Z1365,Z4154,Z1365,Z1365⟩,(R Z2142 u41 41),Z2796⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1541 32),Z2340,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z1003 84),Z3994,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u100 Z1834 100),(R u57 Z2496 57)⟩,⟨⟨Z466,Z3579,Z466,Z466⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R u7 Z1965 7),(R u84 Z2688 84)⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,(R u84 Z1410 84),(R u105 Z2200 105),Z2818⟩,⟨⟨(R Z790 u96 96),Z3908,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1583 u96 96),Z2377,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,(R Z4010 u60 60),Z1041,Z1041⟩,Z1857,Z2564⟩,⟨⟨Z496,Z3623,Z496,Z496⟩,⟨Z1237,Z4122,Z1237,Z1237⟩,(R u71 Z2003 71),Z2726⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R u100 Z2263 100),Z2846⟩,⟨⟨Z845,Z3931,Z845,Z845⟩,(R u1 Z1647 1),Z2395,(R u128 Z3291 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
